import Protop.Canonicity.ProofCheck
import Protop.Canonicity.DagCheck
import Protop.Canonicity.FastChecks
import Protop.Canonicity.NormalForms
import Protop.NatArith
import Protop.VM.Compile
import Protop.Internal.Colimits
import Protop.Purity

set_option relaxedAutoImplicit false
set_option backward.match.sparseCases false

/-!
# Certified Executable Readback & Normal-Form Extraction

This module provides a zero-axiom executable normalizer (`evalNorm`) and certified
readback entrypoints (`readbackNat`, `readbackProd`, `readbackNatPair`, `readbackNatCoprod`)
whose emitted equality proofs are pure (`isPure = true`) and independently checkable
by `verifyPureProof` and `verifyDagCertEndpoints`.

## Support Boundary

1. **Tier 1 (Guaranteed Core — `isCoreReadbackMor`):**
   Pure morphisms built from `.id`, `.comp`, `.bang`, `.pi1`, `.pi2`, `.fib`, `.eval`, `.curry`,
   `.zero`, `.suc`, `.natRec`, `.true`, `.chi`, `.im`, and identity-mono `.omega _ _ (.id _) _`.
   Normalization runs with **zero VM calls**. Machine-checked zero-axiom theorems
   `evalNorm_core_no_unsupported` and `readbackNat_core_no_unsupported` prove that `readbackNat`
   never fails with `.unsupportedMorph`, `.vmError`, `.proofCheckFailed`, or `.impureTerm` on any
   well-typed pure core term, while `evalNorm_core_terminates` and `readbackNat_core_terminates`
   prove that sufficient finite `fuel` always exists (`∃ fuel res, ... = .ok res`) inside the
   zero-axiom tier.

2. **Tier 2 (Certified Proof-to-Witness Transport, General Monotonicity & Doubling Driver):**
   - Pullback normal values (`NormVal.fib`) retain their source value and compatibility proof
     (`FibCompat.proof` / `FibCompat.obs`). Non-identity `.omega` and `.imDescParam`
     transport typed witnesses (`OmegaWit`) directly via observation-stack elimination
     (`OmegaObs`, `ObsEq`, `evalObsEq`, `extractFibOmegaWitness`, `evalProofObs`,
     `transportObsPt`) through pure compatibility and equality derivations without first-order
     `valToNormVal` / `normValEqProof`. Setting `vmFuel = 0` disables the VM fallback entirely;
     this path handles all pure points across wrapper monos, diagonal monos, provably-equal
     closures in application/truth loops, `chiUnique`/`chiInvariant` across non-identity monos
     on both sides, and parameterized image descent.
   - When `vmFuel > 0` and witness transport fails with a non-`.outOfFuel` error (or a pullback
     value carries `FibCompat.none` under legacy external VM reconstruction), first-order domains
     retain the certified `extractNormValFromVM` / `valToNormVal` fallback (`orElseNonFuel`),
     preserving general fuel monotonicity.
   - General zero-axiom fuel monotonicity and non-`.outOfFuel` error stability (`evalObsEq_fuel_mono`,
     `evalNorm_fuel_mono`, `evalNorm_nonFuel_mono`, `readbackNat_fuel_mono`, `readbackNat_nonFuel_mono`,
     `readbackNatPair_fuel_mono`) hold across **all** pure morphisms (not only `isCoreReadbackMor`),
     backing the ergonomic doubling-fuel drivers (`runDoublingFuel`, `readbackNatAuto`,
     `readbackNatPairAuto`, `runDoublingFuel_mono`, `runDoublingFuel_reaches`).
   - `readbackNatCoprod` normalizes via `evalNorm` to `(singleton Ob.nat, emptySet Ob.nat)` or
     `(emptySet Ob.nat, singleton Ob.nat)` and reconstructs `inl`/`inr` via `compLiftUnique`.

3. **Axiom Boundary, Unconditional Termination & General Five-Shape Point Readback:**
   - Sections 1–5c of this module (executable evaluator, certificate builders, doubling-fuel drivers,
     general fuel monotonicity, and `isCoreReadbackMor` termination proofs) are strictly zero-axiom (`[]`).
   - Impure terms containing `.acNat` are rejected upfront with `.impureTerm`.
   - Unconditional all-pure sufficient-fuel termination (`evalNorm_terminates`, `readbackNat_terminates`,
     `readbackNatPair_terminates`, `readbackNatAuto_terminates`, `readbackNatPairAuto_terminates`)
     and all-pure non-`.outOfFuel` error exclusion (`evalNorm_no_nonfuel_error`,
     `readbackNat_no_nonfuel_error`, `readbackNatPair_no_nonfuel_error`) at `vmFuel = 0` (no
     `isCoreReadbackMor` guard or VM fallback) live in `Protop/Canonicity/ReadbackTermination.lean`
     using Lean's standard foundational axioms `[propext, Classical.choice, Quot.sound]`, alongside
     the erased `SemanticAgreement` section below.
   - General five-shape executable certified point readback for every pure object (`readbackPoint`,
     `readbackPointAuto`) is provided zero-axiom (`[]`) in `Protop/Canonicity/PointReadback.lean`,
     with termination and `Representation` equivalence proofs in
     `Protop/Canonicity/PointReadbackBridge.lean` (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Protop.Canonicity

open Protop
open Protop.Internal

-- ============================================================
-- Section 1: Result Types, Errors, and Inspection Helpers
-- (Sections 1-5 remain strictly zero-axiom; no Classical.)
-- ============================================================

inductive ReadbackError : Type where
  | impureTerm
  | outOfFuel
  | vmError (msg : String)
  | unsupportedMorph (ctor : String)
  | proofCheckFailed (stage : String)
  deriving Repr, BEq

structure NatReadback (pt : Ob.top ⟶ Ob.nat) where
  val      : Nat
  rawProof : RawProof
  proof    : pt ≅ Mor.numeral val
  hRaw     : proof.raw = rawProof
  hPure    : proof.isPure = true

structure ProdReadback {X Y : Ob} (pt : Ob.top ⟶ (X ×ₜ Y)) where
  fst      : Ob.top ⟶ X
  snd      : Ob.top ⟶ Y
  hFstPure : fst.isPure = true
  hSndPure : snd.isPure = true
  rawProof : RawProof
  proof    : pt ≅ Mor.pair fst snd
  hRaw     : proof.raw = rawProof
  hPure    : proof.isPure = true

structure NatPairReadback (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) where
  fstVal   : Nat
  sndVal   : Nat
  rawProof : RawProof
  proof    : pt ≅ Mor.pair (Mor.numeral fstVal) (Mor.numeral sndVal)
  hRaw     : proof.raw = rawProof
  hPure    : proof.isPure = true

inductive NatCoprodReadback (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat)) where
  | left (n : Nat) (rawProof : RawProof) (proof : pt ≅ (inl ∘ Mor.numeral n))
      (hRaw : proof.raw = rawProof) (hPure : proof.isPure = true)
  | right (n : Nat) (rawProof : RawProof) (proof : pt ≅ (inr ∘ Mor.numeral n))
      (hRaw : proof.raw = rawProof) (hPure : proof.isPure = true)

def rawProofNodeCount : RawProof → Nat
  | .refl _ _ _ => 1
  | .sym _ _ _ _ p => 1 + rawProofNodeCount p
  | .trans _ _ _ _ _ p q => 1 + rawProofNodeCount p + rawProofNodeCount q
  | .cong _ _ _ _ _ _ _ p q => 1 + rawProofNodeCount p + rawProofNodeCount q
  | .ass _ _ _ _ _ _ _ => 1
  | .leftId _ _ _ => 1
  | .rightId _ _ _ => 1
  | .term _ _ _ => 1
  | .pi1Pi2 _ _ _ _ _ => 1
  | .fib1 _ _ _ _ _ _ _ _ p => 1 + rawProofNodeCount p
  | .fib2 _ _ _ _ _ _ _ _ p => 1 + rawProofNodeCount p
  | .fibUnique _ _ _ _ _ _ _ _ p q => 1 + rawProofNodeCount p + rawProofNodeCount q
  | .curryEval _ _ _ _ q => 1 + rawProofNodeCount q
  | .curryUnique _ _ _ _ _ q p => 1 + rawProofNodeCount q + rawProofNodeCount p
  | .recZ _ _ _ => 1
  | .recS _ _ _ => 1
  | .recUnique _ _ _ _ pz ps => 1 + rawProofNodeCount pz + rawProofNodeCount ps
  | .chiComm _ _ _ m => 1 + rawProofNodeCount m
  | .omegaFactor _ _ _ m => 1 + rawProofNodeCount m
  | .chiUnique _ _ _ _ _ p q => 1 + rawProofNodeCount p + rawProofNodeCount q
  | .imIntro _ _ _ => 1
  | .imElim _ _ _ _ h => 1 + rawProofNodeCount h
  | .imElimParam _ _ _ _ _ h => 1 + rawProofNodeCount h
  | .imDescParamBeta _ _ _ _ _ _ h => 1 + rawProofNodeCount h
  | .diagElim _ _ m _ _ h => 1 + rawProofNodeCount m + rawProofNodeCount h
  | .acNat _ _ _ h => 1 + rawProofNodeCount h

-- ============================================================
-- Section 2: Zero-Axiom Intrinsically Well-Typed Pure RawEq Combinators
-- ============================================================

theorem bool_and_left' : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem bool_and_right' : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem bool_and_intro' : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

theorem wfMor_obs : ∀ {f : RawMor} {X Y : RawOb}, WfMor f X Y → WfOb X ∧ WfOb Y
  | _, _, _, .id hX => ⟨hX, hX⟩
  | _, _, _, .comp hf hg => ⟨(wfMor_obs hg).1, (wfMor_obs hf).2⟩
  | _, _, _, .bang hX => ⟨hX, .top⟩
  | _, _, _, .pi1 hf hg =>
    let obsF := wfMor_obs hf
    let obsG := wfMor_obs hg
    ⟨.fib obsF.1 obsG.1 obsF.2 hf hg, obsF.1⟩
  | _, _, _, .pi2 hf hg =>
    let obsF := wfMor_obs hf
    let obsG := wfMor_obs hg
    ⟨.fib obsF.1 obsG.1 obsF.2 hf hg, obsG.1⟩
  | _, _, _, .fib hf hg hu _ _ =>
    let obsF := wfMor_obs hf
    let obsG := wfMor_obs hg
    let obsU := wfMor_obs hu
    ⟨obsU.1, .fib obsF.1 obsG.1 obsF.2 hf hg⟩
  | _, _, _, .eval hX hY =>
    let hExp := WfOb.exp hY hX
    ⟨.fib hExp hX .top (.bang hExp) (.bang hX), hY⟩
  | _, _, _, .curry hX hY hZ _ => ⟨hZ, .exp hY hX⟩
  | _, _, _, .zero => ⟨.top, .nat⟩
  | _, _, _, .suc => ⟨.nat, .nat⟩
  | _, _, _, .natRec hz _ => ⟨.nat, (wfMor_obs hz).2⟩
  | _, _, _, .true => ⟨.top, .omega⟩
  | _, _, _, .chi hf _ => ⟨(wfMor_obs hf).2, .omega⟩
  | _, _, _, .omega hf hm =>
    let obsF := wfMor_obs hf
    ⟨.fib obsF.2 .top .omega (.chi hf hm) .true, obsF.1⟩
  | _, _, _, .im hp => ⟨(wfMor_obs hp).2, .omega⟩
  | _, _, _, .imDescParam hP hZ hp _ _ =>
    let obsP := wfMor_obs hp
    let hI := WfOb.fib obsP.2 .top .omega (.im hp) .true
    ⟨.fib hP hI .top (.bang hP) (.bang hI), hZ⟩

theorem wfOb_fib_inv {X Y S : RawOb} {f g : RawMor} (h : WfOb (.fib X Y S f g)) :
    WfOb X ∧ WfOb Y ∧ WfOb S ∧ WfMor f X S ∧ WfMor g Y S := by
  cases h with
  | fib hX hY hS hf hg => exact ⟨hX, hY, hS, hf, hg⟩

theorem wfOb_exp_inv {Y X : RawOb} (h : WfOb (.exp Y X)) :
    WfOb Y ∧ WfOb X := by
  cases h with
  | exp hY hX => exact ⟨hY, hX⟩

theorem wfMor_id_inv {X dom cod : RawOb} (hw : WfMor (.id X) dom cod) :
    dom = X ∧ cod = X ∧ WfOb X := by
  cases hw with | id hX => exact ⟨rfl, rfl, hX⟩

theorem wfMor_comp_inv {X Y Z dom cod : RawOb} {g h : RawMor}
    (hw : WfMor (.comp X Y Z g h) dom cod) :
    dom = X ∧ cod = Z ∧ WfMor g Y Z ∧ WfMor h X Y := by
  cases hw with | comp hg hh => exact ⟨rfl, rfl, hg, hh⟩

theorem wfMor_bang_inv {X dom cod : RawOb} (hw : WfMor (.bang X) dom cod) :
    dom = X ∧ cod = .top ∧ WfOb X := by
  cases hw with | bang hX => exact ⟨rfl, rfl, hX⟩

theorem wfMor_pi1_inv {X Y S dom cod : RawOb} {f g : RawMor}
    (hw : WfMor (.pi1 X Y S f g) dom cod) :
    dom = .fib X Y S f g ∧ cod = X ∧ WfMor f X S ∧ WfMor g Y S := by
  cases hw with | pi1 hf hg => exact ⟨rfl, rfl, hf, hg⟩

theorem wfMor_pi2_inv {X Y S dom cod : RawOb} {f g : RawMor}
    (hw : WfMor (.pi2 X Y S f g) dom cod) :
    dom = .fib X Y S f g ∧ cod = Y ∧ WfMor f X S ∧ WfMor g Y S := by
  cases hw with | pi2 hf hg => exact ⟨rfl, rfl, hf, hg⟩

theorem wfMor_fib_inv {X Y S Z dom cod : RawOb} {f g u v : RawMor} {p : RawProof}
    (hw : WfMor (.fib X Y S Z f g u v p) dom cod) :
    dom = Z ∧ cod = .fib X Y S f g ∧ WfMor f X S ∧ WfMor g Y S ∧ WfMor u Z X ∧ WfMor v Z Y ∧
      WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) := by
  cases hw with | fib hf hg hu hv hp => exact ⟨rfl, rfl, hf, hg, hu, hv, hp⟩

theorem wfMor_eval_inv {X Y dom cod : RawOb} (hw : WfMor (.eval X Y) dom cod) :
    dom = .fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X) ∧ cod = Y ∧ WfOb X ∧ WfOb Y := by
  cases hw with | eval hX hY => exact ⟨rfl, rfl, hX, hY⟩

theorem wfMor_curry_inv {X Y Z dom cod : RawOb} {f : RawMor}
    (hw : WfMor (.curry X Y Z f) dom cod) :
    dom = Z ∧ cod = .exp Y X ∧ WfOb X ∧ WfOb Y ∧ WfOb Z ∧
      WfMor f (.fib Z X .top (.bang Z) (.bang X)) Y := by
  cases hw with | curry hX hY hZ hf => exact ⟨rfl, rfl, hX, hY, hZ, hf⟩

theorem wfMor_zero_inv {dom cod : RawOb} (hw : WfMor .zero dom cod) :
    dom = .top ∧ cod = .nat := by
  cases hw; exact ⟨rfl, rfl⟩

theorem wfMor_suc_inv {dom cod : RawOb} (hw : WfMor .suc dom cod) :
    dom = .nat ∧ cod = .nat := by
  cases hw; exact ⟨rfl, rfl⟩

theorem wfMor_natRec_inv {X dom cod : RawOb} {z s : RawMor}
    (hw : WfMor (.natRec X z s) dom cod) :
    dom = .nat ∧ cod = X ∧ WfMor z .top X ∧ WfMor s X X := by
  cases hw with | natRec hz hs => exact ⟨rfl, rfl, hz, hs⟩

theorem wfMor_true_inv {dom cod : RawOb} (hw : WfMor .true dom cod) :
    dom = .top ∧ cod = .omega := by
  cases hw; exact ⟨rfl, rfl⟩

theorem wfMor_chi_inv {X Y dom cod : RawOb} {f : RawMor} {mono : RawProof}
    (hw : WfMor (.chi X Y f mono) dom cod) :
    dom = Y ∧ cod = .omega ∧ WfMor f X Y ∧
      WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) := by
  cases hw with | chi hf hm => exact ⟨rfl, rfl, hf, hm⟩

theorem wfMor_omega_inv {X Y dom cod : RawOb} {f : RawMor} {mono : RawProof}
    (hw : WfMor (.omega X Y f mono) dom cod) :
    dom = .fib Y .top .omega (.chi X Y f mono) .true ∧ cod = X ∧ WfMor f X Y ∧
      WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) := by
  cases hw with | omega hf hm => exact ⟨rfl, rfl, hf, hm⟩

theorem wfMor_im_inv {E B dom cod : RawOb} {p : RawMor}
    (hw : WfMor (.im E B p) dom cod) :
    dom = B ∧ cod = .omega ∧ WfMor p E B := by
  cases hw with | im hp => exact ⟨rfl, rfl, hp⟩

theorem rawProd_wf {X Y : RawOb} (hX : WfOb X) (hY : WfOb Y) : WfOb (rawProd X Y) :=
  .fib hX hY .top (.bang hX) (.bang hY)

theorem rawProd_isPure (X Y : RawOb) (hX : X.isPure = true) (hY : Y.isPure = true) :
    (rawProd X Y).isPure = true :=
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) rfl) hX) hY

theorem rawPair_wf {Z X Y : RawOb} {u v : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y) :
    WfMor (rawPair Z X Y u v) Z (rawProd X Y) :=
  let obsU := wfMor_obs hu
  let obsV := wfMor_obs hv
  .fib (.bang obsU.2) (.bang obsV.2) hu hv
    (.term (.comp (.bang obsU.2) hu) (.comp (.bang obsV.2) hv))

theorem rawPair_isPure (Z X Y : RawOb) (u v : RawMor)
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true) :
    (rawPair Z X Y u v).isPure = true :=
  let hTermU := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hX) rfl) hX) hu
  let hTermV := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hY) rfl) hY) hv
  let hTerm := bool_and_intro' (bool_and_intro' hZ hTermU) hTermV
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) rfl) hZ) hX) hY) hu) hv) hTerm

theorem wfMor_imDescParam_inv {P E B Z dom cod : RawOb} {pr f : RawMor} {hResp : RawProof}
    (hw : WfMor (.imDescParam P E B Z pr f hResp) dom cod) :
    dom = rawProd P (rawImComp E B pr) ∧ cod = Z ∧
    WfOb P ∧ WfOb Z ∧ WfMor pr E B ∧ WfMor f (rawProd P E) Z ∧
    WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))) := by
  cases hw with | imDescParam hP hZ hp hf hr => exact ⟨rfl, rfl, hP, hZ, hp, hf, hr⟩

theorem rawImComp_wf {E B : RawOb} {p : RawMor} (hp : WfMor p E B) :
    WfOb (rawImComp E B p) :=
  .fib (wfMor_obs hp).2 .top .omega (.im hp) .true

theorem rawImComp_isPure (E B : RawOb) (p : RawMor)
    (hE : E.isPure = true) (hB : B.isPure = true) (hp : p.isPure = true) :
    (rawImComp E B p).isPure = true :=
  let hImP := bool_and_intro' (bool_and_intro' hE hB) hp
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) hImP) rfl

theorem rawImLift_wf {E B : RawOb} {p : RawMor} (hp : WfMor p E B) :
    WfMor (rawImLift E B p) E (rawImComp E B p) :=
  .fib (.im hp) .true hp (.bang (wfMor_obs hp).1) (.imIntro hp)

theorem rawImLift_isPure (E B : RawOb) (p : RawMor)
    (hE : E.isPure = true) (hB : B.isPure = true) (hp : p.isPure = true) :
    (rawImLift E B p).isPure = true :=
  let hImP := bool_and_intro' (bool_and_intro' hE hB) hp
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) hE) hImP) rfl) hp) hE) hImP

theorem rawImParamMap_wf {P E B : RawOb} {p : RawMor}
    (hP : WfOb P) (hp : WfMor p E B) :
    WfMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) :=
  let obsP := wfMor_obs hp
  let hI := rawImComp_wf hp
  let pi1PE : WfMor (.pi1 P E .top (.bang P) (.bang E)) (rawProd P E) P :=
    .pi1 (.bang hP) (.bang obsP.1)
  let pi2PE : WfMor (.pi2 P E .top (.bang P) (.bang E)) (rawProd P E) E :=
    .pi2 (.bang hP) (.bang obsP.1)
  let uM : WfMor (.comp (rawProd P E) P P (.id P) (.pi1 P E .top (.bang P) (.bang E))) (rawProd P E) P :=
    .comp (.id hP) pi1PE
  let vM : WfMor (.comp (rawProd P E) E (rawImComp E B p) (rawImLift E B p) (.pi2 P E .top (.bang P) (.bang E)))
      (rawProd P E) (rawImComp E B p) :=
    .comp (rawImLift_wf hp) pi2PE
  .fib (.bang hP) (.bang hI) uM vM (.term (.comp (.bang hP) uM) (.comp (.bang hI) vM))

theorem rawImParamMap_isPure (P E B : RawOb) (p : RawMor)
    (hP : P.isPure = true) (hE : E.isPure = true) (hB : B.isPure = true) (hp : p.isPure = true) :
    (rawImParamMap P E B p).isPure = true :=
  let hI := rawImComp_isPure E B p hE hB hp
  let hPE := rawProd_isPure P E hP hE
  let hq := rawImLift_isPure E B p hE hB hp
  let hu := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPE hP) hP) hP) hPE
  let hv := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPE hE) hI) hq) hPE
  let ht1 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPE hP) rfl) hP) hu
  let ht2 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPE hI) rfl) hI) hv
  let ht := bool_and_intro' (bool_and_intro' hPE ht1) ht2
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hP hI) rfl) hPE) hP) hI) hu) hv) ht

theorem rawProdMap_wf {P₁ Q₁ P₂ Q₂ : RawOb} {u v : RawMor}
    (hu : WfMor u P₁ P₂) (hv : WfMor v Q₁ Q₂) :
    WfMor (rawProdMap P₁ Q₁ P₂ Q₂ u v) (rawProd P₁ Q₁) (rawProd P₂ Q₂) :=
  let obsU := wfMor_obs hu
  let obsV := wfMor_obs hv
  let pi1 := WfMor.pi1 (.bang obsU.1) (.bang obsV.1)
  let pi2 := WfMor.pi2 (.bang obsU.1) (.bang obsV.1)
  let lu := WfMor.comp hu pi1
  let rv := WfMor.comp hv pi2
  .fib (.bang obsU.2) (.bang obsV.2) lu rv (.term (.comp (.bang obsU.2) lu) (.comp (.bang obsV.2) rv))

theorem rawProdMap_isPure (P₁ Q₁ P₂ Q₂ : RawOb) (u v : RawMor)
    (hP₁ : P₁.isPure = true) (hQ₁ : Q₁.isPure = true)
    (hP₂ : P₂.isPure = true) (hQ₂ : Q₂.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true) :
    (rawProdMap P₁ Q₁ P₂ Q₂ u v).isPure = true :=
  let h1 := rawProd_isPure P₁ Q₁ hP₁ hQ₁
  let hlu := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' h1 hP₁) hP₂) hu) h1
  let hrv := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' h1 hQ₁) hQ₂) hv) h1
  let ht1 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' h1 hP₂) rfl) hP₂) hlu
  let ht2 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' h1 hQ₂) rfl) hQ₂) hrv
  let ht := bool_and_intro' (bool_and_intro' h1 ht1) ht2
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hP₂ hQ₂) rfl) h1) hP₂) hQ₂) hlu) hrv) ht

theorem rawDiag_wf {X : RawOb} (hX : WfOb X) :
    WfMor (rawDiag X) X (rawProd X X) :=
  rawPair_wf (.id hX) (.id hX)

theorem rawDiag_isPure (X : RawOb) (hX : X.isPure = true) :
    (rawDiag X).isPure = true :=
  rawPair_isPure X X X (.id X) (.id X) hX hX hX hX hX

theorem wfProof_wfMor' : ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor},
    WfProof p X Y f g → WfMor f X Y ∧ WfMor g X Y
  | _, _, _, _, _, .refl hf => ⟨hf, hf⟩
  | _, _, _, _, _, .sym hp => let h := wfProof_wfMor' hp; ⟨h.2, h.1⟩
  | _, _, _, _, _, .trans hp hq => ⟨(wfProof_wfMor' hp).1, (wfProof_wfMor' hq).2⟩
  | _, _, _, _, _, .cong hp hq =>
    let hp' := wfProof_wfMor' hp
    let hq' := wfProof_wfMor' hq
    ⟨.comp hp'.1 hq'.1, .comp hp'.2 hq'.2⟩
  | _, _, _, _, _, .ass hf hg hh => ⟨.comp (.comp hf hg) hh, .comp hf (.comp hg hh)⟩
  | _, _, _, _, _, .leftId hf => ⟨.comp (.id (wfMor_obs hf).2) hf, hf⟩
  | _, _, _, _, _, .rightId hf => ⟨.comp hf (.id (wfMor_obs hf).1), hf⟩
  | _, _, _, _, _, .term hf hg => ⟨hf, hg⟩
  | _, _, _, _, _, .pi1Pi2 hf hg => ⟨.comp hf (.pi1 hf hg), .comp hg (.pi2 hf hg)⟩
  | _, _, _, _, _, .fib1 hf hg hu hv hp => ⟨.comp (.pi1 hf hg) (.fib hf hg hu hv hp), hu⟩
  | _, _, _, _, _, .fib2 hf hg hu hv hp => ⟨.comp (.pi2 hf hg) (.fib hf hg hu hv hp), hv⟩
  | _, _, _, _, _, .fibUnique _ _ ha hb _ _ => ⟨ha, hb⟩
  | _, _, _, _, _, .curryEval hX hY hZ hf hq =>
    ⟨.comp (.eval hX hY)
      (.fib (.bang (.exp hY hX)) (.bang hX)
        (.comp (.curry hX hY hZ hf) (.pi1 (.bang hZ) (.bang hX)))
        (.pi2 (.bang hZ) (.bang hX)) hq),
     hf⟩
  | _, _, _, _, _, .curryUnique hX hY hZ hf hg _ _ => ⟨hg, .curry hX hY hZ hf⟩
  | _, _, _, _, _, .recZ hz hs => ⟨.comp (.natRec hz hs) .zero, hz⟩
  | _, _, _, _, _, .recS hz hs => ⟨.comp (.natRec hz hs) .suc, .comp hs (.natRec hz hs)⟩
  | _, _, _, _, _, .recUnique hz hs hf _ _ => ⟨hf, .natRec hz hs⟩
  | _, _, _, _, _, .chiComm hf _ =>
    let ⟨hX, _⟩ := wfMor_obs hf
    ⟨.comp (.chi hf ‹_›) hf, .comp .true (.bang hX)⟩
  | _, _, _, _, _, .omegaFactor hf _ => ⟨.comp hf (.omega hf ‹_›), .pi1 (.chi hf ‹_›) .true⟩
  | _, _, _, _, _, .chiUnique hf hg _ _ _ _ => ⟨hf, hg⟩
  | _, _, _, _, _, .imIntro hp =>
    let ⟨hE, _⟩ := wfMor_obs hp
    ⟨.comp (.im hp) hp, .comp .true (.bang hE)⟩
  | _, _, _, _, _, .imElim hp hψ _ =>
    let ⟨_, hB⟩ := wfMor_obs hp
    let him := WfMor.im hp
    ⟨.comp hψ (.pi1 him .true), .comp .true (.bang (.fib hB .top .omega him .true))⟩
  | _, _, _, _, _, .imElimParam hP hp hρ _ =>
    let ⟨_, hB⟩ := wfMor_obs hp
    let him := WfMor.im hp
    let hI := WfOb.fib hB .top .omega him .true
    ⟨hρ, .comp .true (.bang (.fib hP hI .top (.bang hP) (.bang hI)))⟩
  | _, _, _, _, _, .imDescParamBeta hP hZ hp hf hResp =>
    ⟨.comp (.imDescParam hP hZ hp hf hResp) (rawImParamMap_wf hP hp), hf⟩
  | _, _, _, _, _, .diagElim _ _ _ ht hu _ => ⟨ht, hu⟩
  | _, _, _, _, _, .acNat hp _ =>
    let ⟨hE, hGProd⟩ := wfMor_obs hp
    match hGProd with
    | .fib hΓ _ _ _ _ =>
      let gProd := WfOb.fib hΓ .nat .top (.bang hΓ) (.bang .nat)
      let hLhs := WfMor.curry .nat gProd (.exp hE .nat) (.comp hp (.eval .nat hE))
      let hRhs := WfMor.curry .nat gProd hΓ (.id gProd)
      ⟨.im (.pi2 hLhs hRhs), .comp .true (.bang hΓ)⟩

theorem wfProof_refl_inv {X' Y' dom cod : RawOb} {f' lhs rhs : RawMor}
    (h : WfProof (.refl X' Y' f') dom cod lhs rhs) :
    dom = X' ∧ cod = Y' ∧ lhs = f' ∧ rhs = f' ∧ WfMor f' X' Y' := by
  cases h with | refl hf => exact ⟨rfl, rfl, rfl, rfl, hf⟩

theorem wfProof_sym_inv {X' Y' dom cod : RawOb} {f' g' lhs rhs : RawMor} {p' : RawProof}
    (h : WfProof (.sym X' Y' f' g' p') dom cod lhs rhs) :
    dom = X' ∧ cod = Y' ∧ lhs = g' ∧ rhs = f' ∧ WfProof p' X' Y' f' g' := by
  cases h with | sym hp => exact ⟨rfl, rfl, rfl, rfl, hp⟩

theorem wfProof_trans_inv {X' Y' dom cod : RawOb} {f' g' h' lhs rhs : RawMor}
    {p' q' : RawProof} (h : WfProof (.trans X' Y' f' g' h' p' q') dom cod lhs rhs) :
    dom = X' ∧ cod = Y' ∧ lhs = f' ∧ rhs = h' ∧ WfProof p' X' Y' f' g' ∧ WfProof q' X' Y' g' h' := by
  cases h with | trans hp hq => exact ⟨rfl, rfl, rfl, rfl, hp, hq⟩

theorem wfProof_cong_inv {X' Y' Z' dom cod : RawOb}
    {f₁ f₂ g₁ g₂ lhs rhs : RawMor} {p' q' : RawProof}
    (h : WfProof (.cong X' Y' Z' f₁ f₂ g₁ g₂ p' q') dom cod lhs rhs) :
    dom = X' ∧ cod = Z' ∧ lhs = .comp X' Y' Z' f₁ g₁ ∧ rhs = .comp X' Y' Z' f₂ g₂ ∧
      WfProof p' Y' Z' f₁ f₂ ∧ WfProof q' X' Y' g₁ g₂ := by
  cases h with | cong hp hq => exact ⟨rfl, rfl, rfl, rfl, hp, hq⟩

theorem wfProof_term_inv {X' dom cod : RawOb} {f' g' lhs rhs : RawMor}
    (h : WfProof (.term X' f' g') dom cod lhs rhs) :
    dom = X' ∧ cod = .top := by
  cases h; exact ⟨rfl, rfl⟩

theorem wfProof_pi1Pi2_inv {X' Y' S' dom cod : RawOb} {f' g' lhs rhs : RawMor}
    (h : WfProof (.pi1Pi2 X' Y' S' f' g') dom cod lhs rhs) :
    dom = .fib X' Y' S' f' g' ∧ cod = S' ∧ WfMor f' X' S' ∧ WfMor g' Y' S' := by
  cases h with | pi1Pi2 hf hg => exact ⟨rfl, rfl, hf, hg⟩

theorem wfProof_fibUnique_inv {X' Y' S' Z' dom cod : RawOb}
    {f' g' a' b' lhs rhs : RawMor} {p₁' p₂' : RawProof}
    (h : WfProof (.fibUnique X' Y' S' Z' f' g' a' b' p₁' p₂') dom cod lhs rhs) :
    dom = Z' ∧ cod = .fib X' Y' S' f' g' ∧ lhs = a' ∧ rhs = b' ∧
      WfMor f' X' S' ∧ WfMor g' Y' S' ∧
      WfMor a' Z' (.fib X' Y' S' f' g') ∧ WfMor b' Z' (.fib X' Y' S' f' g') ∧
      WfProof p₁' Z' X' (.comp Z' (.fib X' Y' S' f' g') X' (.pi1 X' Y' S' f' g') a')
                         (.comp Z' (.fib X' Y' S' f' g') X' (.pi1 X' Y' S' f' g') b') ∧
      WfProof p₂' Z' Y' (.comp Z' (.fib X' Y' S' f' g') Y' (.pi2 X' Y' S' f' g') a')
                         (.comp Z' (.fib X' Y' S' f' g') Y' (.pi2 X' Y' S' f' g') b') := by
  cases h with | fibUnique hf hg ha hb hp₁ hp₂ => exact ⟨rfl, rfl, rfl, rfl, hf, hg, ha, hb, hp₁, hp₂⟩

theorem wfProof_curryEval_inv {X' Y' Z' dom cod : RawOb} {f' lhs rhs : RawMor} {q' : RawProof}
    (h : WfProof (.curryEval X' Y' Z' f' q') dom cod lhs rhs) :
    dom = rawProd Z' X' ∧ cod = Y' ∧ WfOb X' ∧ WfOb Y' ∧ WfOb Z' ∧
      WfMor f' (rawProd Z' X') Y' := by
  cases h with | curryEval hX hY hZ hf _ => exact ⟨rfl, rfl, hX, hY, hZ, hf⟩

theorem wfProof_curryUnique_inv {X' Y' Z' dom cod : RawOb}
    {f' g' lhs rhs : RawMor} {q' p' : RawProof}
    (h : WfProof (.curryUnique X' Y' Z' f' g' q' p') dom cod lhs rhs) :
    dom = Z' ∧ cod = .exp Y' X' ∧ lhs = g' ∧ rhs = .curry X' Y' Z' f' ∧
      WfOb X' ∧ WfOb Y' ∧ WfOb Z' ∧
      WfMor f' (rawProd Z' X') Y' ∧ WfMor g' Z' (.exp Y' X') ∧
      WfProof q' (rawProd Z' X') .top
        (.comp (rawProd Z' X') (.exp Y' X') .top (.bang (.exp Y' X'))
          (.comp (rawProd Z' X') Z' (.exp Y' X') g' (.pi1 Z' X' .top (.bang Z') (.bang X'))))
        (.comp (rawProd Z' X') X' .top (.bang X') (.pi2 Z' X' .top (.bang Z') (.bang X'))) ∧
      WfProof p' (rawProd Z' X') Y'
        (.comp (rawProd Z' X') (rawProd (.exp Y' X') X') Y' (.eval X' Y')
          (.fib (.exp Y' X') X' .top (rawProd Z' X') (.bang (.exp Y' X')) (.bang X')
            (.comp (rawProd Z' X') Z' (.exp Y' X') g' (.pi1 Z' X' .top (.bang Z') (.bang X')))
            (.pi2 Z' X' .top (.bang Z') (.bang X')) q'))
        f' := by
  cases h with | curryUnique hX hY hZ hf hg hq hp => exact ⟨rfl, rfl, rfl, rfl, hX, hY, hZ, hf, hg, hq, hp⟩

theorem wfProof_recUnique_inv {X' dom cod : RawOb} {z' s' f' lhs rhs : RawMor}
    {pz' ps' : RawProof} (h : WfProof (.recUnique X' z' s' f' pz' ps') dom cod lhs rhs) :
    dom = .nat ∧ cod = X' ∧ lhs = f' ∧ rhs = .natRec X' z' s' ∧
      WfMor z' .top X' ∧ WfMor s' X' X' ∧ WfMor f' .nat X' ∧
      WfProof pz' .top X' (.comp .top .nat X' f' .zero) z' ∧
      WfProof ps' .nat X' (.comp .nat .nat X' f' .suc) (.comp .nat X' X' s' f') := by
  cases h with | recUnique hz hs hf hpz hps => exact ⟨rfl, rfl, rfl, rfl, hz, hs, hf, hpz, hps⟩

theorem wfProof_chiComm_inv {X' Y' dom cod : RawOb} {g' lhs rhs : RawMor} {m' : RawProof}
    (h : WfProof (.chiComm X' Y' g' m') dom cod lhs rhs) :
    dom = X' ∧ cod = .omega ∧
      lhs = .comp X' Y' .omega (.chi X' Y' g' m') g' ∧
      rhs = .comp X' .top .omega .true (.bang X') ∧
      WfMor g' X' Y' ∧
      WfProof m' (.fib X' X' Y' g' g') X' (.pi1 X' X' Y' g' g') (.pi2 X' X' Y' g' g') := by
  cases h with | chiComm hf hm => exact ⟨rfl, rfl, rfl, rfl, hf, hm⟩

theorem wfProof_omegaFactor_inv {X' Y' dom cod : RawOb} {g' lhs rhs : RawMor} {m' : RawProof}
    (h : WfProof (.omegaFactor X' Y' g' m') dom cod lhs rhs) :
    dom = .fib Y' .top .omega (.chi X' Y' g' m') .true ∧ cod = Y' ∧
      lhs = .comp (.fib Y' .top .omega (.chi X' Y' g' m') .true) X' Y' g' (.omega X' Y' g' m') ∧
      rhs = .pi1 Y' .top .omega (.chi X' Y' g' m') .true ∧
      WfMor g' X' Y' ∧
      WfProof m' (.fib X' X' Y' g' g') X' (.pi1 X' X' Y' g' g') (.pi2 X' X' Y' g' g') := by
  cases h with | omegaFactor hf hm => exact ⟨rfl, rfl, rfl, rfl, hf, hm⟩

theorem wfProof_chiUnique_inv {Y' dom cod : RawOb} {f' g' u' v' lhs rhs : RawMor}
    {p₁' p₂' : RawProof} (h : WfProof (.chiUnique Y' f' g' u' v' p₁' p₂') dom cod lhs rhs) :
    dom = Y' ∧ cod = .omega ∧ lhs = f' ∧ rhs = g' ∧
      WfMor f' Y' .omega ∧ WfMor g' Y' .omega ∧
      WfMor u' (.fib Y' .top .omega f' .true) (.fib Y' .top .omega g' .true) ∧
      WfMor v' (.fib Y' .top .omega g' .true) (.fib Y' .top .omega f' .true) ∧
      WfProof p₁' (.fib Y' .top .omega f' .true) Y'
        (.comp (.fib Y' .top .omega f' .true) (.fib Y' .top .omega g' .true) Y'
          (.pi1 Y' .top .omega g' .true) u')
        (.pi1 Y' .top .omega f' .true) ∧
      WfProof p₂' (.fib Y' .top .omega g' .true) Y'
        (.comp (.fib Y' .top .omega g' .true) (.fib Y' .top .omega f' .true) Y'
          (.pi1 Y' .top .omega f' .true) v')
        (.pi1 Y' .top .omega g' .true) := by
  cases h with | chiUnique hf hg hu hv hp₁ hp₂ => exact ⟨rfl, rfl, rfl, rfl, hf, hg, hu, hv, hp₁, hp₂⟩

theorem wfProof_imIntro_inv {E' B' dom cod : RawOb} {pr' lhs rhs : RawMor}
    (h : WfProof (.imIntro E' B' pr') dom cod lhs rhs) :
    dom = E' ∧ cod = .omega ∧
      lhs = .comp E' B' .omega (.im E' B' pr') pr' ∧
      rhs = .comp E' .top .omega .true (.bang E') ∧
      WfMor pr' E' B' := by
  cases h with | imIntro hp => exact ⟨rfl, rfl, rfl, rfl, hp⟩

theorem wfProof_imElim_inv {E' B' dom cod : RawOb} {pr' ψ' lhs rhs : RawMor} {h' : RawProof}
    (h : WfProof (.imElim E' B' pr' ψ' h') dom cod lhs rhs) :
    dom = rawImComp E' B' pr' ∧ cod = .omega ∧ WfMor pr' E' B' ∧ WfMor ψ' B' .omega ∧
      WfProof h' E' .omega (.comp E' B' .omega ψ' pr') (.comp E' .top .omega .true (.bang E')) := by
  cases h with | imElim hp hψ hh => exact ⟨rfl, rfl, hp, hψ, hh⟩

theorem wfProof_imElimParam_inv {P' E' B' dom cod : RawOb} {pr' ρ' lhs rhs : RawMor}
    {h' : RawProof} (h : WfProof (.imElimParam P' E' B' pr' ρ' h') dom cod lhs rhs) :
    dom = rawProd P' (rawImComp E' B' pr') ∧ cod = .omega ∧ lhs = ρ' ∧
      rhs = .comp (rawProd P' (rawImComp E' B' pr')) .top .omega .true (.bang (rawProd P' (rawImComp E' B' pr'))) ∧
      WfOb P' ∧ WfMor pr' E' B' ∧ WfMor ρ' (rawProd P' (rawImComp E' B' pr')) .omega ∧
      WfProof h' (rawProd P' E') .omega
        (.comp (rawProd P' E') (rawProd P' (rawImComp E' B' pr')) .omega ρ' (rawImParamMap P' E' B' pr'))
        (.comp (rawProd P' E') .top .omega .true (.bang (rawProd P' E'))) := by
  cases h with | imElimParam hP hp hρ hh => exact ⟨rfl, rfl, rfl, rfl, hP, hp, hρ, hh⟩

theorem wfProof_imDescParamBeta_inv {P' E' B' Z' dom cod : RawOb}
    {pr' f' lhs rhs : RawMor} {hResp' : RawProof}
    (h : WfProof (.imDescParamBeta P' E' B' Z' pr' f' hResp') dom cod lhs rhs) :
    dom = rawProd P' E' ∧ cod = Z' ∧ WfOb P' ∧ WfOb Z' ∧
      WfMor pr' E' B' ∧ WfMor f' (rawProd P' E') Z' ∧
      WfProof hResp' (rawProd P' (.fib E' E' B' pr' pr')) Z'
        (.comp (rawProd P' (.fib E' E' B' pr' pr')) (rawProd P' E') Z' f'
          (rawProdMap P' (.fib E' E' B' pr' pr') P' E' (.id P') (.pi1 E' E' B' pr' pr')))
        (.comp (rawProd P' (.fib E' E' B' pr' pr')) (rawProd P' E') Z' f'
          (rawProdMap P' (.fib E' E' B' pr' pr') P' E' (.id P') (.pi2 E' E' B' pr' pr'))) := by
  cases h with | imDescParamBeta hP hZ hp hf hr => exact ⟨rfl, rfl, hP, hZ, hp, hf, hr⟩

theorem wfProof_diagElim_inv {Γ' X' dom cod : RawOb} {m' : RawProof}
    {t' u' lhs rhs : RawMor} {h' : RawProof}
    (h : WfProof (.diagElim Γ' X' m' t' u' h') dom cod lhs rhs) :
    dom = Γ' ∧ cod = X' ∧ lhs = t' ∧ rhs = u' ∧ WfOb Γ' ∧ WfOb X' ∧
      WfProof m' (.fib X' X' (rawProd X' X') (rawDiag X') (rawDiag X')) X'
        (.pi1 X' X' (rawProd X' X') (rawDiag X') (rawDiag X'))
        (.pi2 X' X' (rawProd X' X') (rawDiag X') (rawDiag X')) ∧
      WfMor t' Γ' X' ∧ WfMor u' Γ' X' ∧
      WfProof h' Γ' .omega
        (.comp Γ' (rawProd X' X') .omega (.chi X' (rawProd X' X') (rawDiag X') m') (rawPair Γ' X' X' t' u'))
        (.comp Γ' .top .omega .true (.bang Γ')) := by
  cases h with | diagElim hΓ hX hm ht hu hh => exact ⟨rfl, rfl, rfl, rfl, hΓ, hX, hm, ht, hu, hh⟩

private theorem except_ne_outOfFuel {α β : Type} {e : ReadbackError}
    (h : (.error e : Except ReadbackError β) ≠ .error .outOfFuel) :
    (.error e : Except ReadbackError α) ≠ .error .outOfFuel :=
  fun hc => h (congrArg Except.error (Except.error.inj hc))

def bindEx {α β : Type} (x : Except ReadbackError α) (k : α → Except ReadbackError β) :
    Except ReadbackError β :=
  match x with
  | .error e => .error e
  | .ok a => k a

private theorem bindEx_mono_nonFuel {α β : Type}
    {x₁ x₂ : Except ReadbackError α} {k₁ k₂ : α → Except ReadbackError β}
    {r : Except ReadbackError β} (hr : r ≠ .error .outOfFuel)
    (hx : ∀ r', r' ≠ .error .outOfFuel → x₁ = r' → x₂ = r')
    (hk : ∀ a, x₁ = .ok a → k₁ a = r → k₂ a = r)
    (h : bindEx x₁ k₁ = r) :
    bindEx x₂ k₂ = r := by
  cases hx₁ : x₁ with
  | error e =>
    rw [hx₁] at h
    dsimp only [bindEx] at h
    cases h
    have he : (.error e : Except ReadbackError α) ≠ .error .outOfFuel :=
      fun hc => hr (congrArg Except.error (Except.error.inj hc))
    rw [hx (.error e) he hx₁]
    rfl
  | ok a =>
    have hOk := hx (.ok a) (by intro c; cases c) hx₁
    dsimp only [bindEx]
    rw [hOk]
    exact hk a hx₁ (by rw [hx₁] at h; exact h)

def bindOptEx {α β : Type} (msg : String) (o : Option α)
    (k : α → Except ReadbackError β) : Except ReadbackError β :=
  match o with
  | none => .error (.proofCheckFailed msg)
  | some a => k a

private theorem bindOptEx_mono_nonFuel {α β : Type} {msg : String} {o : Option α}
    {k₁ k₂ : α → Except ReadbackError β} {r : Except ReadbackError β}
    (hk : ∀ a, o = some a → k₁ a = r → k₂ a = r)
    (h : bindOptEx msg o k₁ = r) :
    bindOptEx msg o k₂ = r := by
  cases ho : o with
  | none => rw [ho] at h; dsimp only [bindOptEx] at h ⊢; exact h
  | some a => rw [ho] at h; dsimp only [bindOptEx] at h ⊢; exact hk a ho h

private def orElseNonFuel {α : Type}
    (x : Except ReadbackError α) (fb : Unit → Except ReadbackError α) :
    Except ReadbackError α :=
  match x with
  | .ok a => .ok a
  | .error .outOfFuel => .error .outOfFuel
  | .error _ => fb ()

private theorem orElseNonFuel_mono {α : Type}
    {x₁ x₂ : Except ReadbackError α} {fb₁ fb₂ : Unit → Except ReadbackError α}
    {r : Except ReadbackError α} (hr : r ≠ .error .outOfFuel)
    (hx : ∀ r', r' ≠ .error .outOfFuel → x₁ = r' → x₂ = r')
    (hfb : fb₁ () = r → fb₂ () = r)
    (h : orElseNonFuel x₁ fb₁ = r) :
    orElseNonFuel x₂ fb₂ = r := by
  cases hx₁ : x₁ with
  | ok a =>
    rw [hx₁] at h
    dsimp only [orElseNonFuel] at h
    rw [hx (.ok a) (by intro c; cases c) hx₁]
    exact h
  | error e =>
    cases e with
    | outOfFuel =>
      rw [hx₁] at h
      dsimp only [orElseNonFuel] at h
      exact False.elim (hr h.symm)
    | impureTerm | vmError _ | unsupportedMorph _ | proofCheckFailed _ =>
      rw [hx₁] at h
      dsimp only [orElseNonFuel] at h
      rw [hx (.error _) (by intro c; cases c) hx₁]
      exact hfb h

def isCoreReadbackMor : RawMor → Bool
  | .id _ => true
  | .comp _ _ _ g h => isCoreReadbackMor g && isCoreReadbackMor h
  | .bang _ => true
  | .pi1 _ _ _ _ _ => true
  | .pi2 _ _ _ _ _ => true
  | .fib _ _ _ _ _ _ u w _ => isCoreReadbackMor u && isCoreReadbackMor w
  | .eval _ _ => true
  | .curry _ _ _ body => isCoreReadbackMor body
  | .zero => true
  | .suc => true
  | .natRec _ z s => isCoreReadbackMor z && isCoreReadbackMor s
  | .true => true
  | .chi _ _ _ _ => true
  | .omega _ _ g _ =>
    match g with
    | .id _ => true
    | _ => false
  | .im _ _ _ => true
  | .imDescParam _ _ _ _ _ _ _ => false

structure RawEq (X Y : RawOb) (f g : RawMor) : Type where
  raw    : RawProof
  hWf    : WfProof raw X Y f g
  hPure  : raw.isPure = true
  hDomP  : X.isPure = true
  hCodP  : Y.isPure = true
  hLhsP  : f.isPure = true
  hRhsP  : g.isPure = true
  hLhsWf : WfMor f X Y
  hRhsWf : WfMor g X Y

def castRawEq {X Y : RawOb} {f₁ f₂ g₁ g₂ : RawMor}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (r : RawEq X Y f₁ g₁) : RawEq X Y f₂ g₂ := by
  cases hf; cases hg; exact r

def reOfProof {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) (hp : p.isPure = true) :
    RawEq X.raw Y.raw f.raw g.raw :=
  { raw    := p.raw
    hWf    := p.wf
    hPure  := hp
    hDomP  := Proof.dom_isPure hp
    hCodP  := Proof.cod_isPure hp
    hLhsP  := Proof.lhs_isPure hp
    hRhsP  := Proof.rhs_isPure hp
    hLhsWf := f.wf
    hRhsWf := g.wf }

def reRefl {X Y : RawOb} {f : RawMor}
    (hf : WfMor f X Y) (hDomP : X.isPure = true) (hCodP : Y.isPure = true) (hfP : f.isPure = true) :
    RawEq X Y f f :=
  { raw    := .refl X Y f
    hWf    := .refl hf
    hPure  := bool_and_intro' (bool_and_intro' hDomP hCodP) hfP
    hDomP  := hDomP
    hCodP  := hCodP
    hLhsP  := hfP
    hRhsP  := hfP
    hLhsWf := hf
    hRhsWf := hf }

def reSym {X Y : RawOb} {f g : RawMor} (p : RawEq X Y f g) : RawEq X Y g f :=
  { raw    := .sym X Y f g p.raw
    hWf    := .sym p.hWf
    hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                p.hDomP p.hCodP) p.hLhsP) p.hRhsP) p.hPure
    hDomP  := p.hDomP
    hCodP  := p.hCodP
    hLhsP  := p.hRhsP
    hRhsP  := p.hLhsP
    hLhsWf := p.hRhsWf
    hRhsWf := p.hLhsWf }

def reTrans {X Y : RawOb} {f g h : RawMor}
    (p : RawEq X Y f g) (q : RawEq X Y g h) : RawEq X Y f h :=
  { raw    := .trans X Y f g h p.raw q.raw
    hWf    := .trans p.hWf q.hWf
    hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                (bool_and_intro' p.hDomP p.hCodP) p.hLhsP) p.hRhsP) q.hRhsP) p.hPure) q.hPure
    hDomP  := p.hDomP
    hCodP  := p.hCodP
    hLhsP  := p.hLhsP
    hRhsP  := q.hRhsP
    hLhsWf := p.hLhsWf
    hRhsWf := q.hRhsWf }

def reCong {X Y Z : RawOb} {f₁ f₂ g₁ g₂ : RawMor}
    (p : RawEq Y Z f₁ f₂) (q : RawEq X Y g₁ g₂) :
    RawEq X Z (.comp X Y Z f₁ g₁) (.comp X Y Z f₂ g₂) :=
  { raw    := .cong X Y Z f₁ f₂ g₁ g₂ p.raw q.raw
    hWf    := .cong p.hWf q.hWf
    hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                (bool_and_intro' (bool_and_intro' (bool_and_intro'
                  q.hDomP p.hDomP) p.hCodP) p.hLhsP) p.hRhsP) q.hLhsP) q.hRhsP) p.hPure) q.hPure
    hDomP  := q.hDomP
    hCodP  := p.hCodP
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                q.hDomP p.hDomP) p.hCodP) p.hLhsP) q.hLhsP
    hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                q.hDomP p.hDomP) p.hCodP) p.hRhsP) q.hRhsP
    hLhsWf := .comp p.hLhsWf q.hLhsWf
    hRhsWf := .comp p.hRhsWf q.hRhsWf }

def reCongR {X Y Z : RawOb} {f g₁ g₂ : RawMor}
    (hf : WfMor f Y Z) (hYP : Y.isPure = true) (hZP : Z.isPure = true) (hfP : f.isPure = true)
    (q : RawEq X Y g₁ g₂) :
    RawEq X Z (.comp X Y Z f g₁) (.comp X Y Z f g₂) :=
  reCong (reRefl hf hYP hZP hfP) q

def reCongL {X Y Z : RawOb} {f₁ f₂ g : RawMor}
    (p : RawEq Y Z f₁ f₂)
    (hg : WfMor g X Y) (hXP : X.isPure = true) (hYP : Y.isPure = true) (hgP : g.isPure = true) :
    RawEq X Z (.comp X Y Z f₁ g) (.comp X Y Z f₂ g) :=
  reCong p (reRefl hg hXP hYP hgP)

def reAss {X Y Z U : RawOb} {f g h : RawMor}
    (hf : WfMor f Z U) (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (hX : X.isPure = true) (hY : Y.isPure = true) (hZ : Z.isPure = true) (hU : U.isPure = true)
    (hfP : f.isPure = true) (hgP : g.isPure = true) (hhP : h.isPure = true) :
    RawEq X U (.comp X Y U (.comp Y Z U f g) h) (.comp X Z U f (.comp X Y Z g h)) :=
  { raw    := .ass X Y Z U f g h
    hWf    := .ass hf hg hh
    hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                (bool_and_intro' (bool_and_intro' hX hY) hZ) hU) hfP) hgP) hhP
    hDomP  := hX
    hCodP  := hU
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hU)
                (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY hZ) hU) hfP) hgP)) hhP
    hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hZ) hU) hfP)
                (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hgP) hhP)
    hLhsWf := .comp (.comp hf hg) hh
    hRhsWf := .comp hf (.comp hg hh) }

def reLeftId {X Y : RawOb} {f : RawMor}
    (hf : WfMor f X Y) (hX : X.isPure = true) (hY : Y.isPure = true) (hfP : f.isPure = true) :
    RawEq X Y (.comp X Y Y (.id Y) f) f :=
  { raw    := .leftId X Y f
    hWf    := .leftId hf
    hPure  := bool_and_intro' (bool_and_intro' hX hY) hfP
    hDomP  := hX
    hCodP  := hY
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hY) hY) hfP
    hRhsP  := hfP
    hLhsWf := .comp (.id (wfMor_obs hf).2) hf
    hRhsWf := hf }

def reRightId {X Y : RawOb} {f : RawMor}
    (hf : WfMor f X Y) (hX : X.isPure = true) (hY : Y.isPure = true) (hfP : f.isPure = true) :
    RawEq X Y (.comp X X Y f (.id X)) f :=
  { raw    := .rightId X Y f
    hWf    := .rightId hf
    hPure  := bool_and_intro' (bool_and_intro' hX hY) hfP
    hDomP  := hX
    hCodP  := hY
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hX) hY) hfP) hX
    hRhsP  := hfP
    hLhsWf := .comp hf (.id (wfMor_obs hf).1)
    hRhsWf := hf }

def reTerm {X : RawOb} {f g : RawMor}
    (hf : WfMor f X .top) (hg : WfMor g X .top)
    (hX : X.isPure = true) (hfP : f.isPure = true) (hgP : g.isPure = true) :
    RawEq X .top f g :=
  { raw    := .term X f g
    hWf    := .term hf hg
    hPure  := bool_and_intro' (bool_and_intro' hX hfP) hgP
    hDomP  := hX
    hCodP  := rfl
    hLhsP  := hfP
    hRhsP  := hgP
    hLhsWf := hf
    hRhsWf := hg }

def reFib1 {X Y S Z : RawOb} {f g u v : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hX : X.isPure = true) (hY : Y.isPure = true) (hS : S.isPure = true) (hZ : Z.isPure = true)
    (hfP : f.isPure = true) (hgP : g.isPure = true) (huP : u.isPure = true) (hvP : v.isPure = true)
    (p : RawEq Z S (.comp Z X S f u) (.comp Z Y S g v)) :
    RawEq Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p.raw)) u :=
  let hFibP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
  let hPi1P := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
  let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hZ) hfP) hgP) huP) hvP) p.hPure
  { raw    := .fib1 X Y S Z f g u v p.raw
    hWf    := .fib1 hf hg hu hv p.hWf
    hPure  := hFibMorP
    hDomP  := hZ
    hCodP  := hX
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hFibP) hX) hPi1P) hFibMorP
    hRhsP  := huP
    hLhsWf := .comp (.pi1 hf hg) (.fib hf hg hu hv p.hWf)
    hRhsWf := hu }

def reFib2 {X Y S Z : RawOb} {f g u v : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hX : X.isPure = true) (hY : Y.isPure = true) (hS : S.isPure = true) (hZ : Z.isPure = true)
    (hfP : f.isPure = true) (hgP : g.isPure = true) (huP : u.isPure = true) (hvP : v.isPure = true)
    (p : RawEq Z S (.comp Z X S f u) (.comp Z Y S g v)) :
    RawEq Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p.raw)) v :=
  let hFibP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
  let hPi2P := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
  let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hZ) hfP) hgP) huP) hvP) p.hPure
  { raw    := .fib2 X Y S Z f g u v p.raw
    hWf    := .fib2 hf hg hu hv p.hWf
    hPure  := hFibMorP
    hDomP  := hZ
    hCodP  := hY
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hFibP) hY) hPi2P) hFibMorP
    hRhsP  := hvP
    hLhsWf := .comp (.pi2 hf hg) (.fib hf hg hu hv p.hWf)
    hRhsWf := hv }

def reFibUnique {X Y S Z : RawOb} {f g a b : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (ha : WfMor a Z (.fib X Y S f g)) (hb : WfMor b Z (.fib X Y S f g))
    (hX : X.isPure = true) (hY : Y.isPure = true) (hS : S.isPure = true) (hZ : Z.isPure = true)
    (hfP : f.isPure = true) (hgP : g.isPure = true) (haP : a.isPure = true) (hbP : b.isPure = true)
    (p₁ : RawEq Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
                     (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b))
    (p₂ : RawEq Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
                     (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b)) :
    RawEq Z (.fib X Y S f g) a b :=
  let hFibP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
  { raw    := .fibUnique X Y S Z f g a b p₁.raw p₂.raw
    hWf    := .fibUnique hf hg ha hb p₁.hWf p₂.hWf
    hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                  hX hY) hS) hZ) hfP) hgP) haP) hbP) p₁.hPure) p₂.hPure
    hDomP  := hZ
    hCodP  := hFibP
    hLhsP  := haP
    hRhsP  := hbP
    hLhsWf := ha
    hRhsWf := hb }

def reRecZ {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hX : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true) :
    RawEq .top X (.comp .top .nat X (.natRec X z s) .zero) z :=
  let hRecP := bool_and_intro' (bool_and_intro' hX hzP) hsP
  { raw    := .recZ X z s
    hWf    := .recZ hz hs
    hPure  := hRecP
    hDomP  := rfl
    hCodP  := hX
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl rfl) hX) hRecP) rfl
    hRhsP  := hzP
    hLhsWf := .comp (.natRec hz hs) .zero
    hRhsWf := hz }

def reRecS {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hX : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true) :
    RawEq .nat X (.comp .nat .nat X (.natRec X z s) .suc) (.comp .nat X X s (.natRec X z s)) :=
  let hRecP := bool_and_intro' (bool_and_intro' hX hzP) hsP
  { raw    := .recS X z s
    hWf    := .recS hz hs
    hPure  := hRecP
    hDomP  := rfl
    hCodP  := hX
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl rfl) hX) hRecP) rfl
    hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hX) hX) hsP) hRecP
    hLhsWf := .comp (.natRec hz hs) .suc
    hRhsWf := .comp hs (.natRec hz hs) }

def reOmegaFactor {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hm : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hX : X.isPure = true) (hY : Y.isPure = true) (hfP : f.isPure = true) (hmP : mono.isPure = true) :
    RawEq (.fib Y .top .omega (.chi X Y f mono) .true) Y
      (.comp (.fib Y .top .omega (.chi X Y f mono) .true) X Y f (.omega X Y f mono))
      (.pi1 Y .top .omega (.chi X Y f mono) .true) :=
  let hChiP := bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hfP) hmP
  let hSrcP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY rfl) rfl) hChiP) rfl
  let hOmP := hChiP
  { raw    := .omegaFactor X Y f mono
    hWf    := .omegaFactor hf hm
    hPure  := hChiP
    hDomP  := hSrcP
    hCodP  := hY
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hSrcP hX) hY) hfP) hOmP
    hRhsP  := hSrcP
    hLhsWf := .comp hf (.omega hf hm)
    hRhsWf := .pi1 (.chi hf hm) .true }

def rePair1 {Z X Y : RawOb} {u v : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (huP : u.isPure = true) (hvP : v.isPure = true) :
    RawEq Z X (.comp Z (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) (rawPair Z X Y u v)) u :=
  let obsU := wfMor_obs hu
  let obsV := wfMor_obs hv
  let hBX := WfMor.bang obsU.2
  let hBY := WfMor.bang obsV.2
  reFib1 hBX hBY hu hv hX hY rfl hZ hX hY huP hvP
    (reTerm (.comp hBX hu) (.comp hBY hv) hZ
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hX) rfl) hX) huP)
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hY) rfl) hY) hvP))

def rePair2 {Z X Y : RawOb} {u v : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (huP : u.isPure = true) (hvP : v.isPure = true) :
    RawEq Z Y (.comp Z (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) (rawPair Z X Y u v)) v :=
  let obsU := wfMor_obs hu
  let obsV := wfMor_obs hv
  let hBX := WfMor.bang obsU.2
  let hBY := WfMor.bang obsV.2
  reFib2 hBX hBY hu hv hX hY rfl hZ hX hY huP hvP
    (reTerm (.comp hBX hu) (.comp hBY hv) hZ
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hX) rfl) hX) huP)
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hY) rfl) hY) hvP))

def rePairUnique (Z X Y : RawOb) {a b : RawMor}
    (hX : X.isPure = true) (hY : Y.isPure = true) (hZ : Z.isPure = true)
    (ha : WfMor a Z (rawProd X Y)) (hb : WfMor b Z (rawProd X Y))
    (haP : a.isPure = true) (hbP : b.isPure = true)
    (p₁ : RawEq Z X (.comp Z (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) a)
                     (.comp Z (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) b))
    (p₂ : RawEq Z Y (.comp Z (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) a)
                     (.comp Z (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) b)) :
    RawEq Z (rawProd X Y) a b :=
  let obsA := wfOb_fib_inv (wfMor_obs ha).2
  reFibUnique obsA.2.2.2.1 obsA.2.2.2.2 ha hb hX hY rfl hZ hX hY haP hbP p₁ p₂

def rePairComp {W Z X Y : RawOb} {u v h : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y) (hh : WfMor h W Z)
    (hW : W.isPure = true) (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (huP : u.isPure = true) (hvP : v.isPure = true) (hhP : h.isPure = true) :
    RawEq W (rawProd X Y)
      (.comp W Z (rawProd X Y) (rawPair Z X Y u v) h)
      (rawPair W X Y (.comp W Z X u h) (.comp W Z Y v h)) :=
  let obsU := wfMor_obs hu
  let obsV := wfMor_obs hv
  let hP := rawProd X Y
  let hProdP := rawProd_isPure X Y hX hY
  let hPi1 : WfMor (.pi1 X Y .top (.bang X) (.bang Y)) hP X := .pi1 (.bang obsU.2) (.bang obsV.2)
  let hPi2 : WfMor (.pi2 X Y .top (.bang X) (.bang Y)) hP Y := .pi2 (.bang obsU.2) (.bang obsV.2)
  let pairUV := rawPair Z X Y u v
  let hPairUV : WfMor pairUV Z hP := rawPair_wf hu hv
  let hPairUVP := rawPair_isPure Z X Y u v hZ hX hY huP hvP
  let uh := RawMor.comp W Z X u h
  let vh := RawMor.comp W Z Y v h
  let hUH : WfMor uh W X := .comp hu hh
  let hVH : WfMor vh W Y := .comp hv hh
  let hUHP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hW hZ) hX) huP) hhP
  let hVHP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hW hZ) hY) hvP) hhP
  let pairComp := rawPair W X Y uh vh
  let hPairComp : WfMor pairComp W hP := rawPair_wf hUH hVH
  let hPairCompP := rawPair_isPure W X Y uh vh hW hX hY hUHP hVHP
  let rp1UV := rePair1 hu hv hZ hX hY huP hvP
  let rp2UV := rePair2 hu hv hZ hX hY huP hvP
  let rp1Comp := rePair1 hUH hVH hW hX hY hUHP hVHP
  let rp2Comp := rePair2 hUH hVH hW hX hY hUHP hVHP
  let p₁ :=
    reTrans
      (reSym (reAss hPi1 hPairUV hh hW hZ hProdP hX hProdP hPairUVP hhP))
      (reTrans (reCongL rp1UV hh hW hZ hhP) (reSym rp1Comp))
  let p₂ :=
    reTrans
      (reSym (reAss hPi2 hPairUV hh hW hZ hProdP hY hProdP hPairUVP hhP))
      (reTrans (reCongL rp2UV hh hW hZ hhP) (reSym rp2Comp))
  rePairUnique W X Y hX hY hW (.comp hPairUV hh) hPairComp
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hW hZ) hProdP) hPairUVP) hhP)
    hPairCompP p₁ p₂

def rePairCong (Z X Y : RawOb) {u₁ u₂ v₁ v₂ : RawMor}
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (pu : RawEq Z X u₁ u₂) (pv : RawEq Z Y v₁ v₂) :
    RawEq Z (rawProd X Y) (rawPair Z X Y u₁ v₁) (rawPair Z X Y u₂ v₂) :=
  let p₁ :=
    reTrans (rePair1 pu.hLhsWf pv.hLhsWf hZ hX hY pu.hLhsP pv.hLhsP)
      (reTrans pu (reSym (rePair1 pu.hRhsWf pv.hRhsWf hZ hX hY pu.hRhsP pv.hRhsP)))
  let p₂ :=
    reTrans (rePair2 pu.hLhsWf pv.hLhsWf hZ hX hY pu.hLhsP pv.hLhsP)
      (reTrans pv (reSym (rePair2 pu.hRhsWf pv.hRhsWf hZ hX hY pu.hRhsP pv.hRhsP)))
  rePairUnique Z X Y hX hY hZ (rawPair_wf pu.hLhsWf pv.hLhsWf) (rawPair_wf pu.hRhsWf pv.hRhsWf)
    (rawPair_isPure Z X Y u₁ v₁ hZ hX hY pu.hLhsP pv.hLhsP)
    (rawPair_isPure Z X Y u₂ v₂ hZ hX hY pu.hRhsP pv.hRhsP) p₁ p₂

def reBetaExp {W X Y Z : RawOb} {f u v : RawMor}
    (hf : WfMor f (rawProd Z X) Y) (hu : WfMor u W Z) (hv : WfMor v W X)
    (hW : W.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true) (hZ : Z.isPure = true)
    (hfP : f.isPure = true) (huP : u.isPure = true) (hvP : v.isPure = true) :
    RawEq W Y
      (.comp W (rawProd (.exp Y X) X) Y (.eval X Y)
        (rawPair W (.exp Y X) X (.comp W Z (.exp Y X) (.curry X Y Z f) u) v))
      (.comp W (rawProd Z X) Y f (rawPair W Z X u v)) :=
  let obsU := wfMor_obs hu
  let obsV := wfMor_obs hv
  let obsF := wfMor_obs hf
  let hObZ := obsU.2
  let hObX := obsV.2
  let hObY := obsF.2
  let zx := rawProd Z X
  let hZXP := rawProd_isPure Z X hZ hX
  let fx := rawProd (.exp Y X) X
  let hExpP := bool_and_intro' hY hX
  let hFXP := rawProd_isPure (.exp Y X) X hExpP hX
  let hEvalP := bool_and_intro' hX hY
  let h := rawPair W Z X u v
  let hh : WfMor h W zx := rawPair_wf hu hv
  let hhP := rawPair_isPure W Z X u v hW hZ hX huP hvP
  let pi1ZX : WfMor (.pi1 Z X .top (.bang Z) (.bang X)) zx Z := .pi1 (.bang hObZ) (.bang hObX)
  let pi2ZX : WfMor (.pi2 Z X .top (.bang Z) (.bang X)) zx X := .pi2 (.bang hObZ) (.bang hObX)
  let cf : WfMor (.curry X Y Z f) Z (.exp Y X) := .curry hObX hObY hObZ hf
  let hCfP := bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hfP
  let midFst := RawMor.comp zx Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))
  let hMidFst : WfMor midFst zx (.exp Y X) := .comp cf pi1ZX
  let hMidFstP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZXP hZ) hExpP) hCfP) hZXP
  let midPair := rawPair zx (.exp Y X) X midFst (.pi2 Z X .top (.bang Z) (.bang X))
  let hMidPairP := rawPair_isPure zx (.exp Y X) X midFst (.pi2 Z X .top (.bang Z) (.bang X)) hZXP hExpP hX hMidFstP hZXP
  let p₁ :=
    reTrans
      (reCongR cf hZ hExpP hCfP (reSym (rePair1 hu hv hW hZ hX huP hvP)))
      (reSym (reAss cf pi1ZX hh hW hZXP hZ hExpP hCfP hZXP hhP))
  let p₂ := reSym (rePair2 hu hv hW hZ hX huP hvP)
  let step1 :=
    reTrans (rePairCong W (.exp Y X) X hW hExpP hX p₁ p₂)
      (reSym (rePairComp hMidFst pi2ZX hh hW hZXP hExpP hX hMidFstP hZXP hhP))
  let qCurry :=
    reTerm
      (.comp (.bang (.exp hObY hObX)) hMidFst)
      (.comp (.bang hObX) pi2ZX)
      hZXP
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZXP hExpP) rfl) hExpP) hMidFstP)
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZXP hX) rfl) hX) hZXP)
  let cEval : RawEq zx Y (.comp zx fx Y (.eval X Y) midPair) f :=
    { raw    := .curryEval X Y Z f qCurry.raw
      hWf    := .curryEval hObX hObY hObZ hf qCurry.hWf
      hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hfP) qCurry.hPure
      hDomP  := hZXP
      hCodP  := hY
      hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZXP hFXP) hY) hEvalP) hMidPairP
      hRhsP  := hfP
      hLhsWf := .comp (.eval hObX hObY) (rawPair_wf hMidFst pi2ZX)
      hRhsWf := hf }
  let step2 := reCongL cEval hh hW hZXP hhP
  let hEvalWf : WfMor (.eval X Y) fx Y := .eval hObX hObY
  let step3 :=
    reTrans
      (reSym (reAss hEvalWf (rawPair_wf hMidFst pi2ZX) hh hW hZXP hFXP hY hEvalP hMidPairP hhP))
      step2
  reTrans (reCongR hEvalWf hFXP hY hEvalP step1) step3

def reToMonic {T X Y : RawOb} {f : RawMor} {mono : RawProof} {i j : RawMor}
    (hf : WfMor f X Y) (hi : WfMor i T X) (hj : WfMor j T X)
    (hm : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hX : X.isPure = true) (hY : Y.isPure = true)
    (hfP : f.isPure = true) (hiP : i.isPure = true) (hjP : j.isPure = true) (hmP : mono.isPure = true)
    (p : RawEq T Y (.comp T X Y f i) (.comp T X Y f j)) :
    RawEq T X i j :=
  let F := RawOb.fib X X Y f f
  let hFP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hX) hY) hfP) hfP
  let hTP := p.hDomP
  let u := RawMor.fib X X Y T f f i j p.raw
  let hu : WfMor u T F := .fib hf hf hi hj p.hWf
  let huP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hX) hY) hTP) hfP) hfP) hiP) hjP) p.hPure
  let mEq : RawEq F X (.pi1 X X Y f f) (.pi2 X X Y f f) :=
    { raw    := mono
      hWf    := hm
      hPure  := hmP
      hDomP  := hFP
      hCodP  := hX
      hLhsP  := hFP
      hRhsP  := hFP
      hLhsWf := .pi1 hf hf
      hRhsWf := .pi2 hf hf }
  let fib1Eq : RawEq T X (.comp T F X (.pi1 X X Y f f) u) i :=
    reFib1 hf hf hi hj hX hX hY hTP hfP hfP hiP hjP p
  let fib2Eq : RawEq T X (.comp T F X (.pi2 X X Y f f) u) j :=
    reFib2 hf hf hi hj hX hX hY hTP hfP hfP hiP hjP p
  reTrans (reSym fib1Eq) (reTrans (reCongL mEq hu hTP hFP huP) fib2Eq)

def reImDescParamBeta
    {P E B Z : RawOb} {pr f : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hZ : WfOb Z) (hPr : WfMor pr E B) (hf : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hBP : B.isPure = true) (hZP : Z.isPure = true)
    (hPrP : pr.isPure = true) (hfP : f.isPure = true) (hRespP : hResp.isPure = true) :
    RawEq (rawProd P E) Z
      (.comp (rawProd P E) (rawProd P (rawImComp E B pr)) Z
        (.imDescParam P E B Z pr f hResp) (rawImParamMap P E B pr))
      f :=
  let hPE := rawProd_isPure P E hPP hEP
  let hI := rawImComp_isPure E B pr hEP hBP hPrP
  let hPI := rawProd_isPure P (rawImComp E B pr) hPP hI
  let hDescP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' hPP hEP) hBP) hZP) hPrP) hfP) hRespP
  let hPmP := rawImParamMap_isPure P E B pr hPP hEP hBP hPrP
  { raw    := .imDescParamBeta P E B Z pr f hResp
    hWf    := .imDescParamBeta hP hZ hPr hf hRespWf
    hPure  := hDescP
    hDomP  := hPE
    hCodP  := hZP
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPE hPI) hZP) hDescP) hPmP
    hRhsP  := hfP
    hLhsWf := .comp (.imDescParam hP hZ hPr hf hRespWf) (rawImParamMap_wf hP hPr)
    hRhsWf := hf }

def reOfRawProof {X Y : RawOb} {f g : RawMor}
    (p : RawProof) (hWf : WfProof p X Y f g) (hp : p.isPure = true) : RawEq X Y f g :=
  let hEnds := wfProof_endpoints_isPure hWf hp
  let hMors := wfProof_wfMor' hWf
  { raw    := p
    hWf    := hWf
    hPure  := hp
    hDomP  := hEnds.1
    hCodP  := hEnds.2.1
    hLhsP  := hEnds.2.2.1
    hRhsP  := hEnds.2.2.2
    hLhsWf := hMors.1
    hRhsWf := hMors.2 }

def reChiComm {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y) (hm : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hX : X.isPure = true) (hY : Y.isPure = true) (hfP : f.isPure = true) (hmP : mono.isPure = true) :
    RawEq X .omega (.comp X Y .omega (.chi X Y f mono) f) (.comp X .top .omega .true (.bang X)) :=
  let hChiP := bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hfP) hmP
  { raw    := .chiComm X Y f mono
    hWf    := .chiComm hf hm
    hPure  := hChiP
    hDomP  := hX
    hCodP  := rfl
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) rfl) hChiP) hfP
    hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX rfl) rfl) rfl) hX
    hLhsWf := .comp (.chi hf hm) hf
    hRhsWf := .comp .true (.bang (wfMor_obs hf).1) }

def reImIntro {E B : RawOb} {p : RawMor}
    (hp : WfMor p E B) (hE : E.isPure = true) (hB : B.isPure = true) (hpP : p.isPure = true) :
    RawEq E .omega (.comp E B .omega (.im E B p) p) (.comp E .top .omega .true (.bang E)) :=
  let hImP := bool_and_intro' (bool_and_intro' hE hB) hpP
  { raw    := .imIntro E B p
    hWf    := .imIntro hp
    hPure  := hImP
    hDomP  := hE
    hCodP  := rfl
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hE hB) rfl) hImP) hpP
    hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hE rfl) rfl) rfl) hE
    hLhsWf := .comp (.im hp) hp
    hRhsWf := .comp .true (.bang (wfMor_obs hp).1) }

-- ============================================================
-- Section 3: Linear-Sharing `divModSucc` Proof Factoring (Zero Axioms)
-- ============================================================

def divModStepBody : ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) :=
  let Δ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let q : Δ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let r : Δ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let d' : Δ ⟶ Ob.nat := Mor.snd
  let atWrap : Δ ⟶ Ob.nat := monus ∘ Mor.pair d' r
  let nextQ : Δ ⟶ Ob.nat := condNat ∘ Mor.pair atWrap (Mor.pair (Mor.suc ∘ q) q)
  let nextR : Δ ⟶ Ob.nat :=
    condNat ∘ Mor.pair atWrap (Mor.pair (Mor.zero ∘ Mor.bang Δ) (Mor.suc ∘ r))
  Mor.pair nextQ nextR

def divModSuccZCurry : Ob.top ⟶ ((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat) :=
  Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))

def divModSuccBody :
    (((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat) ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let Γ := (pairNat ^ₜ Ob.nat) ×ₜ Ob.nat
  let q : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.eval
  let r : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.eval
  let d' : Γ ⟶ Ob.nat := Mor.snd
  let atWrap : Γ ⟶ Ob.nat := monus ∘ Mor.pair d' r
  let nextQ : Γ ⟶ Ob.nat := condNat ∘ Mor.pair atWrap (Mor.pair (Mor.suc ∘ q) q)
  let nextR : Γ ⟶ Ob.nat :=
    condNat ∘ Mor.pair atWrap (Mor.pair (Mor.zero ∘ Mor.bang Γ) (Mor.suc ∘ r))
  Mor.pair nextQ nextR

def divModSuccZeroEq (d : Nat) :
    (divModSucc ∘ Mor.pair Mor.zero (Mor.numeral d)) ≅ Mor.pair Mor.zero Mor.zero :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let sCurry : (pairNat ^ₜ Ob.nat) ⟶ (pairNat ^ₜ Ob.nat) := Mor.curry divModSuccBody
  let dMor := Mor.numeral d
  let pFst : ((divModSuccCurried ∘ Mor.fst) ∘ Mor.pair Mor.zero dMor) ≅ (divModSuccZCurry ∘ Mor.id) :=
    Protop.Proof.ass divModSuccCurried Mor.fst (Mor.pair Mor.zero dMor) ⟫
    Proof.compCongR divModSuccCurried (Protop.Proof.pair1 Mor.zero dMor) ⟫
    Protop.Proof.recZ divModSuccZCurry sCurry ⟫
    Protop.Proof.sym (Protop.Proof.rightId divModSuccZCurry)
  let pPair :
      (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair Mor.zero dMor) ≅
        Mor.pair (divModSuccZCurry ∘ Mor.id) dMor :=
    Protop.Proof.pairComp (divModSuccCurried ∘ Mor.fst) Mor.snd (Mor.pair Mor.zero dMor) ⟫
    Protop.Proof.pairCong pFst (Protop.Proof.pair2 Mor.zero dMor)
  Protop.Proof.ass Mor.eval (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd) (Mor.pair Mor.zero dMor) ⟫
  Proof.compCongR Mor.eval pPair ⟫
  Protop.Proof.betaExp (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)) Mor.id dMor ⟫
  Protop.Proof.ass (Mor.pair Mor.zero Mor.zero) (Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.pair Mor.id dMor) ⟫
  Proof.compCongR (Mor.pair Mor.zero Mor.zero) (Protop.Proof.term _ _) ⟫
  Protop.Proof.rightId (Mor.pair Mor.zero Mor.zero)

def divModStepFactor :
    (divModStepBody ∘ Mor.pair Mor.eval Mor.snd) ≅ divModSuccBody :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let Γ := (pairNat ^ₜ Ob.nat) ×ₜ Ob.nat
  let Δ := pairNat ×ₜ Ob.nat
  let σ : Γ ⟶ Δ := Mor.pair Mor.eval Mor.snd
  let pq : ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := pairNat) (Y := Ob.nat)) ∘ σ) ≅
      (Mor.fst ∘ Mor.eval) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.eval Mor.snd)
  let pr : ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := pairNat) (Y := Ob.nat)) ∘ σ) ≅
      (Mor.snd ∘ Mor.eval) :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.eval Mor.snd)
  let pd : (Mor.snd (X := pairNat) (Y := Ob.nat) ∘ σ) ≅ Mor.snd :=
    Protop.Proof.pair2 Mor.eval Mor.snd
  let pat :
      ((monus ∘ Mor.pair (Mor.snd (X := pairNat) (Y := Ob.nat)) (Mor.snd ∘ Mor.fst)) ∘ σ) ≅
        (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval)) :=
    Protop.Proof.ass monus (Mor.pair Mor.snd (Mor.snd ∘ Mor.fst)) σ ⟫
    Proof.compCongR monus
      (Protop.Proof.pairComp Mor.snd (Mor.snd ∘ Mor.fst) σ ⟫
       Protop.Proof.pairCong pd pr)
  let qStep := Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := pairNat) (Y := Ob.nat)
  let pNQ :=
    Protop.Proof.ass condNat _ σ ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ σ ⟫
       Protop.Proof.pairCong pat
         (Protop.Proof.pairComp (Mor.suc ∘ qStep) qStep σ ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass Mor.suc qStep σ ⟫ Proof.compCongR Mor.suc pq)
            pq))
  let pz : ((Mor.zero ∘ Mor.bang Δ) ∘ σ) ≅ (Mor.zero ∘ Mor.bang Γ) :=
    Protop.Proof.ass Mor.zero (Mor.bang Δ) σ ⟫
    Proof.compCongR Mor.zero (Protop.Proof.term _ _)
  let rStep := Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := pairNat) (Y := Ob.nat)
  let pNR :=
    Protop.Proof.ass condNat _ σ ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ σ ⟫
       Protop.Proof.pairCong pat
         (Protop.Proof.pairComp (Mor.zero ∘ Mor.bang Δ) (Mor.suc ∘ rStep) σ ⟫
          Protop.Proof.pairCong pz
            (Protop.Proof.ass Mor.suc rStep σ ⟫ Proof.compCongR Mor.suc pr)))
  Protop.Proof.pairComp
    (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.fst)) (Mor.pair (Mor.suc ∘ qStep) qStep))
    (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.fst)) (Mor.pair (Mor.zero ∘ Mor.bang Δ) (Mor.suc ∘ rStep)))
    σ ⟫
  Protop.Proof.pairCong pNQ pNR

def divModSuccStepToBody (k d : Nat) :
    (divModSucc ∘ Mor.pair (Mor.numeral (k + 1)) (Mor.numeral d)) ≅
      (divModStepBody ∘ Mor.pair (divModSucc ∘ Mor.pair (Mor.numeral k) (Mor.numeral d)) (Mor.numeral d)) :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let sCurry : (pairNat ^ₜ Ob.nat) ⟶ (pairNat ^ₜ Ob.nat) := Mor.curry divModSuccBody
  let kMor := Mor.numeral k
  let k1Mor := Mor.numeral (k + 1)
  let dMor := Mor.numeral d
  let prevCur := divModSuccCurried ∘ kMor
  let pSuc : (divModSuccCurried ∘ k1Mor) ≅ (sCurry ∘ prevCur) :=
    Protop.Proof.sym (Protop.Proof.ass divModSuccCurried Mor.suc kMor) ⟫
    Proof.compCongL (Protop.Proof.recS divModSuccZCurry sCurry) kMor ⟫
    Protop.Proof.ass sCurry divModSuccCurried kMor
  let pFst : ((divModSuccCurried ∘ Mor.fst) ∘ Mor.pair k1Mor dMor) ≅ (sCurry ∘ prevCur) :=
    Protop.Proof.ass divModSuccCurried Mor.fst (Mor.pair k1Mor dMor) ⟫
    Proof.compCongR divModSuccCurried (Protop.Proof.pair1 k1Mor dMor) ⟫
    pSuc
  let pPair :
      (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair k1Mor dMor) ≅
        Mor.pair (sCurry ∘ prevCur) dMor :=
    Protop.Proof.pairComp (divModSuccCurried ∘ Mor.fst) Mor.snd (Mor.pair k1Mor dMor) ⟫
    Protop.Proof.pairCong pFst (Protop.Proof.pair2 k1Mor dMor)
  let hEvalStep :
      (divModSucc ∘ Mor.pair k1Mor dMor) ≅ (divModSuccBody ∘ Mor.pair prevCur dMor) :=
    Protop.Proof.ass Mor.eval (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd) (Mor.pair k1Mor dMor) ⟫
    Proof.compCongR Mor.eval pPair ⟫
    Protop.Proof.betaExp divModSuccBody prevCur dMor
  let hToStep :
      (divModSuccBody ∘ Mor.pair prevCur dMor) ≅
        (divModStepBody ∘ Mor.pair (Mor.eval ∘ Mor.pair prevCur dMor) dMor) :=
    Proof.compCongL (Protop.Proof.sym divModStepFactor) (Mor.pair prevCur dMor) ⟫
    Protop.Proof.ass divModStepBody (Mor.pair Mor.eval Mor.snd) (Mor.pair prevCur dMor) ⟫
    Proof.compCongR divModStepBody
      (Protop.Proof.pairComp Mor.eval Mor.snd (Mor.pair prevCur dMor) ⟫
       Protop.Proof.pairCong (Protop.Proof.refl (Mor.eval ∘ Mor.pair prevCur dMor))
         (Protop.Proof.pair2 prevCur dMor))
  let hEvalBack :
      (Mor.eval ∘ Mor.pair prevCur dMor) ≅ (divModSucc ∘ Mor.pair kMor dMor) :=
    Proof.compCongR Mor.eval
      (Protop.Proof.pairCong
        (Proof.compCongR divModSuccCurried (Protop.Proof.sym (Protop.Proof.pair1 kMor dMor)) ⟫
         Protop.Proof.sym (Protop.Proof.ass divModSuccCurried Mor.fst (Mor.pair kMor dMor)))
        (Protop.Proof.sym (Protop.Proof.pair2 kMor dMor)) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp (divModSuccCurried ∘ Mor.fst) Mor.snd (Mor.pair kMor dMor))) ⟫
    Protop.Proof.sym
      (Protop.Proof.ass Mor.eval (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd) (Mor.pair kMor dMor))
  hEvalStep ⟫ hToStep ⟫ Proof.compCongR divModStepBody (Protop.Proof.pairCong hEvalBack (Protop.Proof.refl dMor))

theorem divModStepBody_isPure : divModStepBody.isPure = true := by
  have _ := monus_isPure
  have _ := condNat_isPure
  prove_pure

theorem divModSuccZCurry_isPure : divModSuccZCurry.isPure = true := by
  prove_pure

theorem divModSuccBody_isPure : divModSuccBody.isPure = true := by
  have _ := monus_isPure
  have _ := condNat_isPure
  prove_pure

theorem divModSuccZeroEq_isPure (d : Nat) : (divModSuccZeroEq d).isPure = true := by
  have _ := divModSucc_isPure
  have _ := divModSuccCurried_isPure
  have _ := @divModSuccZCurry_isPure
  have _ := @divModSuccBody_isPure
  have _ := Mor.numeral_isPure
  prove_pure

theorem divModStepFactor_isPure : divModStepFactor.isPure = true := by
  have _ := @divModStepBody_isPure
  have _ := @divModSuccBody_isPure
  have _ := monus_isPure
  have _ := condNat_isPure
  prove_pure

theorem divModSuccStepToBody_isPure (k d : Nat) : (divModSuccStepToBody k d).isPure = true := by
  have _ := divModSucc_isPure
  have _ := divModSuccCurried_isPure
  have _ := @divModSuccZCurry_isPure
  have _ := @divModSuccBody_isPure
  have _ := @divModStepBody_isPure
  have _ := @divModStepFactor_isPure
  have _ := Mor.numeral_isPure
  prove_pure

theorem pair_raw_eq {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    {ru rv : RawMor} (hu : u.raw = ru) (hv : v.raw = rv) :
    (Mor.pair u v).raw = rawPair Z.raw X.raw Y.raw ru rv := by
  rw [← hu, ← hv]; rfl

theorem ob_top_raw : Ob.top.raw = .top := rfl
theorem ob_nat_raw : Ob.nat.raw = .nat := rfl
theorem ob_prod_raw (X Y : Ob) : (X ×ₜ Y).raw = rawProd X.raw Y.raw := rfl
theorem mor_zero_raw : Mor.zero.raw = rawNumeral 0 := rfl

-- ============================================================
-- Section 4: Computable Intrinsically-Certified Normalizer (Zero Axioms)
-- ============================================================

mutual
  inductive ObsEq : RawOb → Type where
    | id (Y : RawOb) : ObsEq Y
    | constTrue (w : OmegaWit) : ObsEq .omega
    | sym {Y : RawOb} : ObsEq Y → ObsEq Y
    | trans {Y : RawOb} : ObsEq Y → ObsEq Y → ObsEq Y
    | raw {dom Y : RawOb} {lhs rhs vSyn : RawMor} {p : RawProof}
        (hp : WfProof p dom Y lhs rhs) (hpP : p.isPure = true)
        (v : NormVal dom vSyn) : ObsEq Y
    | cong {Y Z : RawOb} {f y₁Syn y₂Syn : RawMor}
        (hf : WfMor f Y Z) (hfP : f.isPure = true)
        (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
        (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y) : ObsEq Z
    | pi1 {X Y S : RawOb} {f g : RawMor}
        (hf : WfMor f X S) (hg : WfMor g Y S)
        (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
        (hPF : f.isPure = true) (hPG : g.isPure = true)
        (plan : ObsEq (.fib X Y S f g)) : ObsEq X
    | pi2 {X Y S : RawOb} {f g : RawMor}
        (hf : WfMor f X S) (hg : WfMor g Y S)
        (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
        (hPF : f.isPure = true) (hPG : g.isPure = true)
        (plan : ObsEq (.fib X Y S f g)) : ObsEq Y
    | fibUnique {X Y S : RawOb} {f g : RawMor}
        (p₁ : ObsEq X) (p₂ : ObsEq Y) : ObsEq (.fib X Y S f g)

  inductive OmegaWit : Type where
    | true : OmegaWit
    | chi (X Y : RawOb) (g : RawMor) (mono : RawProof)
        (ySyn xSyn : RawMor)
        (vx : NormVal X xSyn)
        (eq : RawEq .top Y (.comp .top X Y g xSyn) ySyn)
        (planW : ObsEq Y) : OmegaWit
    | im (E B : RawOb) (pr : RawMor)
        (bSyn eSyn : RawMor)
        (ve : NormVal E eSyn)
        (eq : RawEq .top B (.comp .top E B pr eSyn) bSyn)
        (planW : ObsEq B) : OmegaWit

  inductive FibCompat : (X Y S : RawOb) → (f g syn₁ syn₂ : RawMor) → Type where
    | none {X Y S : RawOb} {f g syn₁ syn₂ : RawMor} :
        FibCompat X Y S f g syn₁ syn₂
    | proof {X Y S Z : RawOb} {f g u w zSyn syn₁ syn₂ : RawMor} {q : RawProof}
        (hZ : WfOb Z) (hZP : Z.isPure = true)
        (hu : WfMor u Z X) (hwM : WfMor w Z Y)
        (huP : u.isPure = true) (hwP : w.isPure = true)
        (hq : WfProof q Z S (.comp Z X S f u) (.comp Z Y S g w))
        (hqP : q.isPure = true)
        (vz : NormVal Z zSyn)
        (eq₁ : RawEq .top X (.comp .top Z X u zSyn) syn₁)
        (eq₂ : RawEq .top Y (.comp .top Z Y w zSyn) syn₂) :
        FibCompat X Y S f g syn₁ syn₂
    | obs {X Y S : RawOb} {f g syn₁ syn₂ : RawMor}
        (plan : ObsEq S) :
        FibCompat X Y S f g syn₁ syn₂

  inductive NormVal : RawOb → RawMor → Type where
    | top : NormVal .top (.id .top)
    | nat (n : Nat) : NormVal .nat (rawNumeral n)
    | fib {X Y S : RawOb} {f g : RawMor} {syn syn₁ syn₂ : RawMor}
        (hf : WfMor f X S) (hg : WfMor g Y S)
        (hPureX : X.isPure = true) (hPureY : Y.isPure = true) (hPureS : S.isPure = true)
        (hPureF : f.isPure = true) (hPureG : g.isPure = true)
        (hWfSyn : WfMor syn .top (.fib X Y S f g)) (hPureSyn : syn.isPure = true)
        (v₁ : NormVal X syn₁) (v₂ : NormVal Y syn₂)
        (p₁ : RawEq .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) syn) syn₁)
        (p₂ : RawEq .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) syn) syn₂)
        (compat : FibCompat X Y S f g syn₁ syn₂) :
        NormVal (.fib X Y S f g) syn
    | exp {Y X envOb : RawOb} {envSyn : RawMor}
        (hY : WfOb Y) (hX : WfOb X) (hEnv : WfOb envOb)
        (hPureY : Y.isPure = true) (hPureX : X.isPure = true) (hPureEnv : envOb.isPure = true)
        (envVal : NormVal envOb envSyn)
        (body : RawMor)
        (hWfBody : WfMor body (rawProd envOb X) Y)
        (hPureBody : body.isPure = true) :
        NormVal (.exp Y X) (.comp .top envOb (.exp Y X) (.curry X Y envOb body) envSyn)
    | omega (syn : RawMor)
        (hWfSyn : WfMor syn .top .omega)
        (hPureSyn : syn.isPure = true) :
        NormVal .omega syn
end

inductive OmegaObs : RawOb → Type where
  | done : OmegaObs .omega
  | pi1 {X Y S : RawOb} {f g : RawMor}
      (hf : WfMor f X S) (hg : WfMor g Y S)
      (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
      (hPF : f.isPure = true) (hPG : g.isPure = true)
      (k : OmegaObs X) : OmegaObs (.fib X Y S f g)
  | pi2 {X Y S : RawOb} {f g : RawMor}
      (hf : WfMor f X S) (hg : WfMor g Y S)
      (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
      (hPF : f.isPure = true) (hPG : g.isPure = true)
      (k : OmegaObs Y) : OmegaObs (.fib X Y S f g)
  | app {X Y : RawOb} {aSyn : RawMor}
      (hX : WfOb X) (hY : WfOb Y) (hPX : X.isPure = true) (hPY : Y.isPure = true)
      (va : NormVal X aSyn)
      (k : OmegaObs Y) : OmegaObs (.exp Y X)

def omegaObs_top_absurd (obs : OmegaObs .top) : False := by cases obs
def omegaObs_nat_absurd (obs : OmegaObs .nat) : False := by cases obs

def NormVal.wfSyn : ∀ {ob : RawOb} {syn : RawMor}, NormVal ob syn → WfMor syn .top ob
  | .top, _, .top => .id .top
  | .nat, _, .nat n => rawNumeral_wf n
  | .fib _ _ _ _ _, _, .fib _ _ _ _ _ _ _ hWfSyn _ _ _ _ _ _ => hWfSyn
  | .exp _ _, _, .exp hY hX hEnv _ _ _ envVal _ hWfBody _ =>
    .comp (.curry hX hY hEnv hWfBody) envVal.wfSyn
  | .omega, _, .omega _ hWfSyn _ => hWfSyn

def NormVal.pureSyn : ∀ {ob : RawOb} {syn : RawMor}, NormVal ob syn → syn.isPure = true
  | .top, _, .top => rfl
  | .nat, _, .nat n => rawNumeral_isPure n
  | .fib _ _ _ _ _, _, .fib _ _ _ _ _ _ _ _ hPureSyn _ _ _ _ _ => hPureSyn
  | .exp _ _, _, .exp _ _ _ hPY hPX hPEnv envVal _ _ hPBody =>
    let hExpP := bool_and_intro' hPY hPX
    let hCurryP := bool_and_intro' (bool_and_intro' (bool_and_intro' hPX hPY) hPEnv) hPBody
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hPEnv) hExpP) hCurryP)
      envVal.pureSyn
  | .omega, _, .omega _ _ hPureSyn => hPureSyn

def NormVal.pureOb : ∀ {ob : RawOb} {syn : RawMor}, NormVal ob syn → ob.isPure = true
  | .top, _, .top => rfl
  | .nat, _, .nat _ => rfl
  | .fib _ _ _ _ _, _, .fib _ _ hPX hPY hPS hPF hPG _ _ _ _ _ _ _ =>
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPX hPY) hPS) hPF) hPG
  | .exp _ _, _, .exp _ _ _ hPY hPX _ _ _ _ _ => bool_and_intro' hPY hPX
  | .omega, _, .omega _ _ _ => rfl

def castFibVal {A B S S' : RawOb} {f f' g g' syn : RawMor}
    (hS : S = S') (hf : f = f') (hg : g = g')
    (v : NormVal (.fib A B S' f' g') syn) : NormVal (.fib A B S f g) syn := by
  cases hS; cases hf; cases hg; exact v

def castChiWit {A A' B B' : RawOb} {g g' xSyn ySyn ySyn' : RawMor}
    (hA : A = A') (hB : B = B') (hG : g = g') (hY : ySyn = ySyn')
    (vx : NormVal A xSyn)
    (eqW : RawEq .top B (.comp .top A B g xSyn) ySyn)
    (planW : ObsEq B) :
    PProd (NormVal A' xSyn) (PProd (RawEq .top B' (.comp .top A' B' g' xSyn) ySyn') (ObsEq B')) := by
  cases hA; cases hB; cases hG; cases hY; exact ⟨vx, eqW, planW⟩

def tryCastChiWit (A₀ B₀ : RawOb) (g₀ y₀ : RawMor) (wit : OmegaWit) :
    Option (Σ' (xSyn : RawMor),
      PProd (NormVal A₀ xSyn) (PProd (RawEq .top B₀ (.comp .top A₀ B₀ g₀ xSyn) y₀) (ObsEq B₀))) :=
  match wit with
  | .chi A' B' g' _ ySynW xSyn vx eqW planW =>
    match eqOb? A' A₀, eqOb? B' B₀, eqMor? g' g₀, eqMor? ySynW y₀ with
    | some ⟨hA⟩, some ⟨hB⟩, some ⟨hG⟩, some ⟨hY⟩ =>
      let ⟨vx', eqW', planW'⟩ := castChiWit hA hB hG hY vx eqW planW
      some ⟨xSyn, ⟨vx', eqW', planW'⟩⟩
    | _, _, _, _ => none
  | _ => none

/-- Well-formed annotation-skipping variant of `tryCastChiWit` (`[]`). -/
def tryCastChiWitWf {A₀ B₀ : RawOb} {g₀ y₀ : RawMor}
    (hg₀ : WfMor g₀ A₀ B₀) (hy₀ : WfMor y₀ .top B₀) (wit : OmegaWit) :
    Option (Σ' (xSyn : RawMor),
      PProd (NormVal A₀ xSyn) (PProd (RawEq .top B₀ (.comp .top A₀ B₀ g₀ xSyn) y₀) (ObsEq B₀))) :=
  match wit with
  | .true => none
  | .chi A' B' g' _ _ xSyn vx eqW planW =>
    let hg' : WfMor g' A' B' := (wfMor_comp_inv eqW.hLhsWf).2.2.1
    match wfEqMorFull? hg' hg₀ with
    | none => none
    | some ⟨⟨hG, hA, hB⟩⟩ =>
      match wfEqMorFull? eqW.hRhsWf hy₀ with
      | none => none
      | some ⟨⟨hY, _, _⟩⟩ =>
        let ⟨vx', eqW', planW'⟩ := castChiWit hA hB hG hY vx eqW planW
        some ⟨xSyn, ⟨vx', eqW', planW'⟩⟩
  | .im .. => none

theorem tryCastChiWitWf_eq {A₀ B₀ : RawOb} {g₀ y₀ : RawMor}
    (hg₀ : WfMor g₀ A₀ B₀) (hy₀ : WfMor y₀ .top B₀) (wit : OmegaWit) :
    tryCastChiWitWf hg₀ hy₀ wit = tryCastChiWit A₀ B₀ g₀ y₀ wit := by
  cases wit with
  | «true» => rfl
  | im => rfl
  | chi A' B' g' m' ySynW xSyn vx eqW planW =>
    unfold tryCastChiWitWf tryCastChiWit
    dsimp only
    let hg' : WfMor g' A' B' := (wfMor_comp_inv eqW.hLhsWf).2.2.1
    cases h1 : wfEqMorFull? hg' hg₀ with
    | some p =>
      rcases p with ⟨hG, hA, hB⟩
      cases h2 : wfEqMorFull? eqW.hRhsWf hy₀ with
      | some q =>
        rcases q with ⟨hY, _, _⟩
        cases hA; cases hB; cases hG; cases hY
        rw [eqOb?_self, eqOb?_self, eqMor?_self, eqMor?_self]
      | none =>
        cases hY : eqMor? ySynW y₀ with
        | none =>
          cases eqOb? A' A₀ <;> cases eqOb? B' B₀ <;> cases eqMor? g' g₀ <;> rfl
        | some q =>
          rcases q with ⟨hYe⟩
          subst hYe
          cases hB
          change wfEqMorFull? eqW.hRhsWf hy₀ = none at h2
          rw [wfEqMorFull?_self] at h2
          cases h2
    | none =>
      cases hG : eqMor? g' g₀ with
      | none =>
        cases eqOb? A' A₀ <;> cases eqOb? B' B₀ <;> rfl
      | some p =>
        rcases p with ⟨hGe⟩
        subst hGe
        have ⟨_, hA, hB⟩ := skelMorEq_sound hg' hg₀ (skelMorEq_refl g')
        subst hA; subst hB
        change wfEqMorFull? hg' hg₀ = none at h1
        rw [wfEqMorFull?_self] at h1
        cases h1

def castImWit {E E' B B' : RawOb} {pr pr' eSyn bSyn bSyn' : RawMor}
    (hE : E = E') (hB : B = B') (hPr : pr = pr') (hBSyn : bSyn = bSyn')
    (ve : NormVal E eSyn)
    (eqW : RawEq .top B (.comp .top E B pr eSyn) bSyn)
    (planW : ObsEq B) :
    PProd (NormVal E' eSyn) (PProd (RawEq .top B' (.comp .top E' B' pr' eSyn) bSyn') (ObsEq B')) := by
  cases hE; cases hB; cases hPr; cases hBSyn; exact ⟨ve, eqW, planW⟩

def tryCastImWit (E₀ B₀ : RawOb) (pr₀ b₀ : RawMor) (wit : OmegaWit) :
    Option (Σ' (eSyn : RawMor),
      PProd (NormVal E₀ eSyn) (PProd (RawEq .top B₀ (.comp .top E₀ B₀ pr₀ eSyn) b₀) (ObsEq B₀))) :=
  match wit with
  | .im E' B' pr' bSynW eSyn ve eqW planW =>
    match eqOb? E' E₀, eqOb? B' B₀, eqMor? pr' pr₀, eqMor? bSynW b₀ with
    | some ⟨hE⟩, some ⟨hB⟩, some ⟨hPr⟩, some ⟨hBSyn⟩ =>
      let ⟨ve', eqW', planW'⟩ := castImWit hE hB hPr hBSyn ve eqW planW
      some ⟨eSyn, ⟨ve', eqW', planW'⟩⟩
    | _, _, _, _ => none
  | _ => none

/-- Well-formed annotation-skipping variant of `tryCastImWit` (`[]`). -/
def tryCastImWitWf {E₀ B₀ : RawOb} {pr₀ b₀ : RawMor}
    (hpr₀ : WfMor pr₀ E₀ B₀) (hb₀ : WfMor b₀ .top B₀) (wit : OmegaWit) :
    Option (Σ' (eSyn : RawMor),
      PProd (NormVal E₀ eSyn) (PProd (RawEq .top B₀ (.comp .top E₀ B₀ pr₀ eSyn) b₀) (ObsEq B₀))) :=
  match wit with
  | .true => none
  | .chi .. => none
  | .im E' B' pr' _ eSyn ve eqW planW =>
    let hpr' : WfMor pr' E' B' := (wfMor_comp_inv eqW.hLhsWf).2.2.1
    match wfEqMorFull? hpr' hpr₀ with
    | none => none
    | some ⟨⟨hPr, hE, hB⟩⟩ =>
      match wfEqMorFull? eqW.hRhsWf hb₀ with
      | none => none
      | some ⟨⟨hBSyn, _, _⟩⟩ =>
        let ⟨ve', eqW', planW'⟩ := castImWit hE hB hPr hBSyn ve eqW planW
        some ⟨eSyn, ⟨ve', eqW', planW'⟩⟩

theorem tryCastImWitWf_eq {E₀ B₀ : RawOb} {pr₀ b₀ : RawMor}
    (hpr₀ : WfMor pr₀ E₀ B₀) (hb₀ : WfMor b₀ .top B₀) (wit : OmegaWit) :
    tryCastImWitWf hpr₀ hb₀ wit = tryCastImWit E₀ B₀ pr₀ b₀ wit := by
  cases wit with
  | «true» => rfl
  | chi => rfl
  | im E' B' pr' bSynW eSyn ve eqW planW =>
    unfold tryCastImWitWf tryCastImWit
    dsimp only
    let hpr' : WfMor pr' E' B' := (wfMor_comp_inv eqW.hLhsWf).2.2.1
    cases h1 : wfEqMorFull? hpr' hpr₀ with
    | some p =>
      rcases p with ⟨hPr, hE, hB⟩
      cases h2 : wfEqMorFull? eqW.hRhsWf hb₀ with
      | some q =>
        rcases q with ⟨hBSyn, _, _⟩
        cases hE; cases hB; cases hPr; cases hBSyn
        rw [eqOb?_self, eqOb?_self, eqMor?_self, eqMor?_self]
      | none =>
        cases hY : eqMor? bSynW b₀ with
        | none =>
          cases eqOb? E' E₀ <;> cases eqOb? B' B₀ <;> cases eqMor? pr' pr₀ <;> rfl
        | some q =>
          rcases q with ⟨hYe⟩
          subst hYe
          cases hB
          change wfEqMorFull? eqW.hRhsWf hb₀ = none at h2
          rw [wfEqMorFull?_self] at h2
          cases h2
    | none =>
      cases hP : eqMor? pr' pr₀ with
      | none =>
        cases eqOb? E' E₀ <;> cases eqOb? B' B₀ <;> rfl
      | some p =>
        rcases p with ⟨hPe⟩
        subst hPe
        have ⟨_, hE, hB⟩ := skelMorEq_sound hpr' hpr₀ (skelMorEq_refl pr')
        subst hE; subst hB
        change wfEqMorFull? hpr' hpr₀ = none at h1
        rw [wfEqMorFull?_self] at h1
        cases h1

def isCanonicalPair? (A B : RawOb) (vSyn : RawMor) {s₁ s₂ : RawMor}
    (_ : NormVal A s₁) (_ : NormVal B s₂) :
    Option (PLift (vSyn = rawPair .top A B s₁ s₂)) :=
  eqMor? vSyn (rawPair .top A B s₁ s₂)

private def normValEqProof : ∀ {ob : RawOb} {s₁ s₂ : RawMor},
    NormVal ob s₁ → NormVal ob s₂ → Option (RawEq .top ob s₁ s₂)
  | .top, _, _, .top, .top =>
    some (reRefl (.id .top) rfl rfl rfl)
  | .nat, _, _, .nat m, .nat n =>
    match Nat.decEq m n with
    | isTrue hEq =>
      let r : RawEq .top .nat (rawNumeral m) (rawNumeral m) :=
        reRefl (rawNumeral_wf m) rfl rfl (rawNumeral_isPure m)
      some (castRawEq rfl (congrArg rawNumeral hEq) r)
    | isFalse _ => none
  | .fib _ _ _ _ _, _, _,
    .fib hf₁ hg₁ hPX hPY hPS hPF hPG haWf haP v₁₁ v₁₂ p₁₁ p₁₂ _,
    .fib _ _ _ _ _ _ _ hbWf hbP v₂₁ v₂₂ p₂₁ p₂₂ _ =>
    match normValEqProof v₁₁ v₂₁ with
    | none => none
    | some eq₁ =>
      match normValEqProof v₁₂ v₂₂ with
      | none => none
      | some eq₂ =>
        let lhs1 := reTrans p₁₁ (reTrans eq₁ (reSym p₂₁))
        let lhs2 := reTrans p₁₂ (reTrans eq₂ (reSym p₂₂))
        some (reFibUnique hf₁ hg₁ haWf hbWf hPX hPY hPS rfl hPF hPG haP hbP lhs1 lhs2)
  | .exp _ _, _, _, .exp .., .exp .. => none
  | .omega, _, _, .omega _ _ _, .omega _ _ _ => none

/-- O(1) recognizer checking whether a raw object is `.top`. -/
def asTopOb? : (S : RawOb) → Option (PLift (S = .top))
  | .top => some ⟨rfl⟩
  | .fib _ _ _ _ _ => none
  | .exp _ _ => none
  | .nat => none
  | .omega => none

/-- O(1) recognizer checking whether a raw object is `.nat`. -/
def asNatOb? : (S : RawOb) → Option (PLift (S = .nat))
  | .top => none
  | .fib _ _ _ _ _ => none
  | .exp _ _ => none
  | .nat => some ⟨rfl⟩
  | .omega => none

/-- O(1) recognizer extracting `A` when a raw morphism is `.bang A`. -/
def asBangMor? : (f : RawMor) → Option (Σ A : RawOb, PLift (f = .bang A))
  | .id _ => none
  | .comp _ _ _ _ _ => none
  | .bang A => some ⟨A, ⟨rfl⟩⟩
  | .pi1 _ _ _ _ _ => none
  | .pi2 _ _ _ _ _ => none
  | .fib _ _ _ _ _ _ _ _ _ => none
  | .eval _ _ => none
  | .curry _ _ _ _ => none
  | .zero => none
  | .suc => none
  | .natRec _ _ _ => none
  | .true => none
  | .chi _ _ _ _ => none
  | .omega _ _ _ _ => none
  | .im _ _ _ => none
  | .imDescParam _ _ _ _ _ _ _ => none

/-- O(1) recognizer checking whether well-formed pullback legs `f₀ : X ⟶ S` and `g₀ : Y ⟶ S`
    form a binary product (`S = .top`, `f₀ = .bang X`, `g₀ = .bang Y`), avoiding `rawObEq`. -/
def matchProdFibLegs? {X Y S : RawOb} {f₀ g₀ : RawMor}
    (hf₀ : WfMor f₀ X S) (hg₀ : WfMor g₀ Y S) :
    Option (PLift (S = .top ∧ f₀ = .bang X ∧ g₀ = .bang Y)) :=
  match asTopOb? S with
  | none => none
  | some ⟨hSTop⟩ =>
    match asBangMor? f₀ with
    | none => none
    | some ⟨A, ⟨hfBang⟩⟩ =>
      match asBangMor? g₀ with
      | none => none
      | some ⟨B, ⟨hgBang⟩⟩ =>
        let hAX : X = A := (wfMor_bang_inv (hfBang ▸ hf₀)).1
        let hBY : Y = B := (wfMor_bang_inv (hgBang ▸ hg₀)).1
        some ⟨⟨hSTop, hAX ▸ hfBang, hBY ▸ hgBang⟩⟩

theorem matchProdFibLegs?_prod {X Y : RawOb}
    (hf : WfMor (.bang X) X .top) (hg : WfMor (.bang Y) Y .top) :
    matchProdFibLegs? hf hg = some ⟨⟨rfl, rfl, rfl⟩⟩ :=
  rfl

/-- O(1) recognizer checking whether a raw object is `rawProd .nat .nat`. -/
def asNatProdOb? : (ob : RawOb) → Option (PLift (ob = rawProd .nat .nat))
  | .top => none
  | .fib A B S f g =>
    match asNatOb? A with
    | none => none
    | some ⟨hA⟩ =>
      match asNatOb? B with
      | none => none
      | some ⟨hB⟩ =>
        match asTopOb? S with
        | none => none
        | some ⟨hS⟩ =>
          match asBangMor? f with
          | none => none
          | some ⟨Af, ⟨hf⟩⟩ =>
            match asNatOb? Af with
            | none => none
            | some ⟨hAf⟩ =>
              match asBangMor? g with
              | none => none
              | some ⟨Bg, ⟨hg⟩⟩ =>
                match asNatOb? Bg with
                | none => none
                | some ⟨hBg⟩ =>
                  some ⟨by
                    subst hA; subst hB; subst hS; subst hAf; subst hBg; subst hf; subst hg
                    rfl⟩
  | .exp _ _ => none
  | .nat => none
  | .omega => none

theorem asNatProdOb?_self : asNatProdOb? (rawProd .nat .nat) = some ⟨rfl⟩ := rfl

private def extractNormValFromVM (vmFuel : Nat) :
    (ob : RawOb) → WfOb ob → ob.isPure = true → RawMor →
    Except ReadbackError (Σ syn : RawMor, NormVal ob syn)
  | .top, _, _, _ => .ok ⟨.id .top, .top⟩
  | .nat, _, _, m =>
    match Protop.VM.runFuel vmFuel (.app (Protop.VM.compileRawMor false m) .unit) with
    | .ok (v, _) =>
      match v with
      | .nat n => .ok ⟨rawNumeral n, .nat n⟩
      | .unit => .error (.vmError "expected nat, got unit")
      | .pair _ _ => .error (.vmError "expected nat, got pair")
      | .clos _ _ => .error (.vmError "expected nat, got closure")
    | .error .outOfFuel => .error (.vmError "out of fuel")
    | .error (.unboundVar _) => .error (.vmError "unbound variable")
    | .error (.typeError msg) => .error (.vmError msg)
  | .fib A B _ _ _, hOb, hPureOb, m =>
    let hObs := wfOb_fib_inv hOb
    match matchProdFibLegs? hObs.2.2.2.1 hObs.2.2.2.2 with
    | none => .error (.unsupportedMorph "omega: non-product pullback domain")
    | some ⟨⟨hSTop, hFBang, hGBang⟩⟩ =>
      let hA := hObs.1
      let hB := hObs.2.1
      let h1 := bool_and_left' hPureOb
      let h2 := bool_and_left' h1
      let h3 := bool_and_left' h2
      let hPA := bool_and_left' h3
      let hPB := bool_and_right' h3
      let m₁ := .comp .top (rawProd A B) A (.pi1 A B .top (.bang A) (.bang B)) m
      let m₂ := .comp .top (rawProd A B) B (.pi2 A B .top (.bang A) (.bang B)) m
      match extractNormValFromVM vmFuel A hA hPA m₁ with
      | .error e => .error e
      | .ok ⟨s₁, v₁⟩ =>
        match extractNormValFromVM vmFuel B hB hPB m₂ with
        | .error e => .error e
        | .ok ⟨s₂, v₂⟩ =>
          let hBA := WfMor.bang hA
          let hBB := WfMor.bang hB
          let wf₁ := v₁.wfSyn
          let wf₂ := v₂.wfSyn
          let p₁S := v₁.pureSyn
          let p₂S := v₂.pureSyn
          let syn := rawPair .top A B s₁ s₂
          let vProd : NormVal (rawProd A B) syn :=
            .fib hBA hBB hPA hPB rfl hPA hPB
              (rawPair_wf wf₁ wf₂) (rawPair_isPure .top A B s₁ s₂ rfl hPA hPB p₁S p₂S)
              v₁ v₂
              (rePair1 wf₁ wf₂ rfl hPA hPB p₁S p₂S)
              (rePair2 wf₁ wf₂ rfl hPA hPB p₁S p₂S)
              .none
          .ok ⟨syn, castFibVal hSTop hFBang hGBang vProd⟩
  | .exp _ _, _, _, _ => .error (.unsupportedMorph "omega: exponential domain")
  | .omega, _, _, _ => .error (.unsupportedMorph "omega: omega domain")

private def valToNormVal :
    (ob : RawOb) → WfOb ob → ob.isPure = true → Protop.VM.Val →
    Except ReadbackError (Σ syn : RawMor, NormVal ob syn)
  | .top, _, _, _ => .ok ⟨.id .top, .top⟩
  | .nat, _, _, .nat n => .ok ⟨rawNumeral n, .nat n⟩
  | .nat, _, _, .unit => .error (.vmError "imDescParam: expected nat witness, got unit")
  | .nat, _, _, .pair _ _ => .error (.vmError "imDescParam: expected nat witness, got pair")
  | .nat, _, _, .clos _ _ => .error (.vmError "imDescParam: expected nat witness, got closure")
  | .fib A B _ _ _, hOb, hPureOb, v =>
    let hObs := wfOb_fib_inv hOb
    match matchProdFibLegs? hObs.2.2.2.1 hObs.2.2.2.2 with
    | none => .error (.unsupportedMorph "imDescParam: non-product VM witness domain")
    | some ⟨⟨hSTop, hFBang, hGBang⟩⟩ =>
      match v with
      | .pair va rest =>
        match rest with
        | .pair vb _ =>
          let hA := hObs.1
          let hB := hObs.2.1
          let h1 := bool_and_left' hPureOb
          let h2 := bool_and_left' h1
          let h3 := bool_and_left' h2
          let hPA := bool_and_left' h3
          let hPB := bool_and_right' h3
          match valToNormVal A hA hPA va with
          | .error e => .error e
          | .ok ⟨s₁, v₁⟩ =>
            match valToNormVal B hB hPB vb with
            | .error e => .error e
            | .ok ⟨s₂, v₂⟩ =>
              let hBA := WfMor.bang hA
              let hBB := WfMor.bang hB
              let wf₁ := v₁.wfSyn
              let wf₂ := v₂.wfSyn
              let p₁S := v₁.pureSyn
              let p₂S := v₂.pureSyn
              let syn := rawPair .top A B s₁ s₂
              let vProd : NormVal (rawProd A B) syn :=
                .fib hBA hBB hPA hPB rfl hPA hPB
                  (rawPair_wf wf₁ wf₂) (rawPair_isPure .top A B s₁ s₂ rfl hPA hPB p₁S p₂S)
                  v₁ v₂
                  (rePair1 wf₁ wf₂ rfl hPA hPB p₁S p₂S)
                  (rePair2 wf₁ wf₂ rfl hPA hPB p₁S p₂S)
                  .none
              .ok ⟨syn, castFibVal hSTop hFBang hGBang vProd⟩
        | .unit => .error (.vmError "imDescParam: expected 4-tuple witness")
        | .nat _ => .error (.vmError "imDescParam: expected 4-tuple witness")
        | .clos _ _ => .error (.vmError "imDescParam: expected 4-tuple witness")
      | .unit => .error (.vmError "imDescParam: expected pair witness, got unit")
      | .nat _ => .error (.vmError "imDescParam: expected pair witness, got nat")
      | .clos _ _ => .error (.vmError "imDescParam: expected pair witness, got closure")
  | .exp _ _, _, _, _ => .error (.unsupportedMorph "imDescParam: non-first-order VM witness domain")
  | .omega, _, _, _ => .error (.unsupportedMorph "imDescParam: non-first-order VM witness domain")

structure NormRes (dom cod : RawOb) (f vSyn : RawMor) : Type where
  wSyn : RawMor
  val  : NormVal cod wSyn
  eq   : RawEq .top cod (.comp .top dom cod f vSyn) wSyn

def castNormRes {dom dom' cod cod' : RawOb} {f f' vSyn : RawMor}
    (hd : dom = dom') (hc : cod = cod') (hf : f = f')
    (r : NormRes dom' cod' f' vSyn) : NormRes dom cod f vSyn := by
  cases hd; cases hc; cases hf; exact r

def omegaIdFast {X' X Y : RawOb} {mono : RawProof}
    (hIdX : X = X') (hIdY : Y = X') (hObX' : WfOb X')
    (hm : WfProof mono (.fib X X Y (.id X') (.id X')) X
      (.pi1 X X Y (.id X') (.id X')) (.pi2 X X Y (.id X') (.id X')))
    (hX' : X'.isPure = true) (hmP : mono.isPure = true)
    {vSyn : RawMor} (vFib : NormVal (.fib Y .top .omega (.chi X Y (.id X') mono) .true) vSyn) :
    NormRes (.fib Y .top .omega (.chi X Y (.id X') mono) .true) X (.omega X Y (.id X') mono) vSyn := by
  cases hIdX
  cases hIdY
  exact
    match vFib with
    | .fib _ _ _ _ _ _ _ hSynWf hSynP vy _ p₁ _ _ =>
      let hIdWf : WfMor (.id X') X' X' := .id hObX'
      let hOmWf : WfMor (.omega X' X' (.id X') mono)
          (.fib X' .top .omega (.chi X' X' (.id X') mono) .true) X' := .omega hIdWf hm
      let hOmP := bool_and_intro' (bool_and_intro' (bool_and_intro' hX' hX') hX') hmP
      let cand := RawMor.comp .top (.fib X' .top .omega (.chi X' X' (.id X') mono) .true) X'
        (.omega X' X' (.id X') mono) vSyn
      let hCandWf : WfMor cand .top X' := .comp hOmWf hSynWf
      let hSrcP := vFib.pureOb
      let hCandP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hSrcP) hX') hOmP) hSynP
      let s₀ := reSym (reLeftId hCandWf rfl hX' hCandP)
      let s₁ := reSym (reAss hIdWf hOmWf hSynWf rfl hSrcP hX' hX' hX' hOmP hSynP)
      let s₂ := reCongL (reOmegaFactor hIdWf hm hX' hX' hX' hmP) hSynWf rfl hSrcP hSynP
      let eq := reTrans (reTrans (reTrans s₀ s₁) s₂) p₁
      ⟨_, vy, eq⟩

def omegaIdStep {X' dom cod : RawOb} (X Y : RawOb) (g : RawMor) (mono : RawProof)
    (hId : g = .id X') (hw : WfMor (.omega X Y g mono) dom cod) (hfPure : (RawMor.omega X Y g mono).isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) :
    NormRes dom cod (.omega X Y g mono) vSyn := by
  cases hId
  let inv := wfMor_omega_inv hw
  let h1 := bool_and_left' hfPure
  let hgP := bool_and_right' h1
  let hmP := bool_and_right' hfPure
  let vFib : NormVal (.fib Y .top .omega (.chi X Y (.id X') mono) .true) vSyn := inv.1 ▸ v
  let idInv := wfMor_id_inv inv.2.2.1
  exact castNormRes inv.1 inv.2.1 rfl
    (omegaIdFast idInv.1 idInv.2.1 idInv.2.2 inv.2.2.2 hgP hmP vFib)

def mkImParamEqVSyn {P E B : RawOb} {pr : RawMor}
    {vSyn vpSyn vimSyn veSyn : RawMor}
    (hP : WfOb P) (hE : WfOb E) (hPr : WfMor pr E B)
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    (hSynWf : WfMor vSyn .top (rawProd P (rawImComp E B pr))) (hSynP : vSyn.isPure = true)
    (vp : NormVal P vpSyn) (ve : NormVal E veSyn)
    (pFst : RawEq .top P (.comp .top (rawProd P (rawImComp E B pr)) P
      (.pi1 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) vpSyn)
    (pSnd : RawEq .top (rawImComp E B pr) (.comp .top (rawProd P (rawImComp E B pr)) (rawImComp E B pr)
      (.pi2 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) vimSyn)
    (eqIm : RawEq .top (rawImComp E B pr) vimSyn
      (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn)) :
    RawEq .top (rawProd P (rawImComp E B pr)) vSyn
      (.comp .top (rawProd P E) (rawProd P (rawImComp E B pr))
        (rawImParamMap P E B pr) (rawPair .top P E vpSyn veSyn)) :=
  let hI := rawImComp_wf hPr
  let hIP := rawImComp_isPure E B pr hEP hBP hPrP
  let hPIP := rawProd_isPure P (rawImComp E B pr) hPP hIP
  let hPEP := rawProd_isPure P E hPP hEP
  let hLiftWf := rawImLift_wf hPr
  let hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
  let hPmWf := rawImParamMap_wf hP hPr
  let hPmP := rawImParamMap_isPure P E B pr hPP hEP hBP hPrP
  let pe := rawProd P E
  let pi := rawProd P (rawImComp E B pr)
  let pairPE := rawPair .top P E vpSyn veSyn
  let hPairPEWf : WfMor pairPE .top pe := rawPair_wf vp.wfSyn ve.wfSyn
  let hPairPEP := rawPair_isPure .top P E vpSyn veSyn rfl hPP hEP vp.pureSyn ve.pureSyn
  let pi1PI : WfMor (.pi1 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) pi P :=
    .pi1 (.bang hP) (.bang hI)
  let pi2PI : WfMor (.pi2 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) pi (rawImComp E B pr) :=
    .pi2 (.bang hP) (.bang hI)
  let pi1PE : WfMor (.pi1 P E .top (.bang P) (.bang E)) pe P := .pi1 (.bang hP) (.bang hE)
  let pi2PE : WfMor (.pi2 P E .top (.bang P) (.bang E)) pe E := .pi2 (.bang hP) (.bang hE)
  let uPm : WfMor (.comp pe P P (.id P) (.pi1 P E .top (.bang P) (.bang E))) pe P :=
    .comp (.id hP) pi1PE
  let vPm : WfMor (.comp pe E (rawImComp E B pr) (rawImLift E B pr) (.pi2 P E .top (.bang P) (.bang E)))
      pe (rawImComp E B pr) :=
    .comp hLiftWf pi2PE
  let huPmP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPEP hPP) hPP) hPP) hPEP
  let hvPmP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPEP hEP) hIP) hLiftP) hPEP
  let qPm := reTerm (.comp (.bang hP) uPm) (.comp (.bang hI) vPm) hPEP
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPEP hPP) rfl) hPP) huPmP)
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPEP hIP) rfl) hIP) hvPmP)
  let fib1Pm := reFib1 (.bang hP) (.bang hI) uPm vPm hPP hIP rfl hPEP hPP hIP huPmP hvPmP qPm
  let fib2Pm := reFib2 (.bang hP) (.bang hI) uPm vPm hPP hIP rfl hPEP hPP hIP huPmP hvPmP qPm
  let rhsPi1a := reSym (reAss pi1PI hPmWf hPairPEWf rfl hPEP hPIP hPP hPIP hPmP hPairPEP)
  let rhsPi1b := reCongL fib1Pm hPairPEWf rfl hPEP hPairPEP
  let rhsPi1c := reCongL (reLeftId pi1PE hPEP hPP hPEP) hPairPEWf rfl hPEP hPairPEP
  let rhsPi1d := rePair1 vp.wfSyn ve.wfSyn rfl hPP hEP vp.pureSyn ve.pureSyn
  let q₁ := reTrans pFst (reSym (reTrans (reTrans (reTrans rhsPi1a rhsPi1b) rhsPi1c) rhsPi1d))
  let rhsPi2a := reSym (reAss pi2PI hPmWf hPairPEWf rfl hPEP hPIP hIP hPIP hPmP hPairPEP)
  let rhsPi2b := reCongL fib2Pm hPairPEWf rfl hPEP hPairPEP
  let rhsPi2c := reAss hLiftWf pi2PE hPairPEWf rfl hPEP hEP hIP hLiftP hPEP hPairPEP
  let rhsPi2d := reCongR hLiftWf hEP hIP hLiftP (rePair2 vp.wfSyn ve.wfSyn rfl hPP hEP vp.pureSyn ve.pureSyn)
  let q₂ := reTrans (reTrans pSnd eqIm)
    (reSym (reTrans (reTrans (reTrans rhsPi2a rhsPi2b) rhsPi2c) rhsPi2d))
  let pmPairWf : WfMor (.comp .top pe pi (rawImParamMap P E B pr) pairPE) .top pi :=
    .comp hPmWf hPairPEWf
  let pmPairP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hPEP) hPIP) hPmP) hPairPEP
  rePairUnique .top P (rawImComp E B pr) hPP hIP rfl hSynWf pmPairWf hSynP pmPairP q₁ q₂

def mkImDescParamRes {P E B Z : RawOb} {pr f : RawMor} {hResp : RawProof}
    {vSyn vpSyn vimSyn veSyn : RawMor}
    (hP : WfOb P) (hE : WfOb E) (hZ : WfOb Z)
    (hPr : WfMor pr E B) (hf : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hBP : B.isPure = true) (hZP : Z.isPure = true)
    (hPrP : pr.isPure = true) (hfP : f.isPure = true) (hRespP : hResp.isPure = true)
    (hSynWf : WfMor vSyn .top (rawProd P (rawImComp E B pr))) (hSynP : vSyn.isPure = true)
    (vp : NormVal P vpSyn) (ve : NormVal E veSyn)
    (pFst : RawEq .top P (.comp .top (rawProd P (rawImComp E B pr)) P
      (.pi1 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) vpSyn)
    (pSnd : RawEq .top (rawImComp E B pr) (.comp .top (rawProd P (rawImComp E B pr)) (rawImComp E B pr)
      (.pi2 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) vimSyn)
    (eqIm : RawEq .top (rawImComp E B pr) vimSyn
      (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn))
    (rF : NormRes (rawProd P E) Z f (rawPair .top P E vpSyn veSyn)) :
    NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn :=
  let hIP := rawImComp_isPure E B pr hEP hBP hPrP
  let hPIP := rawProd_isPure P (rawImComp E B pr) hPP hIP
  let hPEP := rawProd_isPure P E hPP hEP
  let hPmWf := rawImParamMap_wf hP hPr
  let hPmP := rawImParamMap_isPure P E B pr hPP hEP hBP hPrP
  let hDescWf : WfMor (.imDescParam P E B Z pr f hResp) (rawProd P (rawImComp E B pr)) Z :=
    .imDescParam hP hZ hPr hf hRespWf
  let hDescP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' hPP hEP) hBP) hZP) hPrP) hfP) hRespP
  let pairPE := rawPair .top P E vpSyn veSyn
  let hPairPEWf : WfMor pairPE .top (rawProd P E) := rawPair_wf vp.wfSyn ve.wfSyn
  let hPairPEP := rawPair_isPure .top P E vpSyn veSyn rfl hPP hEP vp.pureSyn ve.pureSyn
  let eqVSyn := mkImParamEqVSyn hP hE hPr hPP hEP hBP hPrP hSynWf hSynP vp ve pFst pSnd eqIm
  let step1 := reCongR hDescWf hPIP hZP hDescP eqVSyn
  let step2 := reSym (reAss hDescWf hPmWf hPairPEWf rfl hPEP hPIP hZP hDescP hPmP hPairPEP)
  let step3 := reCongL (reImDescParamBeta hP hZ hPr hf hRespWf hPP hEP hBP hZP hPrP hfP hRespP)
    hPairPEWf rfl hPEP hPairPEP
  let finalEq := reTrans (reTrans (reTrans step1 step2) step3) rF.eq
  ⟨rF.wSyn, rF.val, finalEq⟩

private def asCompMor? (m : RawMor) :
    Option (Σ' (D M C : RawOb) (f g : RawMor), PLift (m = .comp D M C f g)) :=
  match m with
  | .id _ => none
  | .comp D M C f g => some ⟨D, M, C, f, g, ⟨rfl⟩⟩
  | .bang _ => none
  | .pi1 _ _ _ _ _ => none
  | .pi2 _ _ _ _ _ => none
  | .fib _ _ _ _ _ _ _ _ _ => none
  | .eval _ _ => none
  | .curry _ _ _ _ => none
  | .zero => none
  | .suc => none
  | .natRec _ _ _ => none
  | .true => none
  | .chi _ _ _ _ => none
  | .omega _ _ _ _ => none
  | .im _ _ _ => none
  | .imDescParam _ _ _ _ _ _ _ => none

private def asChiMor? (m : RawMor) :
    Option (Σ' (X Y : RawOb) (g : RawMor) (mono : RawProof), PLift (m = .chi X Y g mono)) :=
  match m with
  | .id _ => none
  | .comp _ _ _ _ _ => none
  | .bang _ => none
  | .pi1 _ _ _ _ _ => none
  | .pi2 _ _ _ _ _ => none
  | .fib _ _ _ _ _ _ _ _ _ => none
  | .eval _ _ => none
  | .curry _ _ _ _ => none
  | .zero => none
  | .suc => none
  | .natRec _ _ _ => none
  | .true => none
  | .chi X Y g mono => some ⟨X, Y, g, mono, ⟨rfl⟩⟩
  | .omega _ _ _ _ => none
  | .im _ _ _ => none
  | .imDescParam _ _ _ _ _ _ _ => none

private def asImMor? (m : RawMor) :
    Option (Σ' (E B : RawOb) (p : RawMor), PLift (m = .im E B p)) :=
  match m with
  | .id _ => none
  | .comp _ _ _ _ _ => none
  | .bang _ => none
  | .pi1 _ _ _ _ _ => none
  | .pi2 _ _ _ _ _ => none
  | .fib _ _ _ _ _ _ _ _ _ => none
  | .eval _ _ => none
  | .curry _ _ _ _ => none
  | .zero => none
  | .suc => none
  | .natRec _ _ _ => none
  | .true => none
  | .chi _ _ _ _ => none
  | .omega _ _ _ _ => none
  | .im E B p => some ⟨E, B, p, ⟨rfl⟩⟩
  | .imDescParam _ _ _ _ _ _ _ => none

def omegaWitToTrueEq {wSyn mSyn : RawMor}
    (eqF : RawEq .top .omega mSyn wSyn) (wit : OmegaWit) :
    Option (RawEq .top .omega mSyn (.comp .top .top .omega .true (.id .top))) :=
  match wit with
  | .true =>
    match eqMor? wSyn .true with
    | some ⟨hTrue⟩ =>
      some (reTrans eqF (castRawEq hTrue.symm rfl (reSym (reRightId .true rfl rfl rfl))))
    | none =>
      match eqMor? wSyn (.comp .top .top .omega .true (.id .top)) with
      | some ⟨hTrueId⟩ => some (castRawEq rfl hTrueId eqF)
      | none => none
  | .chi X₀ B₀ g₀ _ ySynW xSyn vx eqW _ =>
    match asCompMor? wSyn with
    | none => none
    | some ⟨D₁, M₁, C₁, f₁, y₁, ⟨hwComp⟩⟩ =>
      match asChiMor? f₁ with
      | none => none
      | some ⟨X₁, B₁, g₁, mono₁, ⟨hfChi⟩⟩ =>
        let hWSyn : wSyn = .comp D₁ M₁ C₁ (.chi X₁ B₁ g₁ mono₁) y₁ :=
          hwComp.trans (congrArg (fun fn => RawMor.comp D₁ M₁ C₁ fn y₁) hfChi)
        let hCompWf : WfMor (.comp D₁ M₁ C₁ (.chi X₁ B₁ g₁ mono₁) y₁) .top .omega :=
          hWSyn ▸ eqF.hRhsWf
        let compInv := wfMor_comp_inv hCompWf
        let chiInv := wfMor_chi_inv compInv.2.2.1
        let hg₀ : WfMor g₀ X₀ B₀ := (wfMor_comp_inv eqW.hLhsWf).2.2.1
        match wfEqMorFull? chiInv.2.2.1 hg₀ with
        | none => none
        | some ⟨⟨hG, hX, hB⟩⟩ =>
          match wfEqMorFull? compInv.2.2.2 eqW.hRhsWf with
          | none => none
          | some ⟨⟨hY, _, _⟩⟩ =>
            let hWSyn' : wSyn = .comp .top B₀ .omega (.chi X₀ B₀ g₀ mono₁) ySynW := by
              have h1 := compInv.1
              have h2 := compInv.2.1
              have h3 := chiInv.1
              cases h1; cases h2; cases h3; cases hG; cases hX; cases hB; cases hY
              exact hWSyn
            let hCompWf' : WfMor (.comp .top B₀ .omega (.chi X₀ B₀ g₀ mono₁) ySynW) .top .omega :=
              hWSyn' ▸ eqF.hRhsWf
            let compInv' := wfMor_comp_inv hCompWf'
            let chiInv' := wfMor_chi_inv compInv'.2.2.1
            let hCompP : (RawMor.comp .top B₀ .omega (.chi X₀ B₀ g₀ mono₁) ySynW).isPure = true :=
              hWSyn' ▸ eqF.hRhsP
            let h1 := bool_and_left' hCompP
            let h2 := bool_and_left' h1
            let h3 := bool_and_left' h2
            let hB₀P := bool_and_right' h3
            let hChi₀P := bool_and_right' h1
            let hX₀P := bool_and_left' (bool_and_left' (bool_and_left' hChi₀P))
            let hg₀P := bool_and_right' (bool_and_left' hChi₀P)
            let hm₀P := bool_and_right' hChi₀P
            let step1 := castRawEq rfl hWSyn' eqF
            let step2 := reCongR compInv'.2.2.1 hB₀P rfl hChi₀P (reSym eqW)
            let step3 := reSym (reAss compInv'.2.2.1 chiInv'.2.2.1 vx.wfSyn rfl hX₀P hB₀P rfl hChi₀P hg₀P vx.pureSyn)
            let step4 := reCongL (reChiComm chiInv'.2.2.1 chiInv'.2.2.2 hX₀P hB₀P hg₀P hm₀P) vx.wfSyn rfl hX₀P vx.pureSyn
            let step5 := reAss .true (.bang (wfMor_obs chiInv'.2.2.1).1) vx.wfSyn rfl hX₀P rfl rfl rfl hX₀P vx.pureSyn
            let hBangWf : WfMor (.comp .top X₀ .top (.bang X₀) xSyn) .top .top :=
              .comp (.bang (wfMor_obs chiInv'.2.2.1).1) vx.wfSyn
            let hBangP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hX₀P) rfl) hX₀P) vx.pureSyn
            let step6 := reCongR .true rfl rfl rfl (reTerm hBangWf (.id .top) rfl hBangP rfl)
            some (reTrans step1 (reTrans step2 (reTrans step3 (reTrans step4 (reTrans step5 step6)))))
  | .im E₀ B₀ pr₀ bSynW eSyn ve eqW _ =>
    match asCompMor? wSyn with
    | none => none
    | some ⟨D₁, M₁, C₁, f₁, b₁, ⟨hwComp⟩⟩ =>
      match asImMor? f₁ with
      | none => none
      | some ⟨E₁, B₁, pr₁, ⟨hfIm⟩⟩ =>
        let hWSyn : wSyn = .comp D₁ M₁ C₁ (.im E₁ B₁ pr₁) b₁ :=
          hwComp.trans (congrArg (fun fn => RawMor.comp D₁ M₁ C₁ fn b₁) hfIm)
        let hCompWf : WfMor (.comp D₁ M₁ C₁ (.im E₁ B₁ pr₁) b₁) .top .omega :=
          hWSyn ▸ eqF.hRhsWf
        let compInv := wfMor_comp_inv hCompWf
        let imInv := wfMor_im_inv compInv.2.2.1
        let hpr₀ : WfMor pr₀ E₀ B₀ := (wfMor_comp_inv eqW.hLhsWf).2.2.1
        match wfEqMorFull? imInv.2.2 hpr₀ with
        | none => none
        | some ⟨⟨hPr, hE, hB⟩⟩ =>
          match wfEqMorFull? compInv.2.2.2 eqW.hRhsWf with
          | none => none
          | some ⟨⟨hBSyn, _, _⟩⟩ =>
            let hWSyn' : wSyn = .comp .top B₀ .omega (.im E₀ B₀ pr₀) bSynW := by
              have h1 := compInv.1
              have h2 := compInv.2.1
              have h3 := imInv.1
              cases h1; cases h2; cases h3; cases hPr; cases hE; cases hB; cases hBSyn
              exact hWSyn
            let hCompWf' : WfMor (.comp .top B₀ .omega (.im E₀ B₀ pr₀) bSynW) .top .omega :=
              hWSyn' ▸ eqF.hRhsWf
            let compInv' := wfMor_comp_inv hCompWf'
            let imInv' := wfMor_im_inv compInv'.2.2.1
            let hCompP : (RawMor.comp .top B₀ .omega (.im E₀ B₀ pr₀) bSynW).isPure = true :=
              hWSyn' ▸ eqF.hRhsP
            let h1 := bool_and_left' hCompP
            let h2 := bool_and_left' h1
            let h3 := bool_and_left' h2
            let hB₀P := bool_and_right' h3
            let hIm₀P := bool_and_right' h1
            let hE₀P := bool_and_left' (bool_and_left' hIm₀P)
            let hPr₀P := bool_and_right' hIm₀P
            let step1 := castRawEq rfl hWSyn' eqF
            let step2 := reCongR compInv'.2.2.1 hB₀P rfl hIm₀P (reSym eqW)
            let step3 := reSym (reAss compInv'.2.2.1 imInv'.2.2 ve.wfSyn rfl hE₀P hB₀P rfl hIm₀P hPr₀P ve.pureSyn)
            let step4 := reCongL (reImIntro imInv'.2.2 hE₀P hB₀P hPr₀P) ve.wfSyn rfl hE₀P ve.pureSyn
            let step5 := reAss .true (.bang (wfMor_obs imInv'.2.2).1) ve.wfSyn rfl hE₀P rfl rfl rfl hE₀P ve.pureSyn
            let hBangWf : WfMor (.comp .top E₀ .top (.bang E₀) eSyn) .top .top :=
              .comp (.bang (wfMor_obs imInv'.2.2).1) ve.wfSyn
            let hBangP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hE₀P) rfl) hE₀P) ve.pureSyn
            let step6 := reCongR .true rfl rfl rfl (reTerm hBangWf (.id .top) rfl hBangP rfl)
            some (reTrans step1 (reTrans step2 (reTrans step3 (reTrans step4 (reTrans step5 step6)))))

theorem omegaWitToTrueEq_chi_self {X₀ B₀ : RawOb} {g₀ : RawMor} {mono₀ mono₁ : RawProof}
    {ySynW mSyn xSyn : RawMor}
    (eqF : RawEq .top .omega mSyn (.comp .top B₀ .omega (.chi X₀ B₀ g₀ mono₁) ySynW))
    (vx : NormVal X₀ xSyn)
    (eqW : RawEq .top B₀ (.comp .top X₀ B₀ g₀ xSyn) ySynW)
    (planW : ObsEq B₀) :
    ∃ qTrue, omegaWitToTrueEq eqF (.chi X₀ B₀ g₀ mono₀ ySynW xSyn vx eqW planW) = some qTrue := by
  unfold omegaWitToTrueEq
  dsimp only [asCompMor?, asChiMor?]
  rw [wfEqMorFull?_self]
  dsimp only
  rw [wfEqMorFull?_self]
  exact ⟨_, rfl⟩

theorem omegaWitToTrueEq_im_self {E₀ B₀ : RawOb} {pr₀ bSynW mSyn eSyn : RawMor}
    (eqF : RawEq .top .omega mSyn (.comp .top B₀ .omega (.im E₀ B₀ pr₀) bSynW))
    (ve : NormVal E₀ eSyn)
    (eqW : RawEq .top B₀ (.comp .top E₀ B₀ pr₀ eSyn) bSynW)
    (planW : ObsEq B₀) :
    ∃ qTrue, omegaWitToTrueEq eqF (.im E₀ B₀ pr₀ bSynW eSyn ve eqW planW) = some qTrue := by
  unfold omegaWitToTrueEq
  dsimp only [asCompMor?, asImMor?]
  rw [wfEqMorFull?_self]
  dsimp only
  rw [wfEqMorFull?_self]
  exact ⟨_, rfl⟩

def mkImDescParamTier2Eq {E B : RawOb} {pr vimSyn veSyn vbSyn : RawMor}
    (hE : WfOb E) (hPr : WfMor pr E B)
    (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    (hVimWf : WfMor vimSyn .top (rawImComp E B pr)) (hVimP : vimSyn.isPure = true)
    (ve : NormVal E veSyn)
    (qB : RawEq .top B (.comp .top (rawImComp E B pr) B (.pi1 B .top .omega (.im E B pr) .true) vimSyn) vbSyn)
    (eqPr : RawEq .top B (.comp .top E B pr veSyn) vbSyn) :
    RawEq .top (rawImComp E B pr) vimSyn (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn) :=
  let hImWf : WfMor (.im E B pr) B .omega := .im hPr
  let hImP := bool_and_intro' (bool_and_intro' hEP hBP) hPrP
  let hIP := rawImComp_isPure E B pr hEP hBP hPrP
  let hLiftWf := rawImLift_wf hPr
  let hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
  let imIntroEq : RawEq E .omega (.comp E B .omega (.im E B pr) pr) (.comp E .top .omega .true (.bang E)) :=
    { raw    := .imIntro E B pr
      hWf    := .imIntro hPr
      hPure  := hImP
      hDomP  := hEP
      hCodP  := rfl
      hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hBP) rfl) hImP) hPrP
      hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP rfl) rfl) rfl) hEP
      hLhsWf := .comp hImWf hPr
      hRhsWf := .comp .true (.bang hE) }
  let fib1Lift := reFib1 hImWf .true hPr (.bang hE) hBP rfl rfl hEP hImP rfl hPrP hEP imIntroEq
  let hPi1Im : WfMor (.pi1 B .top .omega (.im E B pr) .true) (rawImComp E B pr) B :=
    .pi1 hImWf .true
  let hPi2Im : WfMor (.pi2 B .top .omega (.im E B pr) .true) (rawImComp E B pr) .top :=
    .pi2 hImWf .true
  let hLiftVeWf : WfMor (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn) .top (rawImComp E B pr) :=
    .comp hLiftWf ve.wfSyn
  let hLiftVeP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hEP) hIP) hLiftP) ve.pureSyn
  let rhsA := reSym (reAss hPi1Im hLiftWf ve.wfSyn rfl hEP hIP hBP hIP hLiftP ve.pureSyn)
  let rhsB := reCongL fib1Lift ve.wfSyn rfl hEP ve.pureSyn
  let leg1 := reTrans qB (reSym (reTrans (reTrans rhsA rhsB) eqPr))
  let leg2 := reTerm (.comp hPi2Im hVimWf) (.comp hPi2Im hLiftVeWf) rfl
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hIP) rfl) hIP) hVimP)
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hIP) rfl) hIP) hLiftVeP)
  reFibUnique hImWf .true hVimWf hLiftVeWf hBP rfl rfl rfl hImP rfl hVimP hLiftVeP leg1 leg2

def mkProdFibRes
    {Z X Y S : RawOb} {f₀ g₀ u w vSyn s₁ s₂ : RawMor} {q : RawProof}
    (hS : S = .top) (hfEq : f₀ = .bang X) (hgEq : g₀ = .bang Y)
    (hf₀ : WfMor f₀ X S) (hg₀ : WfMor g₀ Y S)
    (hu : WfMor u Z X) (hwM : WfMor w Z Y)
    (hq : WfProof q Z S (.comp Z X S f₀ u) (.comp Z Y S g₀ w))
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (hfP : f₀.isPure = true) (hgP : g₀.isPure = true)
    (huP : u.isPure = true) (hwP : w.isPure = true) (hqP : q.isPure = true)
    (hvWf : WfMor vSyn .top Z) (hvP : vSyn.isPure = true)
    (v₁ : NormVal X s₁) (v₂ : NormVal Y s₂)
    (p₁Raw : RawEq .top X (.comp .top (.fib X Y S f₀ g₀) X (.pi1 X Y S f₀ g₀) (.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn)) s₁)
    (p₂Raw : RawEq .top Y (.comp .top (.fib X Y S f₀ g₀) Y (.pi2 X Y S f₀ g₀) (.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn)) s₂) :
    NormRes Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn := by
  cases hS; cases hfEq; cases hgEq
  exact
    let F := rawProd X Y
    let fibMor := RawMor.fib X Y .top Z (.bang X) (.bang Y) u w q
    let hFibMor : WfMor fibMor Z F := .fib hf₀ hg₀ hu hwM hq
    let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
      (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) rfl) hZ) hfP) hgP) huP) hwP) hqP
    let lhs := RawMor.comp .top Z F fibMor vSyn
    let hLhs : WfMor lhs .top F := .comp hFibMor hvWf
    let hFP := rawProd_isPure X Y hX hY
    let hLhsP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hZ) hFP) hFibMorP) hvP
    let wf₁ := v₁.wfSyn
    let wf₂ := v₂.wfSyn
    let p₁S := v₁.pureSyn
    let p₂S := v₂.pureSyn
    let pairSyn := rawPair .top X Y s₁ s₂
    let hPairSyn : WfMor pairSyn .top F := rawPair_wf wf₁ wf₂
    let hPairSynP := rawPair_isPure .top X Y s₁ s₂ rfl hX hY p₁S p₂S
    let p₁Pair := rePair1 wf₁ wf₂ rfl hX hY p₁S p₂S
    let p₂Pair := rePair2 wf₁ wf₂ rfl hX hY p₁S p₂S
    let q₁ := reTrans p₁Raw (reSym p₁Pair)
    let q₂ := reTrans p₂Raw (reSym p₂Pair)
    let eqPair := rePairUnique .top X Y hX hY rfl hLhs hPairSyn hLhsP hPairSynP q₁ q₂
    let val : NormVal F pairSyn := .fib hf₀ hg₀ hX hY rfl hfP hgP hPairSyn hPairSynP v₁ v₂ p₁Pair p₂Pair .none
    ⟨pairSyn, val, eqPair⟩

def mkDivModFastRes
    {vSyn : RawMor} {k d : Nat}
    (hv : NormVal (rawProd .nat .nat) vSyn)
    (p₁ : RawEq .top .nat (.comp .top (rawProd .nat .nat) .nat (.pi1 .nat .nat .top (.bang .nat) (.bang .nat)) vSyn) (rawNumeral k))
    (p₂ : RawEq .top .nat (.comp .top (rawProd .nat .nat) .nat (.pi2 .nat .nat .top (.bang .nat) (.bang .nat)) vSyn) (rawNumeral d))
    (res : NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw (rawPair .top .nat .nat (rawNumeral k) (rawNumeral d))) :
    NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw vSyn :=
  let wk := rawNumeral_wf k
  let wd := rawNumeral_wf d
  let pk := rawNumeral_isPure k
  let pd := rawNumeral_isPure d
  let q₁ := reTrans p₁ (reSym (rePair1 wk wd rfl rfl rfl pk pd))
  let q₂ := reTrans p₂ (reSym (rePair2 wk wd rfl rfl rfl pk pd))
  let eqToKD := rePairUnique .top .nat .nat rfl rfl rfl hv.wfSyn (rawPair_wf wk wd) hv.pureSyn
    (rawPair_isPure .top .nat .nat (rawNumeral k) (rawNumeral d) rfl rfl rfl pk pd) q₁ q₂
  let stepCong := reCongR divModSucc.wf (rawProd_isPure .nat .nat rfl rfl) (rawProd_isPure .nat .nat rfl rfl) divModSucc_isPure eqToKD
  ⟨res.wSyn, res.val, reTrans stepCong res.eq⟩

def asIdMor? : (g : RawMor) → Option (Σ X' : RawOb, PLift (g = .id X'))
  | .id X' => some ⟨X', ⟨rfl⟩⟩
  | .comp _ _ _ _ _ => none
  | .bang _ => none
  | .pi1 _ _ _ _ _ => none
  | .pi2 _ _ _ _ _ => none
  | .fib _ _ _ _ _ _ _ _ _ => none
  | .eval _ _ => none
  | .curry _ _ _ _ => none
  | .zero => none
  | .suc => none
  | .natRec _ _ _ => none
  | .true => none
  | .chi _ _ _ _ => none
  | .omega _ _ _ _ => none
  | .im _ _ _ => none
  | .imDescParam _ _ _ _ _ _ _ => none

private def asImLiftComp? (E B : RawOb) (pr : RawMor) :
    (m : RawMor) → Option (Σ eSyn : RawMor, PLift (m = .comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn))
  | .comp dom' E' cod' imLiftM eSyn =>
    match eqOb? dom' .top with
    | none => none
    | some ⟨hDomTop⟩ =>
      match eqOb? E' E with
      | none => none
      | some ⟨hEE⟩ =>
        match eqOb? cod' (rawImComp E B pr) with
        | none => none
        | some ⟨hCodIm⟩ =>
          match eqMor? imLiftM (rawImLift E B pr) with
          | none => none
          | some ⟨hLiftEq⟩ =>
            some ⟨eSyn, ⟨by cases hDomTop; cases hEE; cases hCodIm; cases hLiftEq; rfl⟩⟩
  | .id _ => none
  | .bang _ => none
  | .pi1 _ _ _ _ _ => none
  | .pi2 _ _ _ _ _ => none
  | .fib _ _ _ _ _ _ _ _ _ => none
  | .eval _ _ => none
  | .curry _ _ _ _ => none
  | .zero => none
  | .suc => none
  | .natRec _ _ _ => none
  | .true => none
  | .chi _ _ _ _ => none
  | .omega _ _ _ _ => none
  | .im _ _ _ => none
  | .imDescParam _ _ _ _ _ _ _ => none

private def mkImDescParamTopEq {E B : RawOb} {pr vimSyn : RawMor}
    (hETop : E = .top) (hVimLift : vimSyn = rawImLift E B pr)
    (hPr : WfMor pr E B) (hBP : B.isPure = true) (hPrP : pr.isPure = true) :
    NormVal E (.id .top) ×
      RawEq .top (rawImComp E B pr) vimSyn (.comp .top E (rawImComp E B pr) (rawImLift E B pr) (.id .top)) := by
  cases hETop
  let hLT := rawImLift_wf hPr
  let hIP := rawImComp_isPure .top B pr rfl hBP hPrP
  let hLTP := rawImLift_isPure .top B pr rfl hBP hPrP
  let eq0 := reSym (reRightId hLT rfl hIP hLTP)
  exact ⟨.top, castRawEq hVimLift.symm rfl eq0⟩

def mkProdPairVal {A B : RawOb} {s₁ s₂ : RawMor}
    (hA : WfOb A) (hB : WfOb B) (hAP : A.isPure = true) (hBP : B.isPure = true)
    (v₁ : NormVal A s₁) (v₂ : NormVal B s₂) :
    NormVal (rawProd A B) (rawPair .top A B s₁ s₂) :=
  .fib (.bang hA) (.bang hB) hAP hBP rfl hAP hBP
    (rawPair_wf v₁.wfSyn v₂.wfSyn)
    (rawPair_isPure .top A B s₁ s₂ rfl hAP hBP v₁.pureSyn v₂.pureSyn)
    v₁ v₂
    (rePair1 v₁.wfSyn v₂.wfSyn rfl hAP hBP v₁.pureSyn v₂.pureSyn)
    (rePair2 v₁.wfSyn v₂.wfSyn rfl hAP hBP v₁.pureSyn v₂.pureSyn)
    .none

def mkEvalRes {X Y envOb : RawOb} {envSyn body vSyn syn₂ : RawMor}
    (hXOb : WfOb X) (hYOb : WfOb Y) (hEnv : WfOb envOb)
    (hXP : X.isPure = true) (hYP : Y.isPure = true)
    (hPEnv : envOb.isPure = true) (hPureBody : body.isPure = true)
    (hWfBody : WfMor body (rawProd envOb X) Y)
    (hSynWf : WfMor vSyn .top (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)))
    (hSynP : vSyn.isPure = true)
    (envVal : NormVal envOb envSyn) (va : NormVal X syn₂)
    (p₁ : RawEq .top (.exp Y X)
      (.comp .top (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) (.exp Y X)
        (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) vSyn)
      (.comp .top envOb (.exp Y X) (.curry X Y envOb body) envSyn))
    (p₂ : RawEq .top X
      (.comp .top (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) X
        (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) vSyn) syn₂)
    (rBody : NormRes (rawProd envOb X) Y body (rawPair .top envOb X envSyn syn₂)) :
    NormRes (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y (.eval X Y) vSyn :=
  let hExpP := bool_and_intro' hYP hXP
  let hFXP := rawProd_isPure (.exp Y X) X hExpP hXP
  let envWf₁ := envVal.wfSyn
  let envWf₂ := va.wfSyn
  let envP₁ := envVal.pureSyn
  let envP₂ := va.pureSyn
  let cf := RawMor.comp .top envOb (.exp Y X) (.curry X Y envOb body) envSyn
  let cfWf : WfMor cf .top (.exp Y X) := .comp (.curry hXOb hYOb hEnv hWfBody) envWf₁
  let hCurryP := bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) hPEnv) hPureBody
  let cfP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hPEnv) hExpP) hCurryP) envP₁
  let q₁ := reTrans p₁ (reSym (rePair1 cfWf envWf₂ rfl hExpP hXP cfP envP₂))
  let q₂ := reTrans p₂ (reSym (rePair2 cfWf envWf₂ rfl hExpP hXP cfP envP₂))
  let eqToPair :=
    rePairUnique .top (.exp Y X) X hExpP hXP rfl hSynWf (rawPair_wf cfWf envWf₂)
      hSynP (rawPair_isPure .top (.exp Y X) X cf _ rfl hExpP hXP cfP envP₂) q₁ q₂
  let hEvalWf : WfMor (.eval X Y) (rawProd (.exp Y X) X) Y := .eval hXOb hYOb
  let step₁ := reCongR hEvalWf hFXP hYP (bool_and_intro' hXP hYP) eqToPair
  let step₂ := reBetaExp hWfBody envWf₁ envWf₂ rfl hXP hYP hPEnv hPureBody envP₁ envP₂
  let eq := reTrans (reTrans step₁ step₂) rBody.eq
  ⟨rBody.wSyn, rBody.val, eq⟩

def mapNormRes {dom₁ cod₁ dom₂ cod₂ : RawOb} {f₁ f₂ vSyn₁ vSyn₂ : RawMor}
    (g : NormRes dom₁ cod₁ f₁ vSyn₁ → NormRes dom₂ cod₂ f₂ vSyn₂) :
    Except ReadbackError (NormRes dom₁ cod₁ f₁ vSyn₁) →
    Except ReadbackError (NormRes dom₂ cod₂ f₂ vSyn₂)
  | .error e => .error e
  | .ok r => .ok (g r)

private theorem mapNormRes_mono_nonFuel {dom₁ cod₁ dom₂ cod₂ : RawOb} {f₁ f₂ vSyn₁ vSyn₂ : RawMor}
    {g : NormRes dom₁ cod₁ f₁ vSyn₁ → NormRes dom₂ cod₂ f₂ vSyn₂}
    {x₁ x₂ : Except ReadbackError (NormRes dom₁ cod₁ f₁ vSyn₁)}
    {r : Except ReadbackError (NormRes dom₂ cod₂ f₂ vSyn₂)}
    (hr : r ≠ .error .outOfFuel)
    (hx : ∀ r', r' ≠ .error .outOfFuel → x₁ = r' → x₂ = r')
    (h : mapNormRes g x₁ = r) :
    mapNormRes g x₂ = r := by
  cases hx₁ : x₁ with
  | error e =>
    rw [hx₁] at h
    dsimp only [mapNormRes] at h
    cases h
    have he : (.error e : Except ReadbackError (NormRes dom₁ cod₁ f₁ vSyn₁)) ≠ .error .outOfFuel :=
      fun hc => hr (congrArg Except.error (Except.error.inj hc))
    rw [hx (.error e) he hx₁]
    rfl
  | ok a =>
    have hOk := hx (.ok a) (by intro c; cases c) hx₁
    dsimp only [mapNormRes]
    rw [hOk]
    exact by rw [hx₁] at h; exact h

def matchDivModFast? (f : RawMor) (dom cod : RawOb) :
    Option (PLift (dom = rawProd .nat .nat ∧ cod = rawProd .nat .nat ∧ f = divModSucc.raw)) :=
  match asNatProdOb? dom with
  | none => none
  | some ⟨hd⟩ =>
    match asNatProdOb? cod with
    | none => none
    | some ⟨hc⟩ =>
      match eqMor? f divModSucc.raw with
      | none => none
      | some ⟨hf⟩ => some ⟨⟨hd, hc, hf⟩⟩

mutual
  def evalNorm (fuel vmFuel : Nat) {dom cod : RawOb} (f : RawMor)
      (hw : WfMor f dom cod) (hfPure : f.isPure = true)
      {vSyn : RawMor} (v : NormVal dom vSyn) :
      Except ReadbackError (NormRes dom cod f vSyn) :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match matchDivModFast? f dom cod with
      | some ⟨⟨hDom, hCod, hfDm⟩⟩ =>
        let vPair : NormVal (rawProd .nat .nat) vSyn := hDom ▸ v
        match vPair with
        | .fib _ _ _ _ _ _ _ _ _ v₁ v₂ p₁ p₂ _ =>
          match v₁ with
          | .nat k =>
            match v₂ with
            | .nat d =>
              match evalDivModSucc fuel vmFuel k d with
              | .error e => .error e
              | .ok resDiv =>
                .ok (castNormRes hDom hCod hfDm (mkDivModFastRes vPair p₁ p₂ resDiv))
      | none =>
        match f with
        | .id X =>
          let inv := wfMor_id_inv hw
          let v' : NormVal X vSyn := inv.1 ▸ v
          let eq := reLeftId (v'.wfSyn) rfl hfPure (v'.pureSyn)
          .ok (castNormRes inv.1 inv.2.1 rfl ⟨vSyn, v', eq⟩)
        | .comp X _ _ g h =>
          let inv := wfMor_comp_inv hw
          let h1 := bool_and_left' hfPure
          let h2 := bool_and_left' h1
          let h3 := bool_and_left' h2
          let hX := bool_and_left' h3
          let hY := bool_and_right' h3
          let hZ := bool_and_right' h2
          let hgP := bool_and_right' h1
          let hhP := bool_and_right' hfPure
          let vX : NormVal X vSyn := inv.1 ▸ v
          match evalNorm fuel vmFuel h inv.2.2.2 hhP vX with
          | .error e => .error e
          | .ok rh =>
            match evalNorm fuel vmFuel g inv.2.2.1 hgP rh.val with
            | .error e => .error e
            | .ok rg =>
              let s₁ := reAss inv.2.2.1 inv.2.2.2 vX.wfSyn rfl hX hY hZ hgP hhP vX.pureSyn
              let s₂ := reCongR inv.2.2.1 hY hZ hgP rh.eq
              let eq := reTrans (reTrans s₁ s₂) rg.eq
              .ok (castNormRes inv.1 inv.2.1 rfl ⟨rg.wSyn, rg.val, eq⟩)
        | .bang X =>
          let inv := wfMor_bang_inv hw
          let vX : NormVal X vSyn := inv.1 ▸ v
          let eq := reTerm (.comp (.bang inv.2.2) vX.wfSyn) (.id .top) rfl
            (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hfPure) rfl) hfPure) vX.pureSyn) rfl
          .ok (castNormRes inv.1 inv.2.1 rfl ⟨.id .top, .top, eq⟩)
        | .pi1 X Y S f₀ g₀ =>
          let inv := wfMor_pi1_inv hw
          let vFib : NormVal (.fib X Y S f₀ g₀) vSyn := inv.1 ▸ v
          match vFib with
          | .fib _ _ _ _ _ _ _ _ _ v₁ _ p₁ _ _ =>
            .ok (castNormRes inv.1 inv.2.1 rfl ⟨_, v₁, p₁⟩)
        | .pi2 X Y S f₀ g₀ =>
          let inv := wfMor_pi2_inv hw
          let vFib : NormVal (.fib X Y S f₀ g₀) vSyn := inv.1 ▸ v
          match vFib with
          | .fib _ _ _ _ _ _ _ _ _ _ v₂ _ p₂ _ =>
            .ok (castNormRes inv.1 inv.2.1 rfl ⟨_, v₂, p₂⟩)
        | .fib X Y S Z f₀ g₀ u w q =>
          let inv := wfMor_fib_inv hw
          let h1 := bool_and_left' hfPure
          let h2 := bool_and_left' h1
          let h3 := bool_and_left' h2
          let h4 := bool_and_left' h3
          let h5 := bool_and_left' h4
          let h6 := bool_and_left' h5
          let h7 := bool_and_left' h6
          let hX := bool_and_left' h7
          let hY := bool_and_right' h7
          let hS := bool_and_right' h6
          let hZ := bool_and_right' h5
          let hf₀P := bool_and_right' h4
          let hg₀P := bool_and_right' h3
          let huP := bool_and_right' h2
          let hwP := bool_and_right' h1
          let hqP := bool_and_right' hfPure
          let vZ : NormVal Z vSyn := inv.1 ▸ v
          match evalNorm fuel vmFuel u inv.2.2.2.2.1 huP vZ with
          | .error e => .error e
          | .ok ru =>
            match evalNorm fuel vmFuel w inv.2.2.2.2.2.1 hwP vZ with
            | .error e => .error e
            | .ok rwM =>
              let F := RawOb.fib X Y S f₀ g₀
              let hFP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hf₀P) hg₀P
              let fibMor := RawMor.fib X Y S Z f₀ g₀ u w q
              let hFibMor : WfMor fibMor Z F := .fib inv.2.2.1 inv.2.2.2.1 inv.2.2.2.2.1 inv.2.2.2.2.2.1 inv.2.2.2.2.2.2
              let lhs := RawMor.comp .top Z F fibMor vSyn
              let hLhs : WfMor lhs .top F := .comp hFibMor vZ.wfSyn
              let hLhsP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hZ) hFP) hfPure) vZ.pureSyn
              let hPi1 : WfMor (.pi1 X Y S f₀ g₀) F X := .pi1 inv.2.2.1 inv.2.2.2.1
              let hPi2 : WfMor (.pi2 X Y S f₀ g₀) F Y := .pi2 inv.2.2.1 inv.2.2.2.1
              let fib1Eq := reFib1 inv.2.2.1 inv.2.2.2.1 inv.2.2.2.2.1 inv.2.2.2.2.2.1 hX hY hS hZ hf₀P hg₀P huP hwP
                { raw := q, hWf := inv.2.2.2.2.2.2, hPure := hqP, hDomP := hZ, hCodP := hS,
                  hLhsP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hX) hS) hf₀P) huP,
                  hRhsP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hY) hS) hg₀P) hwP,
                  hLhsWf := .comp inv.2.2.1 inv.2.2.2.2.1, hRhsWf := .comp inv.2.2.2.1 inv.2.2.2.2.2.1 }
              let fib2Eq := reFib2 inv.2.2.1 inv.2.2.2.1 inv.2.2.2.2.1 inv.2.2.2.2.2.1 hX hY hS hZ hf₀P hg₀P huP hwP
                { raw := q, hWf := inv.2.2.2.2.2.2, hPure := hqP, hDomP := hZ, hCodP := hS,
                  hLhsP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hX) hS) hf₀P) huP,
                  hRhsP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hY) hS) hg₀P) hwP,
                  hLhsWf := .comp inv.2.2.1 inv.2.2.2.2.1, hRhsWf := .comp inv.2.2.2.1 inv.2.2.2.2.2.1 }
              let p₁Raw :=
                reTrans
                  (reSym (reAss hPi1 hFibMor vZ.wfSyn rfl hZ hFP hX hFP hfPure vZ.pureSyn))
                  (reTrans (reCongL fib1Eq vZ.wfSyn rfl hZ vZ.pureSyn) ru.eq)
              let p₂Raw :=
                reTrans
                  (reSym (reAss hPi2 hFibMor vZ.wfSyn rfl hZ hFP hY hFP hfPure vZ.pureSyn))
                  (reTrans (reCongL fib2Eq vZ.wfSyn rfl hZ vZ.pureSyn) rwM.eq)
              let fallback : Unit → Except ReadbackError (NormRes Z F fibMor vSyn) := fun () =>
                let compat : FibCompat X Y S f₀ g₀ ru.wSyn rwM.wSyn :=
                  .proof (wfMor_obs inv.2.2.2.2.1).1 hZ inv.2.2.2.2.1 inv.2.2.2.2.2.1
                    huP hwP inv.2.2.2.2.2.2 hqP vZ ru.eq rwM.eq
                let val : NormVal F lhs :=
                  .fib inv.2.2.1 inv.2.2.2.1 hX hY hS hf₀P hg₀P hLhs hLhsP ru.val rwM.val p₁Raw p₂Raw compat
                .ok ⟨lhs, val, reRefl hLhs rfl hFP hLhsP⟩
              let resZ : Except ReadbackError (NormRes Z F fibMor vSyn) :=
                match matchProdFibLegs? inv.2.2.1 inv.2.2.2.1 with
                | none => fallback ()
                | some ⟨⟨hSTop, hfEq, hgEq⟩⟩ =>
                  .ok (mkProdFibRes hSTop hfEq hgEq inv.2.2.1 inv.2.2.2.1
                    inv.2.2.2.2.1 inv.2.2.2.2.2.1 inv.2.2.2.2.2.2
                    hZ hX hY hf₀P hg₀P huP hwP hqP vZ.wfSyn vZ.pureSyn ru.val rwM.val p₁Raw p₂Raw)
              match resZ with
              | .error e => .error e
              | .ok rz => .ok (castNormRes inv.1 inv.2.1 rfl rz)
        | .eval X Y =>
          let inv := wfMor_eval_inv hw
          let hXOb := inv.2.2.1
          let hYOb := inv.2.2.2
          let hXP := bool_and_left' hfPure
          let hYP := bool_and_right' hfPure
          let vFib : NormVal (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) vSyn := inv.1 ▸ v
          match vFib with
          | .fib _ _ _ _ _ _ _ hSynWf hSynP vf va p₁ p₂ _ =>
            match vf with
            | @NormVal.exp _ _ envOb envSyn _ _ hEnv _ _ hPEnv envVal body hWfBody hPureBody =>
              let envValPair := mkProdPairVal hEnv hXOb hPEnv hXP envVal va
              mapNormRes
                (fun rBody => castNormRes inv.1 inv.2.1 rfl
                  (mkEvalRes hXOb hYOb hEnv hXP hYP hPEnv hPureBody hWfBody hSynWf hSynP envVal va p₁ p₂ rBody))
                (evalNorm fuel vmFuel body hWfBody hPureBody envValPair)
        | .curry X Y Z body =>
          let inv := wfMor_curry_inv hw
          let h1 := bool_and_left' hfPure
          let h2 := bool_and_left' h1
          let hX := bool_and_left' h2
          let hY := bool_and_right' h2
          let hZ := bool_and_right' h1
          let hBodyP := bool_and_right' hfPure
          let vZ : NormVal Z vSyn := inv.1 ▸ v
          let hCurryWf : WfMor (.curry X Y Z body) Z (.exp Y X) :=
            .curry inv.2.2.1 inv.2.2.2.1 inv.2.2.2.2.1 inv.2.2.2.2.2
          let ret : NormVal (.exp Y X) _ :=
            .exp inv.2.2.2.1 inv.2.2.1 inv.2.2.2.2.1 hY hX hZ vZ body inv.2.2.2.2.2 hBodyP
          let eq := reRefl (.comp hCurryWf vZ.wfSyn) rfl (bool_and_intro' hY hX)
            (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hZ) (bool_and_intro' hY hX)) hfPure) vZ.pureSyn)
          .ok (castNormRes inv.1 inv.2.1 rfl ⟨_, ret, eq⟩)
        | .zero =>
          let inv := wfMor_zero_inv hw
          let vTop : NormVal .top vSyn := inv.1 ▸ v
          match vTop with
          | .top =>
            let eq := reRightId .zero rfl rfl rfl
            .ok (castNormRes inv.1 inv.2 rfl ⟨rawNumeral 0, .nat 0, eq⟩)
        | .suc =>
          let inv := wfMor_suc_inv hw
          let vNat : NormVal .nat vSyn := inv.1 ▸ v
          match vNat with
          | .nat n =>
            let wfN1 := rawNumeral_wf (n + 1)
            let eq := reRefl wfN1 rfl rfl (rawNumeral_isPure (n + 1))
            .ok (castNormRes inv.1 inv.2 rfl ⟨rawNumeral (n + 1), .nat (n + 1), eq⟩)
        | .natRec X z s =>
          let inv := wfMor_natRec_inv hw
          let h1 := bool_and_left' hfPure
          let hX := bool_and_left' h1
          let hzP := bool_and_right' h1
          let hsP := bool_and_right' hfPure
          let vNat : NormVal .nat vSyn := inv.1 ▸ v
          match vNat with
          | .nat n =>
            match evalNatRec fuel vmFuel X z s inv.2.2.1 inv.2.2.2 hX hzP hsP n with
            | .error e => .error e
            | .ok r => .ok (castNormRes inv.1 inv.2.1 rfl r)
        | .true =>
          let inv := wfMor_true_inv hw
          let vTop : NormVal .top vSyn := inv.1 ▸ v
          match vTop with
          | .top =>
            let eq := reRightId .true rfl rfl rfl
            .ok (castNormRes inv.1 inv.2 rfl ⟨.true, .omega .true .true rfl, eq⟩)
        | .chi X Y g mono =>
          let inv := wfMor_chi_inv hw
          let h1 := bool_and_left' hfPure
          let h2 := bool_and_left' h1
          let hY := bool_and_right' h2
          let vY : NormVal Y vSyn := inv.1 ▸ v
          let hChiWf : WfMor (.chi X Y g mono) Y .omega := .chi inv.2.2.1 inv.2.2.2
          let syn := RawMor.comp .top Y .omega (.chi X Y g mono) vSyn
          let hSyn : WfMor syn .top .omega := .comp hChiWf vY.wfSyn
          let hSynP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hY) rfl) hfPure) vY.pureSyn
          .ok (castNormRes inv.1 inv.2.1 rfl ⟨syn, .omega syn hSyn hSynP, reRefl hSyn rfl rfl hSynP⟩)
        | .omega X Y g mono =>
          match asIdMor? g with
          | some ⟨_, ⟨hId⟩⟩ => .ok (omegaIdStep X Y g mono hId hw hfPure v)
          | none =>
            let inv := wfMor_omega_inv hw
            let h1 := bool_and_left' hfPure
            let h2 := bool_and_left' h1
            let hX := bool_and_left' h2
            let hY := bool_and_right' h2
            let hgP := bool_and_right' h1
            let hmP := bool_and_right' hfPure
            let src := RawOb.fib Y .top .omega (.chi X Y g mono) .true
            let vFib : NormVal (.fib Y .top .omega (.chi X Y g mono) .true) vSyn := inv.1 ▸ v
            match vFib with
            | .fib (syn₁ := vySyn) _ _ _ _ _ _ _ hSynWf hSynP vy _ p₁ _ compat =>
              let cand := RawMor.comp .top src X (.omega X Y g mono) vSyn
              let hCand : WfMor cand .top X := .comp (.omega inv.2.2.1 inv.2.2.2) hSynWf
              let hCandP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl (vFib.pureOb)) hX) hfPure) hSynP
              let finishOmega {vxSyn : RawMor} (vx : NormVal X vxSyn)
                  (eqGxVy : RawEq .top Y (.comp .top X Y g vxSyn) vySyn) :
                  NormRes dom cod (.omega X Y g mono) vSyn :=
                let s₁ := reSym (reAss inv.2.2.1 (.omega inv.2.2.1 inv.2.2.2) hSynWf rfl vFib.pureOb hX hY hgP hfPure hSynP)
                let s₂ := reCongL (reOmegaFactor inv.2.2.1 inv.2.2.2 hX hY hgP hmP) hSynWf rfl vFib.pureOb hSynP
                let pPi1ToGx := reTrans p₁ (reSym eqGxVy)
                let eqBoth := reTrans (reTrans s₁ s₂) pPi1ToGx
                let finalP := reToMonic inv.2.2.1 hCand vx.wfSyn inv.2.2.2 hX hY hgP hCandP vx.pureSyn hmP eqBoth
                castNormRes inv.1 inv.2.1 rfl ⟨vxSyn, vx, finalP⟩
              let legacyOmega : Unit → Except ReadbackError (NormRes dom cod (.omega X Y g mono) vSyn) := fun () =>
                let hObX := (wfMor_obs inv.2.2.1).1
                match extractNormValFromVM vmFuel X hObX hX cand with
                | .error e => .error e
                | .ok ⟨_, vx⟩ =>
                  match evalNorm fuel vmFuel g inv.2.2.1 hgP vx with
                  | .error e => .error e
                  | .ok rG =>
                    match normValEqProof rG.val vy with
                    | none => .error (.proofCheckFailed "omega: f(witness) /= target")
                    | some peq => .ok (finishOmega vx (reTrans rG.eq peq))
              match compat with
              | .none => legacyOmega ()
              | .proof .. | .obs .. =>
                let direct :=
                  bindEx (extractFibOmegaWitness fuel vmFuel vFib) fun wit =>
                    bindOptEx "omega: witness mismatch" (tryCastChiWitWf inv.2.2.1 vy.wfSyn wit)
                      fun ⟨_, vx', eqGxVy, _⟩ =>
                        .ok (finishOmega vx' eqGxVy)
                match vmFuel with
                | 0 => direct
                | _ + 1 => orElseNonFuel direct legacyOmega
        | .im E B p =>
          let inv := wfMor_im_inv hw
          let h1 := bool_and_left' hfPure
          let hB := bool_and_right' h1
          let vB : NormVal B vSyn := inv.1 ▸ v
          let hImWf : WfMor (.im E B p) B .omega := .im inv.2.2
          let syn := RawMor.comp .top B .omega (.im E B p) vSyn
          let hSyn : WfMor syn .top .omega := .comp hImWf vB.wfSyn
          let hSynP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hB) rfl) hfPure) vB.pureSyn
          .ok (castNormRes inv.1 inv.2.1 rfl ⟨syn, .omega syn hSyn hSynP, reRefl hSyn rfl rfl hSynP⟩)
        | .imDescParam P E B Z pr f hResp =>
          let inv := wfMor_imDescParam_inv hw
          let hRespP := bool_and_right' hfPure
          let h1 := bool_and_left' hfPure
          let hfP := bool_and_right' h1
          let h2 := bool_and_left' h1
          let hPrP := bool_and_right' h2
          let h3 := bool_and_left' h2
          let hZP := bool_and_right' h3
          let h4 := bool_and_left' h3
          let hBP := bool_and_right' h4
          let h5 := bool_and_left' h4
          let hPP := bool_and_left' h5
          let hEP := bool_and_right' h5
          let hP := inv.2.2.1
          let hZ := inv.2.2.2.1
          let hPr := inv.2.2.2.2.1
          let hf := inv.2.2.2.2.2.1
          let hRespWf := inv.2.2.2.2.2.2
          let hObsPr := wfMor_obs hPr
          let hE := hObsPr.1
          let hIP := rawImComp_isPure E B pr hEP hBP hPrP
          let hLiftWf := rawImLift_wf hPr
          let hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
          let vPair : NormVal (rawProd P (rawImComp E B pr)) vSyn := inv.1 ▸ v
          match vPair with
          | .fib (syn₂ := vimSyn) _ _ _ _ _ _ _ hSynWf hSynP vp vim pFst pSnd _ =>
            let finishImDescParam {veSyn : RawMor} (ve : NormVal E veSyn)
                (eqIm : RawEq .top (rawImComp E B pr) vimSyn
                  (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn)) :
                Except ReadbackError (NormRes dom cod (.imDescParam P E B Z pr f hResp) vSyn) :=
              let vPE := mkProdPairVal hP hE hPP hEP vp ve
              match evalNorm fuel vmFuel f hf hfP vPE with
              | .error e => .error e
              | .ok rF =>
                .ok (castNormRes inv.1 inv.2.1 rfl
                  (mkImDescParamRes hP hE hZ hPr hf hRespWf hPP hEP hBP hZP hPrP hfP hRespP
                    hSynWf hSynP vp ve pFst pSnd eqIm rF))
            match vim with
            | .fib _ _ _ _ _ _ _ hVimWf hVimP vb _ qB _ innerCompat =>
              let legacyFallback : Unit → Except ReadbackError (NormRes dom cod (.imDescParam P E B Z pr f hResp) vSyn) := fun () =>
                let tier2VM : Unit → Except ReadbackError (NormRes dom cod (.imDescParam P E B Z pr f hResp) vSyn) := fun () =>
                  let witExpr := Protop.VM.Expr.fst (.app (.snd (.thd4 (.app (Protop.VM.compileRawMor true vimSyn) .unit))) .unit)
                  match Protop.VM.runFuel vmFuel witExpr with
                  | .error .outOfFuel => .error (.vmError "out of fuel")
                  | .error (.unboundVar _) => .error (.vmError "unbound variable")
                  | .error (.typeError msg) => .error (.vmError msg)
                  | .ok (vE, _) =>
                    match valToNormVal E hE hEP vE with
                    | .error err => .error err
                    | .ok ⟨_, ve⟩ =>
                      match evalNorm fuel vmFuel pr hPr hPrP ve with
                      | .error err => .error err
                      | .ok rPr =>
                        match normValEqProof rPr.val vb with
                        | none => .error (.proofCheckFailed "imDescParam: witness image /= point")
                        | some pEqB =>
                          let eqIm := mkImDescParamTier2Eq hE hPr hEP hBP hPrP hVimWf hVimP ve qB
                            (reTrans rPr.eq pEqB)
                          finishImDescParam ve eqIm
                match asImLiftComp? E B pr vimSyn with
                | some ⟨eSyn, ⟨hVimEq⟩⟩ =>
                  let hVimWf' : WfMor (.comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn)
                      .top (rawImComp E B pr) := hVimEq ▸ vim.wfSyn
                  let hESyn := (wfMor_comp_inv hVimWf').2.2.2
                  let hVimP' : (RawMor.comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn).isPure = true :=
                    hVimEq ▸ vim.pureSyn
                  let hESynP : eSyn.isPure = true := bool_and_right' hVimP'
                  match evalNorm fuel vmFuel eSyn hESyn hESynP .top with
                  | .error e => .error e
                  | .ok rE =>
                    let eqE := reTrans (reSym (reRightId hESyn rfl hEP hESynP)) rE.eq
                    let eqPre := reCongR hLiftWf hEP hIP hLiftP eqE
                    let eqIm := castRawEq hVimEq.symm rfl eqPre
                    finishImDescParam rE.val eqIm
                | none =>
                  match eqOb? E .top with
                  | none => tier2VM ()
                  | some ⟨hETop⟩ =>
                    match eqMor? vimSyn (rawImLift E B pr) with
                    | none => tier2VM ()
                    | some ⟨hVimLift⟩ =>
                      let ⟨veTop, eqImTop⟩ := mkImDescParamTopEq hETop hVimLift hPr hBP hPrP
                      finishImDescParam veTop eqImTop
              match innerCompat with
              | .none => legacyFallback ()
              | .proof .. | .obs .. =>
                let direct :=
                  bindEx (extractFibOmegaWitness fuel vmFuel vim) fun wit =>
                    bindOptEx "imDescParam: witness mismatch" (tryCastImWitWf hPr vb.wfSyn wit)
                      fun ⟨_, ve', eqPr, _⟩ =>
                        let eqIm := mkImDescParamTier2Eq hE hPr hEP hBP hPrP hVimWf hVimP ve' qB eqPr
                        finishImDescParam ve' eqIm
                match vmFuel with
                | 0 => direct
                | _ + 1 => orElseNonFuel direct legacyFallback

  def evalNatRec (fuel vmFuel : Nat) (X : RawOb) (z s : RawMor)
      (hz : WfMor z .top X) (hs : WfMor s X X)
      (hX : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true) (n : Nat) :
      Except ReadbackError (NormRes .nat X (.natRec X z s) (rawNumeral n)) :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match n with
      | 0 =>
        match evalNorm fuel vmFuel z hz hzP .top with
        | .error e => .error e
        | .ok resZ =>
          let eq := reTrans (reRecZ hz hs hX hzP hsP) (reTrans (reSym (reRightId hz rfl hX hzP)) resZ.eq)
          .ok ⟨resZ.wSyn, resZ.val, eq⟩
      | k + 1 =>
        match evalNatRec fuel vmFuel X z s hz hs hX hzP hsP k with
        | .error e => .error e
        | .ok resK =>
          match evalNorm fuel vmFuel s hs hsP resK.val with
          | .error e => .error e
          | .ok resNext =>
            let hRec : WfMor (.natRec X z s) .nat X := .natRec hz hs
            let hRecP := bool_and_intro' (bool_and_intro' hX hzP) hsP
            let hkWf := rawNumeral_wf k
            let hkP := rawNumeral_isPure k
            let s₁ := reSym (reAss hRec .suc hkWf rfl rfl rfl hX hRecP rfl hkP)
            let s₂ := reCongL (reRecS hz hs hX hzP hsP) hkWf rfl rfl hkP
            let s₃ := reAss hs hRec hkWf rfl rfl hX hX hsP hRecP hkP
            let s₄ := reCongR hs hX hX hsP resK.eq
            let eq := reTrans (reTrans (reTrans (reTrans s₁ s₂) s₃) s₄) resNext.eq
            .ok ⟨resNext.wSyn, resNext.val, eq⟩

  def evalDivModSucc (fuel vmFuel k d : Nat) :
      Except ReadbackError (NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw
        (rawPair .top .nat .nat (rawNumeral k) (rawNumeral d))) :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      let nn := rawProd .nat .nat
      let hnnP := rawProd_isPure .nat .nat rfl rfl
      match k with
      | 0 =>
        let syn := rawPair .top .nat .nat .zero .zero
        let wz := WfMor.zero
        let p₁ := rePair1 wz wz rfl rfl rfl rfl rfl
        let p₂ := rePair2 wz wz rfl rfl rfl rfl rfl
        let val : NormVal nn syn :=
          .fib (.bang .nat) (.bang .nat) rfl rfl rfl rfl rfl
            (rawPair_wf wz wz) (rawPair_isPure .top .nat .nat .zero .zero rfl rfl rfl rfl rfl)
            (.nat 0) (.nat 0) p₁ p₂ .none
        let baseEq := reOfProof (divModSuccZeroEq d) (divModSuccZeroEq_isPure d)
        let lhsEq :
            (divModSucc ∘ Mor.pair Mor.zero (Mor.numeral d)).raw =
              .comp .top nn nn divModSucc.raw (rawPair .top .nat .nat (rawNumeral 0) (rawNumeral d)) := by
          change RawMor.comp .top nn nn divModSucc.raw (Mor.pair Mor.zero (Mor.numeral d)).raw = _
          rw [pair_raw_eq mor_zero_raw (numeral_raw d), ob_top_raw, ob_nat_raw]
        let rhsEq : (Mor.pair Mor.zero Mor.zero).raw = syn := rfl
        .ok ⟨syn, val, castRawEq lhsEq rhsEq baseEq⟩
      | k + 1 =>
        match evalDivModSucc fuel vmFuel k d with
        | .error e => .error e
        | .ok resPrev =>
          let wk := rawNumeral_wf k
          let wd := rawNumeral_wf d
          let pk := rawNumeral_isPure k
          let pd := rawNumeral_isPure d
          let pairPrevSyn := rawPair .top .nat .nat (rawNumeral k) (rawNumeral d)
          let dmK := RawMor.comp .top nn nn divModSucc.raw pairPrevSyn
          let vIn := mkProdPairVal (rawProd_wf .nat .nat) .nat hnnP rfl resPrev.val (.nat d)
          match evalNorm fuel vmFuel divModStepBody.raw divModStepBody.wf divModStepBody_isPure vIn with
          | .error e => .error e
          | .ok resNext =>
            let rawStep := reOfProof (divModSuccStepToBody k d) (divModSuccStepToBody_isPure k d)
            let lhsEq :
                (divModSucc ∘ Mor.pair (Mor.numeral (k + 1)) (Mor.numeral d)).raw =
                  .comp .top nn nn divModSucc.raw (rawPair .top .nat .nat (rawNumeral (k + 1)) (rawNumeral d)) := by
              change RawMor.comp .top nn nn divModSucc.raw (Mor.pair (Mor.numeral (k + 1)) (Mor.numeral d)).raw = _
              rw [pair_raw_eq (numeral_raw (k + 1)) (numeral_raw d), ob_top_raw, ob_nat_raw]
            let rhsEq :
                (divModStepBody ∘ Mor.pair (divModSucc ∘ Mor.pair (Mor.numeral k) (Mor.numeral d)) (Mor.numeral d)).raw =
                  .comp .top (rawProd nn .nat) nn divModStepBody.raw (rawPair .top nn .nat dmK (rawNumeral d)) := by
              change RawMor.comp .top (rawProd nn .nat) nn divModStepBody.raw
                (Mor.pair (divModSucc ∘ Mor.pair (Mor.numeral k) (Mor.numeral d)) (Mor.numeral d)).raw = _
              rw [pair_raw_eq
                (by change RawMor.comp .top nn nn divModSucc.raw (Mor.pair (Mor.numeral k) (Mor.numeral d)).raw = _
                    rw [pair_raw_eq (numeral_raw k) (numeral_raw d), ob_top_raw, ob_nat_raw])
                (numeral_raw d), ob_prod_raw, ob_top_raw, ob_nat_raw]
            let pStep := castRawEq lhsEq rhsEq rawStep
            let hProdNnNatP := rawProd_isPure nn .nat hnnP rfl
            let pPairCong := rePairCong .top nn .nat rfl hnnP rfl resPrev.eq (reRefl wd rfl rfl pd)
            let pCong := reCongR divModStepBody.wf hProdNnNatP hnnP divModStepBody_isPure pPairCong
            .ok ⟨resNext.wSyn, resNext.val, reTrans (reTrans pStep pCong) resNext.eq⟩

  def extractFibOmegaWitness (fuel vmFuel : Nat)
      {Y : RawOb} {pred vSyn : RawMor}
      (vFib : NormVal (.fib Y .top .omega pred .true) vSyn) :
      Except ReadbackError OmegaWit :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match vFib with
      | .fib _ _ _ _ _ _ _ _ _ _ _ _ _ compat =>
        match compat with
        | .none => .error (.unsupportedMorph "omega/im: fiber has no compatibility proof")
        | .proof _ _ _ _ _ _ hq hqP vz _ _ =>
          evalProofObs fuel vmFuel _ hq hqP vz .done false .true
        | .obs plan =>
          evalObsEq fuel vmFuel plan .done false .true

  def evalObsEq (fuel vmFuel : Nat)
      {Y : RawOb} (plan : ObsEq Y) (obs : OmegaObs Y) (dir : Bool) (w : OmegaWit) :
      Except ReadbackError OmegaWit :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match plan with
      | .id _ => .ok w
      | .constTrue w₀ => if dir then .ok .true else .ok w₀
      | .sym p => evalObsEq fuel vmFuel p obs (!dir) w
      | .trans p q =>
        match dir with
        | true =>
          bindEx (evalObsEq fuel vmFuel p obs true w) fun wMid =>
            evalObsEq fuel vmFuel q obs true wMid
        | false =>
          bindEx (evalObsEq fuel vmFuel q obs false w) fun wMid =>
            evalObsEq fuel vmFuel p obs false wMid
      | .raw hp hpP v => evalProofObs fuel vmFuel _ hp hpP v obs dir w
      | .cong hf hfP v₁ v₂ eq p => transportObsPt fuel vmFuel hf hfP v₁ v₂ eq p obs dir w
      | .pi1 hf hg hPX hPY hPS hPF hPG p =>
        evalObsEq fuel vmFuel p (.pi1 hf hg hPX hPY hPS hPF hPG obs) dir w
      | .pi2 hf hg hPX hPY hPS hPF hPG p =>
        evalObsEq fuel vmFuel p (.pi2 hf hg hPX hPY hPS hPF hPG obs) dir w
      | .fibUnique p₁ p₂ =>
        match obs with
        | .pi1 _ _ _ _ _ _ _ k => evalObsEq fuel vmFuel p₁ k dir w
        | .pi2 _ _ _ _ _ _ _ k => evalObsEq fuel vmFuel p₂ k dir w

  def evalProofObs (fuel vmFuel : Nat)
      {dom cod : RawOb} {lhs rhs vSyn : RawMor}
      (p : RawProof) (hp : WfProof p dom cod lhs rhs) (hpP : p.isPure = true)
      (v : NormVal dom vSyn) (obs : OmegaObs cod) (dir : Bool) (w : OmegaWit) :
      Except ReadbackError OmegaWit :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match p with
      | .refl _ _ _ => .ok w
      | .sym _ _ _ _ p' =>
        let inv := wfProof_sym_inv hp
        let hp'P := bool_and_right' hpP
        evalProofObs fuel vmFuel p' inv.2.2.2.2 hp'P (inv.1 ▸ v) (inv.2.1 ▸ obs) (!dir) w
      | .trans _ _ _ _ _ p' q' =>
        let inv := wfProof_trans_inv hp
        let hp'P := bool_and_right' (bool_and_left' hpP)
        let hq'P := bool_and_right' hpP
        let v' := inv.1 ▸ v
        let obs' := inv.2.1 ▸ obs
        let hp' := inv.2.2.2.2.1
        let hq' := inv.2.2.2.2.2
        match dir with
        | true =>
          bindEx (evalProofObs fuel vmFuel p' hp' hp'P v' obs' true w) fun wMid =>
            evalProofObs fuel vmFuel q' hq' hq'P v' obs' true wMid
        | false =>
          bindEx (evalProofObs fuel vmFuel q' hq' hq'P v' obs' false w) fun wMid =>
            evalProofObs fuel vmFuel p' hp' hp'P v' obs' false wMid
      | .cong _ _ Z' _ _ g₁ g₂ p' q' =>
        let inv := wfProof_cong_inv hp
        let hq'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hp'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hg₂P := bool_and_right' h2
        let h3 := bool_and_left' h2
        let hg₁P := bool_and_right' h3
        let h4 := bool_and_left' h3
        let hf₂P := bool_and_right' h4
        let h5 := bool_and_left' h4
        let hf₁P := bool_and_right' h5
        let h6 := bool_and_left' h5
        let h7 := bool_and_left' h6
        let hX'P := bool_and_left' h7
        let v' := inv.1 ▸ v
        let obs' : OmegaObs Z' := inv.2.1 ▸ obs
        let hp' := inv.2.2.2.2.1
        let hfPair := wfProof_wfMor' hp'
        let hgPair := wfProof_wfMor' inv.2.2.2.2.2
        match q' with
        | .refl _ _ _ =>
          bindEx (evalNorm fuel vmFuel g₁ hgPair.1 hg₁P v') fun r₁ =>
            evalProofObs fuel vmFuel p' hp' hp'P r₁.val obs' dir w
        | .sym _ _ _ _ _ | .trans _ _ _ _ _ _ _ | .cong _ _ _ _ _ _ _ _ _ | .ass _ _ _ _ _ _ _
        | .leftId _ _ _ | .rightId _ _ _ | .term _ _ _ | .pi1Pi2 _ _ _ _ _
        | .fib1 _ _ _ _ _ _ _ _ _ | .fib2 _ _ _ _ _ _ _ _ _ | .fibUnique _ _ _ _ _ _ _ _ _ _
        | .curryEval _ _ _ _ _ | .curryUnique _ _ _ _ _ _ _ | .recZ _ _ _ | .recS _ _ _
        | .recUnique _ _ _ _ _ _ | .chiComm _ _ _ _ | .omegaFactor _ _ _ _ | .chiUnique _ _ _ _ _ _ _
        | .imIntro _ _ _ | .imElim _ _ _ _ _ | .imElimParam _ _ _ _ _ _ | .imDescParamBeta _ _ _ _ _ _ _
        | .diagElim _ _ _ _ _ _ | .acNat _ _ _ _ =>
          let plan₁₂ : ObsEq _ := .raw inv.2.2.2.2.2 hq'P v'
          match dir with
          | true =>
            bindEx (evalNorm fuel vmFuel g₁ hgPair.1 hg₁P v') fun r₁ =>
              bindEx (evalProofObs fuel vmFuel p' hp' hp'P r₁.val obs' true w) fun wMid =>
                bindEx (evalNorm fuel vmFuel g₂ hgPair.2 hg₂P v') fun r₂ =>
                  let eqMid := reCongL (reOfRawProof q' inv.2.2.2.2.2 hq'P) v'.wfSyn rfl hX'P v'.pureSyn
                  let eq₁₂ := reTrans (reSym r₁.eq) (reTrans eqMid r₂.eq)
                  transportObsPt fuel vmFuel hfPair.2 hf₂P r₁.val r₂.val eq₁₂ plan₁₂ obs' true wMid
          | false =>
            bindEx (evalNorm fuel vmFuel g₂ hgPair.2 hg₂P v') fun r₂ =>
              bindEx (evalProofObs fuel vmFuel p' hp' hp'P r₂.val obs' false w) fun wMid =>
                bindEx (evalNorm fuel vmFuel g₁ hgPair.1 hg₁P v') fun r₁ =>
                  let eqMid := reCongL (reOfRawProof q' inv.2.2.2.2.2 hq'P) v'.wfSyn rfl hX'P v'.pureSyn
                  let eq₁₂ := reTrans (reSym r₁.eq) (reTrans eqMid r₂.eq)
                  transportObsPt fuel vmFuel hfPair.1 hf₁P r₁.val r₂.val eq₁₂ plan₁₂ obs' false wMid
      | .ass _ _ _ _ _ _ _ => .ok w
      | .leftId _ _ _ => .ok w
      | .rightId _ _ _ => .ok w
      | .term _ _ _ =>
        let inv := wfProof_term_inv hp
        False.elim (omegaObs_top_absurd (inv.2 ▸ obs))
      | .pi1Pi2 X' Y' S' f' g' =>
        let inv := wfProof_pi1Pi2_inv hp
        let vFib : NormVal (.fib X' Y' S' f' g') vSyn := inv.1 ▸ v
        let cont : OmegaObs S' → Except ReadbackError OmegaWit :=
          match vFib with
          | .fib _ _ _ _ _ _ _ _ _ _ _ _ _ compat =>
            match compat with
            | .none => fun _ => .error (.unsupportedMorph "pi1Pi2: fiber has no compatibility proof")
            | .proof _ _ _ _ _ _ hq hqP vz _ _ => fun obs' =>
              evalProofObs fuel vmFuel _ hq hqP vz obs' dir w
            | .obs plan => fun obs' =>
              evalObsEq fuel vmFuel plan obs' dir w
        cont (inv.2.1 ▸ obs)
      | .fib1 _ _ _ _ _ _ _ _ _ => .ok w
      | .fib2 _ _ _ _ _ _ _ _ _ => .ok w
      | .fibUnique X' Y' S' Z' f' g' _ _ p₁' p₂' =>
        let inv := wfProof_fibUnique_inv hp
        let hp₂'P := bool_and_right' hpP
        let hp₁'P := bool_and_right' (bool_and_left' hpP)
        let v' : NormVal Z' vSyn := inv.1 ▸ v
        let obs' : OmegaObs (.fib X' Y' S' f' g') := inv.2.1 ▸ obs
        match obs' with
        | .pi1 _ _ _ _ _ _ _ k =>
          evalProofObs fuel vmFuel p₁' inv.2.2.2.2.2.2.2.2.1 hp₁'P v' k dir w
        | .pi2 _ _ _ _ _ _ _ k =>
          evalProofObs fuel vmFuel p₂' inv.2.2.2.2.2.2.2.2.2 hp₂'P v' k dir w
      | .curryEval X' Y' Z' f' _ =>
        let inv := wfProof_curryEval_inv hp
        let hf' : WfMor f' (rawProd Z' X') Y' := inv.2.2.2.2.2
        let h1 := bool_and_left' hpP
        let hf'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hZ'P := bool_and_right' h2
        let hX'P := bool_and_left' (bool_and_left' h2)
        let hX' := inv.2.2.1
        let hZ' := inv.2.2.2.2.1
        let v' : NormVal (rawProd Z' X') vSyn := inv.1 ▸ v
        let obs' : OmegaObs Y' := inv.2.1 ▸ obs
        match v' with
        | .fib _ _ _ _ _ _ _ hSynWf hSynP v₁ v₂ p₁ p₂ _ =>
          let vPair := mkProdPairVal hZ' hX' hZ'P hX'P v₁ v₂
          let q₁ := reTrans p₁ (reSym (rePair1 v₁.wfSyn v₂.wfSyn rfl hZ'P hX'P v₁.pureSyn v₂.pureSyn))
          let q₂ := reTrans p₂ (reSym (rePair2 v₁.wfSyn v₂.wfSyn rfl hZ'P hX'P v₁.pureSyn v₂.pureSyn))
          let eqToPair := rePairUnique .top Z' X' hZ'P hX'P rfl hSynWf vPair.wfSyn hSynP vPair.pureSyn q₁ q₂
          transportObsPt fuel vmFuel hf' hf'P v' vPair eqToPair (.id _) obs' (!dir) w
      | .curryUnique X' Y' Z' _ _ _ p' =>
        let inv := wfProof_curryUnique_inv hp
        let hp'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let h2 := bool_and_left' h1
        let h3 := bool_and_left' h2
        let h4 := bool_and_left' h3
        let hZ'P := bool_and_right' h4
        let h5 := bool_and_left' h4
        let hX'P := bool_and_left' h5
        let hX' := inv.2.2.2.2.1
        let hZ' := inv.2.2.2.2.2.2.1
        let hp' := inv.2.2.2.2.2.2.2.2.2.2
        let v' : NormVal Z' vSyn := inv.1 ▸ v
        let obs' : OmegaObs (.exp Y' X') := inv.2.1 ▸ obs
        match obs' with
        | .app _ _ _ _ va k =>
          let vPair := mkProdPairVal hZ' hX' hZ'P hX'P v' va
          evalProofObs fuel vmFuel p' hp' hp'P vPair k dir w
      | .recZ _ _ _ => .ok w
      | .recS _ _ _ => .ok w
      | .recUnique X' z' s' f' pz' ps' =>
        let inv := wfProof_recUnique_inv hp
        let hz' : WfMor z' .top X' := inv.2.2.2.2.1
        let hs' : WfMor s' X' X' := inv.2.2.2.2.2.1
        let hf' : WfMor f' .nat X' := inv.2.2.2.2.2.2.1
        let hpz' : WfProof pz' .top X' (.comp .top .nat X' f' .zero) z' := inv.2.2.2.2.2.2.2.1
        let hps' : WfProof ps' .nat X' (.comp .nat .nat X' f' .suc) (.comp .nat X' X' s' f') :=
          inv.2.2.2.2.2.2.2.2
        let hps'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hpz'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hf'P := bool_and_right' h2
        let h3 := bool_and_left' h2
        let hs'P := bool_and_right' h3
        let h4 := bool_and_left' h3
        let hz'P := bool_and_right' h4
        let hX'P := bool_and_left' h4
        let vNat : NormVal .nat vSyn := inv.1 ▸ v
        let obs' : OmegaObs X' := inv.2.1 ▸ obs
        match vNat with
        | .nat 0 => evalProofObs fuel vmFuel pz' hpz' hpz'P .top obs' dir w
        | .nat (k + 1) =>
          let hk := rawNumeral_wf k
          let hkP := rawNumeral_isPure k
          let hRec : WfMor (.natRec X' z' s') .nat X' := .natRec hz' hs'
          let hRecP := bool_and_intro' (bool_and_intro' hX'P hz'P) hs'P
          let recRaw : WfProof (.recUnique X' z' s' f' pz' ps') .nat X' f' (.natRec X' z' s') :=
            .recUnique hz' hs' hf' hpz' hps'
          let recRawP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
            hX'P hz'P) hs'P) hf'P) hpz'P) hps'P
          let recStep := reCongL (reOfRawProof (.recUnique X' z' s' f' pz' ps') recRaw recRawP) hk rfl rfl hkP
          let planFR : ObsEq X' := .raw recRaw recRawP (.nat k)
          match dir with
          | true =>
            bindEx (evalProofObs fuel vmFuel ps' hps' hps'P (.nat k) obs' true w) fun w1 =>
              bindEx (evalNorm fuel vmFuel f' hf' hf'P (.nat k)) fun rF =>
                bindEx (evalNorm fuel vmFuel (.natRec X' z' s') hRec hRecP (.nat k)) fun rR =>
                  let eqFR := reTrans (reSym rF.eq) (reTrans recStep rR.eq)
                  transportObsPt fuel vmFuel hs' hs'P rF.val rR.val eqFR planFR obs' true w1
          | false =>
            bindEx (evalNorm fuel vmFuel f' hf' hf'P (.nat k)) fun rF =>
              bindEx (evalNorm fuel vmFuel (.natRec X' z' s') hRec hRecP (.nat k)) fun rR =>
                let eqFR := reTrans (reSym rF.eq) (reTrans recStep rR.eq)
                bindEx (transportObsPt fuel vmFuel hs' hs'P rF.val rR.val eqFR planFR obs' false w) fun w1 =>
                  evalProofObs fuel vmFuel ps' hps' hps'P (.nat k) obs' false w1
      | .chiComm X' Y' g' m' =>
        let inv := wfProof_chiComm_inv hp
        let h1 := bool_and_left' hpP
        let hg'P := bool_and_right' h1
        let v' := inv.1 ▸ v
        match (inv.2.1 ▸ obs : OmegaObs .omega) with
        | .done =>
          match dir with
          | true => .ok .true
          | false =>
            bindEx (evalNorm fuel vmFuel g' inv.2.2.2.2.1 hg'P v') fun rG =>
              .ok (.chi X' Y' g' m' rG.wSyn vSyn v' rG.eq (.id Y'))
      | .omegaFactor X' Y' g' m' =>
        match asIdMor? g' with
        | some _ => .ok w
        | none =>
          let inv := wfProof_omegaFactor_inv hp
          let vFib : NormVal (.fib Y' .top .omega (.chi X' Y' g' m') .true) vSyn := inv.1 ▸ v
          let obs' : OmegaObs Y' := inv.2.1 ▸ obs
          match vFib with
          | .fib _ _ _ _ _ _ _ _ _ vy _ _ _ _ =>
            bindEx (extractFibOmegaWitness fuel vmFuel vFib) fun wit =>
              bindOptEx "omegaFactor: witness mismatch" (tryCastChiWitWf inv.2.2.2.2.1 vy.wfSyn wit)
                fun ⟨_, _, _, planW'⟩ =>
                  evalObsEq fuel vmFuel planW' obs' dir w
      | .chiUnique Y' f' g' u' vMor p₁' p₂' =>
        let inv := wfProof_chiUnique_inv hp
        let hp₂'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hp₁'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hv'P := bool_and_right' h2
        let h3 := bool_and_left' h2
        let hu'P := bool_and_right' h3
        let h4 := bool_and_left' h3
        let hg'P := bool_and_right' h4
        let h5 := bool_and_left' h4
        let hf'P := bool_and_right' h5
        let hY'P := bool_and_left' h5
        let vY : NormVal Y' vSyn := inv.1 ▸ v
        let hf' := inv.2.2.2.2.1
        let hg' := inv.2.2.2.2.2.1
        let hu' := inv.2.2.2.2.2.2.1
        let hvMor := inv.2.2.2.2.2.2.2.1
        let hp₁' := inv.2.2.2.2.2.2.2.2.1
        let hp₂' := inv.2.2.2.2.2.2.2.2.2
        match (inv.2.1 ▸ obs : OmegaObs .omega) with
        | .done =>
          match dir with
          | true =>
            bindEx (evalNorm fuel vmFuel f' hf' hf'P vY) fun rf =>
              bindOptEx "chiUnique: forward witness mismatch" (omegaWitToTrueEq rf.eq w) fun qTrue =>
                let fibMor := RawMor.fib Y' .top .omega .top f' .true vSyn (.id .top) qTrue.raw
                let hFibMor : WfMor fibMor .top (.fib Y' .top .omega f' .true) :=
                  .fib hf' .true vY.wfSyn (.id .top) qTrue.hWf
                let hFibFP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY'P rfl) rfl) hf'P) rfl
                let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                  (bool_and_intro' (bool_and_intro' (bool_and_intro' hY'P rfl) rfl) rfl) hf'P) rfl) vY.pureSyn) rfl) qTrue.hPure
                let p1Fib := reFib1 hf' .true vY.wfSyn (.id .top) hY'P rfl rfl rfl hf'P rfl vY.pureSyn rfl qTrue
                let p2Fib := reFib2 hf' .true vY.wfSyn (.id .top) hY'P rfl rfl rfl hf'P rfl vY.pureSyn rfl qTrue
                let rFibVal : NormVal (.fib Y' .top .omega f' .true) fibMor :=
                  .fib hf' .true hY'P rfl rfl hf'P rfl hFibMor hFibMorP vY .top p1Fib p2Fib (.obs (.constTrue w))
                bindEx (evalNorm fuel vmFuel u' hu' hu'P rFibVal) fun ru =>
                  bindEx (extractFibOmegaWitness fuel vmFuel ru.val) fun wG =>
                    match ru.val with
                    | .fib _ _ _ _ _ _ _ _ _ vy' _ q₁' _ _ =>
                      let pi1G : WfMor (.pi1 Y' .top .omega g' .true) (.fib Y' .top .omega g' .true) Y' :=
                        .pi1 hg' .true
                      let hFibGP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY'P rfl) rfl) hg'P) rfl
                      let eq₁ := reSym q₁'
                      let eq₂ := reCongR pi1G hFibGP hY'P hFibGP (reSym ru.eq)
                      let eq₃ := reSym (reAss pi1G hu' hFibMor rfl hFibFP hFibGP hY'P hFibGP hu'P hFibMorP)
                      let eq₄ := reCongL (reOfRawProof p₁' hp₁' hp₁'P) hFibMor rfl hFibFP hFibMorP
                      let eqTarget := reTrans eq₁ (reTrans eq₂ (reTrans eq₃ (reTrans eq₄ p1Fib)))
                      transportObsPt fuel vmFuel hg' hg'P vy' vY eqTarget (.raw hp₁' hp₁'P rFibVal) .done true wG
          | false =>
            bindEx (evalNorm fuel vmFuel g' hg' hg'P vY) fun rg =>
              bindOptEx "chiUnique: backward witness mismatch" (omegaWitToTrueEq rg.eq w) fun qTrue =>
                let fibMor := RawMor.fib Y' .top .omega .top g' .true vSyn (.id .top) qTrue.raw
                let hFibMor : WfMor fibMor .top (.fib Y' .top .omega g' .true) :=
                  .fib hg' .true vY.wfSyn (.id .top) qTrue.hWf
                let hFibGP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY'P rfl) rfl) hg'P) rfl
                let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                  (bool_and_intro' (bool_and_intro' (bool_and_intro' hY'P rfl) rfl) rfl) hg'P) rfl) vY.pureSyn) rfl) qTrue.hPure
                let p1Fib := reFib1 hg' .true vY.wfSyn (.id .top) hY'P rfl rfl rfl hg'P rfl vY.pureSyn rfl qTrue
                let p2Fib := reFib2 hg' .true vY.wfSyn (.id .top) hY'P rfl rfl rfl hg'P rfl vY.pureSyn rfl qTrue
                let rFibVal : NormVal (.fib Y' .top .omega g' .true) fibMor :=
                  .fib hg' .true hY'P rfl rfl hg'P rfl hFibMor hFibMorP vY .top p1Fib p2Fib (.obs (.constTrue w))
                bindEx (evalNorm fuel vmFuel vMor hvMor hv'P rFibVal) fun rv =>
                  bindEx (extractFibOmegaWitness fuel vmFuel rv.val) fun wF =>
                    match rv.val with
                    | .fib _ _ _ _ _ _ _ _ _ vy' _ q₁' _ _ =>
                      let pi1F : WfMor (.pi1 Y' .top .omega f' .true) (.fib Y' .top .omega f' .true) Y' :=
                        .pi1 hf' .true
                      let hFibFP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY'P rfl) rfl) hf'P) rfl
                      let eq₁ := reSym q₁'
                      let eq₂ := reCongR pi1F hFibFP hY'P hFibFP (reSym rv.eq)
                      let eq₃ := reSym (reAss pi1F hvMor hFibMor rfl hFibGP hFibFP hY'P hFibFP hv'P hFibMorP)
                      let eq₄ := reCongL (reOfRawProof p₂' hp₂' hp₂'P) hFibMor rfl hFibGP hFibMorP
                      let eqTarget := reTrans eq₁ (reTrans eq₂ (reTrans eq₃ (reTrans eq₄ p1Fib)))
                      transportObsPt fuel vmFuel hf' hf'P vy' vY eqTarget (.raw hp₂' hp₂'P rFibVal) .done true wF
      | .imIntro E' B' pr' =>
        let inv := wfProof_imIntro_inv hp
        let hpr'P := bool_and_right' hpP
        let v' := inv.1 ▸ v
        match (inv.2.1 ▸ obs : OmegaObs .omega) with
        | .done =>
          match dir with
          | true => .ok .true
          | false =>
            bindEx (evalNorm fuel vmFuel pr' inv.2.2.2.2 hpr'P v') fun rPr =>
              .ok (.im E' B' pr' rPr.wSyn vSyn v' rPr.eq (.id B'))
      | .imElim E' B' pr' _ h' =>
        let inv := wfProof_imElim_inv hp
        let hh'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hψ'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hpr'P := bool_and_right' h2
        let vFib : NormVal (rawImComp E' B' pr') vSyn := inv.1 ▸ v
        match (inv.2.1 ▸ obs : OmegaObs .omega) with
        | .done =>
          match dir with
          | true => .ok .true
          | false =>
            match vFib with
            | .fib _ _ _ _ _ _ _ _ _ vb _ _ _ _ =>
              bindEx (extractFibOmegaWitness fuel vmFuel vFib) fun wit =>
                bindOptEx "imElim: witness mismatch" (tryCastImWitWf inv.2.2.1 vb.wfSyn wit)
                  fun ⟨_, ve', eqPr, planPr⟩ =>
                    bindEx (evalProofObs fuel vmFuel h' inv.2.2.2.2 hh'P ve' .done false .true) fun wE =>
                      bindEx (evalNorm fuel vmFuel pr' inv.2.2.1 hpr'P ve') fun rPr =>
                        let eqB := reTrans (reSym rPr.eq) eqPr
                        transportObsPt fuel vmFuel inv.2.2.2.1 hψ'P rPr.val vb eqB planPr .done true wE
      | .imElimParam P' E' B' pr' _ h' =>
        let inv := wfProof_imElimParam_inv hp
        let hh'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hρ'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hpr'P := bool_and_right' h2
        let h3 := bool_and_left' h2
        let hB'P := bool_and_right' h3
        let h4 := bool_and_left' h3
        let hP'P := bool_and_left' h4
        let hE'P := bool_and_right' h4
        let hP' := inv.2.2.2.2.1
        let hPr' := inv.2.2.2.2.2.1
        let hE' := (wfMor_obs hPr').1
        let hΡ' := inv.2.2.2.2.2.2.1
        let hh' := inv.2.2.2.2.2.2.2
        let hPmWf := rawImParamMap_wf hP' hPr'
        let hPmP := rawImParamMap_isPure P' E' B' pr' hP'P hE'P hB'P hpr'P
        let vPair : NormVal (rawProd P' (rawImComp E' B' pr')) vSyn := inv.1 ▸ v
        match (inv.2.1 ▸ obs : OmegaObs .omega) with
        | .done =>
          match dir with
          | true => .ok .true
          | false =>
            match vPair with
            | .fib _ _ _ _ _ _ _ hSynWf hSynP vp vim pFst pSnd _ =>
              match vim with
              | .fib _ _ _ _ _ _ _ hVimWf hVimP vb _ qB _ _ =>
                bindEx (extractFibOmegaWitness fuel vmFuel vim) fun wit =>
                  bindOptEx "imElimParam: witness mismatch" (tryCastImWitWf hPr' vb.wfSyn wit)
                    fun ⟨_, ve', eqPr, planPr⟩ =>
                      let eqIm := mkImDescParamTier2Eq hE' hPr' hE'P hB'P hpr'P hVimWf hVimP ve' qB eqPr
                      let vPE := mkProdPairVal hP' hE' hP'P hE'P vp ve'
                      bindEx (evalProofObs fuel vmFuel h' hh' hh'P vPE .done false .true) fun wPE =>
                        bindEx (evalNorm fuel vmFuel (rawImParamMap P' E' B' pr') hPmWf hPmP vPE) fun rPm =>
                          let eqVSyn := mkImParamEqVSyn hP' hE' hPr' hP'P hE'P hB'P hpr'P
                            hSynWf hSynP vp ve' pFst pSnd eqIm
                          let eqArg := reTrans (reSym rPm.eq) (reSym eqVSyn)
                          let planArg : ObsEq (rawProd P' (rawImComp E' B' pr')) :=
                            .fibUnique (.id P') (.fibUnique planPr (.id .top))
                          transportObsPt fuel vmFuel hΡ' hρ'P rPm.val vPair eqArg planArg .done true wPE
      | .imDescParamBeta P' E' B' Z' pr' f' hResp' =>
        let inv := wfProof_imDescParamBeta_inv hp
        let hPr' : WfMor pr' E' B' := inv.2.2.2.2.1
        let hf' : WfMor f' (rawProd P' E') Z' := inv.2.2.2.2.2.1
        let hResp'Wf := inv.2.2.2.2.2.2
        let hResp'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hf'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let hPr'P := bool_and_right' h2
        let h3 := bool_and_left' h2
        let h4 := bool_and_left' h3
        let hB'P := bool_and_right' h4
        let h5 := bool_and_left' h4
        let hP'P := bool_and_left' h5
        let hE'P := bool_and_right' h5
        let hP' := inv.2.2.1
        let hObsPr := wfMor_obs hPr'
        let hE' := hObsPr.1
        let hB' := hObsPr.2
        let vPair : NormVal (rawProd P' E') vSyn := inv.1 ▸ v
        let obs' : OmegaObs Z' := inv.2.1 ▸ obs
        match vPair with
        | .fib (syn₂ := v₂Syn) _ _ _ _ _ _ _ hSynWf hSynP v₁ v₂ p₁ p₂ _ =>
          let hK := WfOb.fib hE' hE' hB' hPr' hPr'
          let hKP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hE'P hE'P) hB'P) hPr'P) hPr'P
          let eqB := reRefl (.comp hPr' v₂.wfSyn) rfl hB'P
            (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hE'P) hB'P) hPr'P) v₂.pureSyn)
          let kMor := RawMor.fib E' E' B' .top pr' pr' v₂Syn v₂Syn eqB.raw
          let hkMorWf : WfMor kMor .top (.fib E' E' B' pr' pr') := .fib hPr' hPr' v₂.wfSyn v₂.wfSyn eqB.hWf
          let hkMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
            (bool_and_intro' (bool_and_intro' (bool_and_intro' hE'P hE'P) hB'P) rfl) hPr'P) hPr'P) v₂.pureSyn) v₂.pureSyn) eqB.hPure
          let p1K := reFib1 hPr' hPr' v₂.wfSyn v₂.wfSyn hE'P hE'P hB'P rfl hPr'P hPr'P v₂.pureSyn v₂.pureSyn eqB
          let p2K := reFib2 hPr' hPr' v₂.wfSyn v₂.wfSyn hE'P hE'P hB'P rfl hPr'P hPr'P v₂.pureSyn v₂.pureSyn eqB
          let kVal : NormVal (.fib E' E' B' pr' pr') kMor :=
            .fib hPr' hPr' hE'P hE'P hB'P hPr'P hPr'P hkMorWf hkMorP v₂ v₂ p1K p2K (.obs (.id B'))
          let vPK := mkProdPairVal hP' hK hP'P hKP v₁ kVal
          let vCan := mkProdPairVal hP' hE' hP'P hE'P v₁ v₂
          let q₁ := reTrans p₁ (reSym (rePair1 v₁.wfSyn v₂.wfSyn rfl hP'P hE'P v₁.pureSyn v₂.pureSyn))
          let q₂ := reTrans p₂ (reSym (rePair2 v₁.wfSyn v₂.wfSyn rfl hP'P hE'P v₁.pureSyn v₂.pureSyn))
          let eqToPair := rePairUnique .top P' E' hP'P hE'P rfl hSynWf vCan.wfSyn hSynP vCan.pureSyn q₁ q₂
          match dir with
          | true =>
            bindEx (evalProofObs fuel vmFuel hResp' hResp'Wf hResp'P vPK obs' true w) fun wMid =>
              transportObsPt fuel vmFuel hf' hf'P vPair vCan eqToPair (.id _) obs' false wMid
          | false =>
            bindEx (transportObsPt fuel vmFuel hf' hf'P vPair vCan eqToPair (.id _) obs' true w) fun wMid =>
              evalProofObs fuel vmFuel hResp' hResp'Wf hResp'P vPK obs' false wMid
      | .diagElim Γ' X' _ t' u' h' =>
        let inv := wfProof_diagElim_inv hp
        let hX' := inv.2.2.2.2.2.1
        let ht' : WfMor t' Γ' X' := inv.2.2.2.2.2.2.2.1
        let hu' : WfMor u' Γ' X' := inv.2.2.2.2.2.2.2.2.1
        let hh'P := bool_and_right' hpP
        let h1 := bool_and_left' hpP
        let hu'P := bool_and_right' h1
        let h2 := bool_and_left' h1
        let ht'P := bool_and_right' h2
        let h3 := bool_and_left' h2
        let hX'P := bool_and_right' (bool_and_left' h3)
        let v' : NormVal Γ' vSyn := inv.1 ▸ v
        let obs' : OmegaObs X' := inv.2.1 ▸ obs
        let hh' := inv.2.2.2.2.2.2.2.2.2
        bindEx (evalProofObs fuel vmFuel h' hh' hh'P v' .done false .true) fun wit =>
          bindEx (evalNorm fuel vmFuel t' ht' ht'P v') fun rt =>
            bindEx (evalNorm fuel vmFuel u' hu' hu'P v') fun ru =>
              bindOptEx "diagElim: diagonal witness mismatch"
                (tryCastChiWitWf (rawDiag_wf hX') (rawPair_wf rt.val.wfSyn ru.val.wfSyn) wit)
                fun ⟨_, _, _, planDiag'⟩ =>
                  let pi1P : ObsEq X' := .pi1 (.bang hX') (.bang hX') hX'P hX'P rfl hX'P hX'P planDiag'
                  let pi2P : ObsEq X' := .pi2 (.bang hX') (.bang hX') hX'P hX'P rfl hX'P hX'P planDiag'
                  evalObsEq fuel vmFuel (.trans (.sym pi1P) pi2P) obs' dir w
      | .acNat _ _ _ _ => Bool.noConfusion hpP

  def transportObsPt (fuel vmFuel : Nat)
      {Y Z : RawOb} {f y₁Syn y₂Syn : RawMor}
      (hf : WfMor f Y Z) (hfP : f.isPure = true)
      (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
      (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y)
      (obs : OmegaObs Z) (dir : Bool) (w : OmegaWit) :
      Except ReadbackError OmegaWit :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match f with
        | .id _ =>
          let inv := wfMor_id_inv hf
          evalObsEq fuel vmFuel (inv.1 ▸ plan) (inv.2.1 ▸ obs) dir w
        | .comp Y' _ _ _ f₂ =>
          let inv := wfMor_comp_inv hf
          let h1 := bool_and_left' hfP
          let hf₁P := bool_and_right' h1
          let hf₂P := bool_and_right' hfP
          let h2 := bool_and_left' h1
          let hY'P := bool_and_left' (bool_and_left' h2)
          let hZ'P := bool_and_right' (bool_and_left' h2)
          let v₁' : NormVal Y' y₁Syn := inv.1 ▸ v₁
          let v₂' : NormVal Y' y₂Syn := inv.1 ▸ v₂
          let eq' : RawEq .top Y' y₁Syn y₂Syn := inv.1 ▸ eq
          bindEx (evalNorm fuel vmFuel f₂ inv.2.2.2 hf₂P v₁') fun r₁ =>
            bindEx (evalNorm fuel vmFuel f₂ inv.2.2.2 hf₂P v₂') fun r₂ =>
              let eqMid := reCongR inv.2.2.2 hY'P hZ'P hf₂P eq'
              let eqM := reTrans (reSym r₁.eq) (reTrans eqMid r₂.eq)
              let planM := .cong inv.2.2.2 hf₂P v₁' v₂' eq' (inv.1 ▸ plan)
              transportObsPt fuel vmFuel inv.2.2.1 hf₁P r₁.val r₂.val eqM planM (inv.2.1 ▸ obs) dir w
        | .bang _ => False.elim (omegaObs_top_absurd ((wfMor_bang_inv hf).2.1 ▸ obs))
        | .pi1 X₀ Y₀ S₀ f₀ g₀ =>
          let inv := wfMor_pi1_inv hf
          let h1 := bool_and_left' hfP
          let h2 := bool_and_left' h1
          let h3 := bool_and_left' h2
          let hX₀P := bool_and_left' h3
          let hY₀P := bool_and_right' h3
          let hS₀P := bool_and_right' h2
          let hf₀P := bool_and_right' h1
          let hg₀P := bool_and_right' hfP
          let obs' : OmegaObs (.fib X₀ Y₀ S₀ f₀ g₀) :=
            .pi1 inv.2.2.1 inv.2.2.2 hX₀P hY₀P hS₀P hf₀P hg₀P (inv.2.1 ▸ obs)
          evalObsEq fuel vmFuel (inv.1 ▸ plan) obs' dir w
        | .pi2 X₀ Y₀ S₀ f₀ g₀ =>
          let inv := wfMor_pi2_inv hf
          let h1 := bool_and_left' hfP
          let h2 := bool_and_left' h1
          let h3 := bool_and_left' h2
          let hX₀P := bool_and_left' h3
          let hY₀P := bool_and_right' h3
          let hS₀P := bool_and_right' h2
          let hf₀P := bool_and_right' h1
          let hg₀P := bool_and_right' hfP
          let obs' : OmegaObs (.fib X₀ Y₀ S₀ f₀ g₀) :=
            .pi2 inv.2.2.1 inv.2.2.2 hX₀P hY₀P hS₀P hf₀P hg₀P (inv.2.1 ▸ obs)
          evalObsEq fuel vmFuel (inv.1 ▸ plan) obs' dir w
        | .fib X₀ Y₀ S₀ Z₀ f₀ g₀ _ _ _ =>
          let inv := wfMor_fib_inv hf
          let h1 := bool_and_left' hfP
          let hw₀P := bool_and_right' h1
          let h2 := bool_and_left' h1
          let hu₀P := bool_and_right' h2
          let v₁' : NormVal Z₀ y₁Syn := inv.1 ▸ v₁
          let v₂' : NormVal Z₀ y₂Syn := inv.1 ▸ v₂
          let eq' : RawEq .top Z₀ y₁Syn y₂Syn := inv.1 ▸ eq
          let plan' : ObsEq Z₀ := inv.1 ▸ plan
          let obs' : OmegaObs (.fib X₀ Y₀ S₀ f₀ g₀) := inv.2.1 ▸ obs
          match obs' with
          | .pi1 _ _ _ _ _ _ _ k =>
            transportObsPt fuel vmFuel inv.2.2.2.2.1 hu₀P v₁' v₂' eq' plan' k dir w
          | .pi2 _ _ _ _ _ _ _ k =>
            transportObsPt fuel vmFuel inv.2.2.2.2.2.1 hw₀P v₁' v₂' eq' plan' k dir w
        | .eval X₀ Y₀ =>
          let inv := wfMor_eval_inv hf
          let hXP := bool_and_left' hfP
          let hYP := bool_and_right' hfP
          let hExpP := bool_and_intro' hYP hXP
          let hProdP := rawProd_isPure (.exp Y₀ X₀) X₀ hExpP hXP
          let v₁' : NormVal (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) y₁Syn := inv.1 ▸ v₁
          let v₂' : NormVal (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) y₂Syn := inv.1 ▸ v₂
          let eq' : RawEq .top (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) y₁Syn y₂Syn := inv.1 ▸ eq
          let plan' : ObsEq (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) := inv.1 ▸ plan
          let obsY : OmegaObs Y₀ := inv.2.1 ▸ obs
          match v₁', v₂' with
          | .fib _ _ _ _ _ _ _ _ _ _ va₁ _ p₁₂ _,
            .fib _ _ _ _ _ _ _ _ _ vf₂ va₂ _ p₂₂ _ =>
            let hPi2 : WfMor (.pi2 (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀))
                (rawProd (.exp Y₀ X₀) X₀) X₀ :=
              .pi2 (.bang (.exp inv.2.2.2 inv.2.2.1)) (.bang inv.2.2.1)
            let eqA := reTrans (reSym p₁₂) (reTrans (reCongR hPi2 hProdP hXP hProdP eq') p₂₂)
            let obsApp : OmegaObs (.exp Y₀ X₀) := OmegaObs.app inv.2.2.1 inv.2.2.2 hXP hYP va₁ obsY
            let obsPi1App : OmegaObs (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) :=
              OmegaObs.pi1 (.bang (.exp inv.2.2.2 inv.2.2.1)) (.bang inv.2.2.1) hExpP hXP rfl hExpP hXP obsApp
            let stepFn (d : Bool) (wIn : OmegaWit) : Except ReadbackError OmegaWit :=
              evalObsEq fuel vmFuel plan' obsPi1App d wIn
            let stepArg (d : Bool) (wIn : OmegaWit) : Except ReadbackError OmegaWit :=
              match vf₂ with
              | @NormVal.exp _ _ envOb₂ _ _ _ hEnv₂ _ _ hPEnv₂ envVal₂ body₂ hWfBody₂ hPureBody₂ =>
                let eqPair₂ := rePairCong .top envOb₂ X₀ rfl hPEnv₂ hXP
                  (reRefl envVal₂.wfSyn rfl hPEnv₂ envVal₂.pureSyn) eqA
                let planA : ObsEq X₀ :=
                  .pi2 (.bang (.exp inv.2.2.2 inv.2.2.1)) (.bang inv.2.2.1) hExpP hXP rfl hExpP hXP plan'
                let planPair₂ : ObsEq (rawProd envOb₂ X₀) := .fibUnique (.id envOb₂) planA
                let vPair₁ := mkProdPairVal hEnv₂ inv.2.2.1 hPEnv₂ hXP envVal₂ va₁
                let vPair₂ := mkProdPairVal hEnv₂ inv.2.2.1 hPEnv₂ hXP envVal₂ va₂
                transportObsPt fuel vmFuel hWfBody₂ hPureBody₂ vPair₁ vPair₂ eqPair₂ planPair₂ obsY d wIn
            match dir with
            | true => bindEx (stepFn true w) (stepArg true)
            | false => bindEx (stepArg false w) (stepFn false)
        | .curry X₀ Y₀ Z₀ _ =>
          let inv := wfMor_curry_inv hf
          let hBodyP := bool_and_right' hfP
          let h1 := bool_and_left' hfP
          let hZ₀P := bool_and_right' h1
          let hX₀P := bool_and_left' (bool_and_left' h1)
          let v₁' : NormVal Z₀ y₁Syn := inv.1 ▸ v₁
          let v₂' : NormVal Z₀ y₂Syn := inv.1 ▸ v₂
          let eq' : RawEq .top Z₀ y₁Syn y₂Syn := inv.1 ▸ eq
          let planPair := ObsEq.fibUnique (inv.1 ▸ plan) (.id X₀)
          let obs' : OmegaObs (.exp Y₀ X₀) := inv.2.1 ▸ obs
          match obs' with
          | .app _ _ _ _ va k =>
            let vPair₁ := mkProdPairVal inv.2.2.2.2.1 inv.2.2.1 hZ₀P hX₀P v₁' va
            let vPair₂ := mkProdPairVal inv.2.2.2.2.1 inv.2.2.1 hZ₀P hX₀P v₂' va
            let eqPair := rePairCong .top Z₀ X₀ rfl hZ₀P hX₀P eq' (reRefl va.wfSyn rfl hX₀P va.pureSyn)
            transportObsPt fuel vmFuel inv.2.2.2.2.2 hBodyP vPair₁ vPair₂ eqPair planPair k dir w
        | .zero => False.elim (omegaObs_nat_absurd ((wfMor_zero_inv hf).2 ▸ obs))
        | .suc => False.elim (omegaObs_nat_absurd ((wfMor_suc_inv hf).2 ▸ obs))
        | .natRec _ _ _ =>
          let inv := wfMor_natRec_inv hf
          let v₁' : NormVal .nat y₁Syn := inv.1 ▸ v₁
          let v₂' : NormVal .nat y₂Syn := inv.1 ▸ v₂
          match v₁', v₂' with
          | .nat n₁, .nat n₂ =>
            match Nat.decEq n₁ n₂ with
            | isTrue _ => .ok w
            | isFalse _ => .error (.proofCheckFailed "transportObsPt: natRec distinct numerals")
        | .true =>
          match (wfMor_true_inv hf).2 ▸ obs with
          | .done => .ok w
        | .chi A₀ B₀ g₀ mono₀ =>
          let inv := wfMor_chi_inv hf
          let hYEq : Y = B₀ := inv.1
          let eqB : RawEq .top B₀ y₁Syn y₂Syn := hYEq ▸ eq
          let planB : ObsEq B₀ := hYEq ▸ plan
          match (inv.2.1 ▸ obs : OmegaObs .omega) with
          | .done =>
            match w with
            | .true => .ok .true
            | .im .. => .error (.proofCheckFailed "transportObsPt.chi: unexpected .im witness")
            | .chi .. =>
              match dir with
              | true =>
                bindOptEx "transportObsPt.chi: forward witness mismatch"
                  (tryCastChiWitWf inv.2.2.1 eqB.hLhsWf w) fun ⟨xSyn, vx', eqW'', planW''⟩ =>
                    .ok (.chi A₀ B₀ g₀ mono₀ y₂Syn xSyn vx' (reTrans eqW'' eqB) (.trans planW'' planB))
              | false =>
                bindOptEx "transportObsPt.chi: backward witness mismatch"
                  (tryCastChiWitWf inv.2.2.1 eqB.hRhsWf w) fun ⟨xSyn, vx', eqW'', planW''⟩ =>
                    .ok (.chi A₀ B₀ g₀ mono₀ y₁Syn xSyn vx' (reTrans eqW'' (reSym eqB)) (.trans planW'' (.sym planB)))
        | .im E₀ B₀ pr₀ =>
          let inv := wfMor_im_inv hf
          let hYEq : Y = B₀ := inv.1
          let eqB : RawEq .top B₀ y₁Syn y₂Syn := hYEq ▸ eq
          let planB : ObsEq B₀ := hYEq ▸ plan
          match (inv.2.1 ▸ obs : OmegaObs .omega) with
          | .done =>
            match w with
            | .true => .ok .true
            | .chi .. => .error (.proofCheckFailed "transportObsPt.im: unexpected .chi witness")
            | .im .. =>
              match dir with
              | true =>
                bindOptEx "transportObsPt.im: forward witness mismatch"
                  (tryCastImWitWf inv.2.2 eqB.hLhsWf w) fun ⟨eSyn, ve', eqW'', planW''⟩ =>
                    .ok (.im E₀ B₀ pr₀ y₂Syn eSyn ve' (reTrans eqW'' eqB) (.trans planW'' planB))
              | false =>
                bindOptEx "transportObsPt.im: backward witness mismatch"
                  (tryCastImWitWf inv.2.2 eqB.hRhsWf w) fun ⟨eSyn, ve', eqW'', planW''⟩ =>
                    .ok (.im E₀ B₀ pr₀ y₁Syn eSyn ve' (reTrans eqW'' (reSym eqB)) (.trans planW'' (.sym planB)))
        | .omega X₀ Y₀ g₀ mono₀ =>
          match asIdMor? g₀ with
          | some ⟨_, ⟨hId⟩⟩ =>
            let inv := wfMor_omega_inv hf
            let hg₀ := inv.2.2.1
            let hm₀ := inv.2.2.2
            let hm₀P := bool_and_right' hfP
            let h1 := bool_and_left' hfP
            let hg₀P := bool_and_right' h1
            let h2 := bool_and_left' h1
            let hY₀P := bool_and_right' h2
            let hX₀P := bool_and_left' h2
            let hChiP := bool_and_intro' (bool_and_intro' (bool_and_intro' hX₀P hY₀P) hg₀P) hm₀P
            let idInv := wfMor_id_inv (hId ▸ hg₀)
            let obsX : OmegaObs X₀ := inv.2.1 ▸ obs
            let hXY : X₀ = Y₀ := idInv.1.trans idInv.2.1.symm
            let obsY : OmegaObs Y₀ := hXY ▸ obsX
            let obsPi1 : OmegaObs (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) :=
              .pi1 (.chi hg₀ hm₀) .true hY₀P rfl rfl hChiP rfl obsY
            evalObsEq fuel vmFuel (inv.1 ▸ plan) obsPi1 dir w
          | none =>
            let inv := wfMor_omega_inv hf
            let hg₀ := inv.2.2.1
            let hm₀ := inv.2.2.2
            let hm₀P := bool_and_right' hfP
            let h1 := bool_and_left' hfP
            let hg₀P := bool_and_right' h1
            let h2 := bool_and_left' h1
            let hY₀P := bool_and_right' h2
            let hX₀P := bool_and_left' h2
            let hChiP := bool_and_intro' (bool_and_intro' (bool_and_intro' hX₀P hY₀P) hg₀P) hm₀P
            let v₁' : NormVal (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) y₁Syn := inv.1 ▸ v₁
            let v₂' : NormVal (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) y₂Syn := inv.1 ▸ v₂
            let eq' : RawEq .top (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) y₁Syn y₂Syn := inv.1 ▸ eq
            let obsX : OmegaObs X₀ := inv.2.1 ▸ obs
            match v₁', v₂' with
            | .fib _ _ _ _ _ _ _ _ _ vy₁ _ p₁₁ _ _,
              .fib _ _ _ _ _ _ _ _ _ vy₂ _ p₂₁ _ _ =>
              bindEx (extractFibOmegaWitness fuel vmFuel v₁') fun wit₁ =>
                bindEx (extractFibOmegaWitness fuel vmFuel v₂') fun wit₂ =>
                  bindOptEx "transportObsPt.omega: lhs witness mismatch"
                    (tryCastChiWitWf hg₀ vy₁.wfSyn wit₁) fun ⟨vx₁Syn, vx₁', eqGx₁, planGx₁⟩ =>
                      bindOptEx "transportObsPt.omega: rhs witness mismatch"
                        (tryCastChiWitWf hg₀ vy₂.wfSyn wit₂) fun ⟨vx₂Syn, vx₂', eqGx₂, planGx₂⟩ =>
                          let pi1Om : WfMor (.pi1 Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true)
                              (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) Y₀ :=
                            .pi1 (.chi hg₀ hm₀) .true
                          let hSrcP := v₁'.pureOb
                          let stepA := reTrans eqGx₁ (reTrans (reSym p₁₁) (reCongR pi1Om hSrcP hY₀P hSrcP eq'))
                          let eqGxBoth := reTrans stepA (reTrans p₂₁ (reSym eqGx₂))
                          let uMor := RawMor.fib X₀ X₀ Y₀ .top g₀ g₀ vx₁Syn vx₂Syn eqGxBoth.raw
                          let huMor : WfMor uMor .top (.fib X₀ X₀ Y₀ g₀ g₀) :=
                            .fib hg₀ hg₀ vx₁'.wfSyn vx₂'.wfSyn eqGxBoth.hWf
                          let huMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                            (bool_and_intro' (bool_and_intro' (bool_and_intro' hX₀P hX₀P) hY₀P) rfl) hg₀P) hg₀P)
                            vx₁'.pureSyn) vx₂'.pureSyn) eqGxBoth.hPure
                          let p1U := reFib1 hg₀ hg₀ vx₁'.wfSyn vx₂'.wfSyn hX₀P hX₀P hY₀P rfl hg₀P hg₀P
                            vx₁'.pureSyn vx₂'.pureSyn eqGxBoth
                          let p2U := reFib2 hg₀ hg₀ vx₁'.wfSyn vx₂'.wfSyn hX₀P hX₀P hY₀P rfl hg₀P hg₀P
                            vx₁'.pureSyn vx₂'.pureSyn eqGxBoth
                          let planGxBoth : ObsEq Y₀ :=
                            .trans planGx₁ (.trans (.pi1 (.chi hg₀ hm₀) .true hY₀P rfl rfl hChiP rfl (inv.1 ▸ plan)) (.sym planGx₂))
                          let uVal : NormVal (.fib X₀ X₀ Y₀ g₀ g₀) uMor :=
                            .fib hg₀ hg₀ hX₀P hX₀P hY₀P hg₀P hg₀P huMor huMorP vx₁' vx₂' p1U p2U (.obs planGxBoth)
                          evalProofObs fuel vmFuel mono₀ hm₀ hm₀P uVal obsX dir w
        | .imDescParam P' E' B' Z' pr' body hResp =>
          let inv := wfMor_imDescParam_inv hf
          let hRespP := bool_and_right' hfP
          let h1 := bool_and_left' hfP
          let hBodyP := bool_and_right' h1
          let h2 := bool_and_left' h1
          let hPrP := bool_and_right' h2
          let h4 := bool_and_left' (bool_and_left' h2)
          let hB'P := bool_and_right' h4
          let h5 := bool_and_left' h4
          let hP'P := bool_and_left' h5
          let hE'P := bool_and_right' h5
          let hP' := inv.2.2.1
          let hPr' := inv.2.2.2.2.1
          let hObsPr := wfMor_obs hPr'
          let hE' := hObsPr.1
          let hB' := hObsPr.2
          let hBody : WfMor body (rawProd P' E') Z' := inv.2.2.2.2.2.1
          let hRespWf := inv.2.2.2.2.2.2
          let v₁' : NormVal (rawProd P' (rawImComp E' B' pr')) y₁Syn := inv.1 ▸ v₁
          let v₂' : NormVal (rawProd P' (rawImComp E' B' pr')) y₂Syn := inv.1 ▸ v₂
          let eq' : RawEq .top (rawProd P' (rawImComp E' B' pr')) y₁Syn y₂Syn := inv.1 ▸ eq
          let plan' : ObsEq (rawProd P' (rawImComp E' B' pr')) := inv.1 ▸ plan
          let obsZ : OmegaObs Z' := inv.2.1 ▸ obs
          match v₁', v₂' with
          | .fib _ _ _ _ _ _ _ _ _ vp₁ vim₁ pFst₁ pSnd₁ _,
            .fib _ _ _ _ _ _ _ _ _ vp₂ vim₂ pFst₂ pSnd₂ _ =>
            match vim₁, vim₂ with
            | .fib _ _ _ _ _ _ _ _ _ vb₁ _ qB₁ _ _,
              .fib _ _ _ _ _ _ _ _ _ vb₂ _ qB₂ _ _ =>
              bindEx (extractFibOmegaWitness fuel vmFuel vim₁) fun wit₁ =>
                bindEx (extractFibOmegaWitness fuel vmFuel vim₂) fun wit₂ =>
                  bindOptEx "transportObsPt.imDescParam: lhs witness mismatch"
                    (tryCastImWitWf hPr' vb₁.wfSyn wit₁) fun ⟨e₁Syn, ve₁', eqPr₁, planPr₁⟩ =>
                      bindOptEx "transportObsPt.imDescParam: rhs witness mismatch"
                        (tryCastImWitWf hPr' vb₂.wfSyn wit₂) fun ⟨e₂Syn, ve₂', eqPr₂, planPr₂⟩ =>
                          let hI' := rawImComp_wf hPr'
                          let hIm'P := bool_and_intro' (bool_and_intro' hE'P hB'P) hPrP
                          let hIP' := rawImComp_isPure E' B' pr' hE'P hB'P hPrP
                          let hPIP' := rawProd_isPure P' (rawImComp E' B' pr') hP'P hIP'
                          let pi1PI : WfMor (.pi1 P' (rawImComp E' B' pr') .top (.bang P') (.bang (rawImComp E' B' pr')))
                              (rawProd P' (rawImComp E' B' pr')) P' :=
                            .pi1 (.bang hP') (.bang hI')
                          let pi2PI : WfMor (.pi2 P' (rawImComp E' B' pr') .top (.bang P') (.bang (rawImComp E' B' pr')))
                              (rawProd P' (rawImComp E' B' pr')) (rawImComp E' B' pr') :=
                            .pi2 (.bang hP') (.bang hI')
                          let pi1Im : WfMor (.pi1 B' .top .omega (.im E' B' pr') .true) (rawImComp E' B' pr') B' :=
                            .pi1 (.im hPr') .true
                          let eqP := reTrans (reSym pFst₁) (reTrans (reCongR pi1PI hPIP' hP'P hPIP' eq') pFst₂)
                          let eqVim := reTrans (reSym pSnd₁) (reTrans (reCongR pi2PI hPIP' hIP' hPIP' eq') pSnd₂)
                          let eqB := reTrans eqPr₁ (reTrans (reSym qB₁) (reTrans (reCongR pi1Im hIP' hB'P hIP' eqVim) (reTrans qB₂ (reSym eqPr₂))))
                          let hK := WfOb.fib hE' hE' hB' hPr' hPr'
                          let hKP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hE'P hE'P) hB'P) hPrP) hPrP
                          let kMor := RawMor.fib E' E' B' .top pr' pr' e₁Syn e₂Syn eqB.raw
                          let hkMorWf : WfMor kMor .top (.fib E' E' B' pr' pr') := .fib hPr' hPr' ve₁'.wfSyn ve₂'.wfSyn eqB.hWf
                          let hkMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                            (bool_and_intro' (bool_and_intro' (bool_and_intro' hE'P hE'P) hB'P) rfl) hPrP) hPrP) ve₁'.pureSyn) ve₂'.pureSyn) eqB.hPure
                          let p1K := reFib1 hPr' hPr' ve₁'.wfSyn ve₂'.wfSyn hE'P hE'P hB'P rfl hPrP hPrP ve₁'.pureSyn ve₂'.pureSyn eqB
                          let p2K := reFib2 hPr' hPr' ve₁'.wfSyn ve₂'.wfSyn hE'P hE'P hB'P rfl hPrP hPrP ve₁'.pureSyn ve₂'.pureSyn eqB
                          let planP : ObsEq P' :=
                            .pi1 (.bang hP') (.bang hI') hP'P hIP' rfl hP'P hIP' plan'
                          let planVim : ObsEq (rawImComp E' B' pr') :=
                            .pi2 (.bang hP') (.bang hI') hP'P hIP' rfl hP'P hIP' plan'
                          let planB : ObsEq B' :=
                            .trans planPr₁ (.trans (.pi1 (.im hPr') .true hB'P rfl rfl hIm'P rfl planVim) (.sym planPr₂))
                          let kVal : NormVal (.fib E' E' B' pr' pr') kMor :=
                            .fib hPr' hPr' hE'P hE'P hB'P hPrP hPrP hkMorWf hkMorP ve₁' ve₂' p1K p2K (.obs planB)
                          let vPK := mkProdPairVal hP' hK hP'P hKP vp₁ kVal
                          let vU2 := mkProdPairVal hP' hE' hP'P hE'P vp₁ ve₂'
                          let vPE2 := mkProdPairVal hP' hE' hP'P hE'P vp₂ ve₂'
                          let eqPair2 := rePairCong .top P' E' rfl hP'P hE'P eqP (reRefl ve₂'.wfSyn rfl hE'P ve₂'.pureSyn)
                          let planPair2 : ObsEq (rawProd P' E') := .fibUnique planP (.id E')
                          match dir with
                          | true =>
                            bindEx (evalProofObs fuel vmFuel hResp hRespWf hRespP vPK obsZ true w) fun wMid =>
                              transportObsPt fuel vmFuel hBody hBodyP vU2 vPE2 eqPair2 planPair2 obsZ true wMid
                          | false =>
                            bindEx (transportObsPt fuel vmFuel hBody hBodyP vU2 vPE2 eqPair2 planPair2 obsZ false w) fun wMid =>
                              evalProofObs fuel vmFuel hResp hRespWf hRespP vPK obsZ false wMid
end

-- ============================================================
-- Section 5: Public Executable Certified Readback API (Zero Axioms)
-- ============================================================

def defaultReadbackFuel : Nat := 200000
def defaultReadbackVmFuel : Nat := 2000000

def checkPureMorAux (f : RawMor) : (v : Bool) → f.isPure = v → Option (PLift (f.isPure = true))
  | true, h => some ⟨h⟩
  | false, _ => none

def checkPureMor (f : RawMor) : Option (PLift (f.isPure = true)) :=
  checkPureMorAux f f.isPure rfl

theorem checkPureMorAux_true (f : RawMor) :
    (b : Bool) → (heq : f.isPure = b) → (hb : b = true) →
    checkPureMorAux f b heq = some ⟨heq.trans hb⟩
  | true, _, hb => by cases hb; rfl
  | false, _, h => Bool.noConfusion h

private theorem checkPureMorAux_false (f : RawMor) :
    (b : Bool) → (heq : f.isPure = b) → b = false → checkPureMorAux f b heq = none
  | false, _, _ => rfl
  | true, _, h => Bool.noConfusion h

theorem checkPureMor_true {f : RawMor} (h : f.isPure = true) :
    checkPureMor f = some ⟨h⟩ := by
  unfold checkPureMor
  exact checkPureMorAux_true f f.isPure rfl h

theorem checkPureMor_false {f : RawMor} (h : f.isPure = false) :
    checkPureMor f = none := by
  unfold checkPureMor
  exact checkPureMorAux_false f f.isPure rfl h

private theorem checkPureMorFast_eq_checkPureMor_aux {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) :
    (b : Bool) → f.isPure = b → checkPureMorFast f hf = checkPureMor f
  | false, h => (checkPureMorFast_false hf h).trans (checkPureMor_false h).symm
  | true, h => (checkPureMorFast_true hf h).trans (checkPureMor_true h).symm

theorem checkPureMorFast_eq_checkPureMor {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) :
    checkPureMorFast f hf = checkPureMor f :=
  checkPureMorFast_eq_checkPureMor_aux hf f.isPure rfl

structure CompReadback {X : Ob} (pt : Ob.top ⟶ X) where
  nf       : Ob.top ⟶ X
  hNfPure  : nf.isPure = true
  rawProof : RawProof
  proof    : pt ≅ nf
  hRaw     : proof.raw = rawProof
  hPure    : proof.isPure = true

def NatReadback.toComp {pt : Ob.top ⟶ Ob.nat} (r : NatReadback pt) : CompReadback pt :=
  ⟨Mor.numeral r.val, Mor.numeral_isPure r.val, r.rawProof, r.proof, r.hRaw, r.hPure⟩

def readbackNatPure (pt : Ob.top ⟶ Ob.nat) (hp : pt.isPure = true)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (NatReadback pt) :=
  match evalNorm fuel vmFuel (dom := .top) (cod := .nat) pt.raw pt.wf hp NormVal.top with
  | .error e => .error e
  | .ok ⟨_, val, eqRes⟩ =>
    match val with
    | .nat n =>
      let eqFull := reTrans (reSym (reRightId pt.wf rfl rfl hp)) eqRes
      let hWf : WfProof eqFull.raw Ob.top.raw Ob.nat.raw pt.raw (Mor.numeral n).raw := by
        have h := eqFull.hWf
        rw [numeral_raw n]
        exact h
      let prf := Proof.ofPureRawTyped (X := Ob.top) (Y := Ob.nat)
        (f := pt) (g := Mor.numeral n) eqFull.raw hWf eqFull.hPure
      .ok ⟨n, eqFull.raw, prf.1, prf.2.1, prf.2.2⟩

def readbackNat (pt : Ob.top ⟶ Ob.nat)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (NatReadback pt) :=
  match checkPureMorFast pt.raw pt.wf with
  | none => .error .impureTerm
  | some ⟨hp⟩ => readbackNatPure pt hp fuel vmFuel

theorem readbackNat_impure {pt : Ob.top ⟶ Ob.nat}
    (h : pt.isPure = false) (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) :
    readbackNat pt fuel vmFuel = .error .impureTerm := by
  unfold readbackNat
  rw [checkPureMorFast_false pt.wf h]

def readbackProd {X Y : Ob} (pt : Ob.top ⟶ (X ×ₜ Y))
    (rbX : (a : Ob.top ⟶ X) → Except ReadbackError (CompReadback a))
    (rbY : (b : Ob.top ⟶ Y) → Except ReadbackError (CompReadback b)) :
    Except ReadbackError (ProdReadback pt) :=
  match checkPureMorFast pt.raw pt.wf with
  | none => .error .impureTerm
  | some ⟨hp⟩ =>
    match rbX (Mor.fst ∘ pt) with
    | .error e => .error e
    | .ok rX =>
      match rbY (Mor.snd ∘ pt) with
      | .error e => .error e
      | .ok rY =>
        let q₁ := rX.proof ⟫ Proof.sym (Proof.pair1 rX.nf rY.nf)
        let q₂ := rY.proof ⟫ Proof.sym (Proof.pair2 rX.nf rY.nf)
        let pPair := Proof.pairUnique q₁ q₂
        let hPairNf := Mor.pair_isPure rX.hNfPure rY.hNfPure
        let hq₁ := Proof.trans_isPure rX.hPure (Proof.sym_isPure (Proof.pair1_isPure rX.hNfPure rY.hNfPure))
        let hq₂ := Proof.trans_isPure rY.hPure (Proof.sym_isPure (Proof.pair2_isPure rX.hNfPure rY.hNfPure))
        let hPrf := Proof.pairUnique_isPure hp hPairNf hq₁ hq₂
        .ok ⟨rX.nf, rY.nf, rX.hNfPure, rY.hNfPure, pPair.raw, pPair, rfl, hPrf⟩

def readbackNatPair (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat))
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (NatPairReadback pt) :=
  match checkPureMorFast pt.raw pt.wf with
  | none => .error .impureTerm
  | some ⟨hp⟩ =>
    match readbackNat (Mor.fst ∘ pt) fuel vmFuel with
    | .error e => .error e
    | .ok r₁ =>
      match readbackNat (Mor.snd ∘ pt) fuel vmFuel with
      | .error e => .error e
      | .ok r₂ =>
        let m := r₁.val
        let n := r₂.val
        let hm := Mor.numeral_isPure m
        let hn := Mor.numeral_isPure n
        let q₁ := r₁.proof ⟫ Proof.sym (Proof.pair1 (Mor.numeral m) (Mor.numeral n))
        let q₂ := r₂.proof ⟫ Proof.sym (Proof.pair2 (Mor.numeral m) (Mor.numeral n))
        let pPair := Proof.pairUnique q₁ q₂
        let hPrf :=
          Proof.pairUnique_isPure hp (Mor.pair_isPure hm hn)
            (Proof.trans_isPure r₁.hPure (Proof.sym_isPure (Proof.pair1_isPure hm hn)))
            (Proof.trans_isPure r₂.hPure (Proof.sym_isPure (Proof.pair2_isPure hm hn)))
        .ok ⟨m, n, pPair.raw, pPair, rfl, hPrf⟩

def runDoublingFuelAux {α : Type} (run : Nat → Except ReadbackError α) :
    Nat → Nat → Except ReadbackError α
  | 0, _ => .error .outOfFuel
  | remaining + 1, curFuel =>
    match run curFuel with
    | .ok a => .ok a
    | .error .outOfFuel => runDoublingFuelAux run remaining (curFuel * 2)
    | .error e => .error e

/-- Generic increasing/doubling-fuel driver starting at `max startFuel 1`, retrying
    only on `.error .outOfFuel` for at most `maxRounds` rounds. Any `.ok` or non-`.outOfFuel`
    error (such as `.impureTerm`) is returned immediately; exhausting `maxRounds` yields
    `.error .outOfFuel` (an explicit resource limit, distinct from nontermination). -/
def runDoublingFuel {α : Type} (run : Nat → Except ReadbackError α)
    (startFuel : Nat := 64) (maxRounds : Nat := 24) : Except ReadbackError α :=
  runDoublingFuelAux run maxRounds (Nat.max startFuel 1)

/-- Ergonomic direct certified `ℕ` readback (`vmFuel = 0`) using doubling normalizer fuel. -/
def readbackNatAuto (pt : Ob.top ⟶ Ob.nat)
    (startFuel : Nat := 64) (maxRounds : Nat := 24) : Except ReadbackError (NatReadback pt) :=
  runDoublingFuel (fun fuel => readbackNat pt fuel 0) startFuel maxRounds

/-- Ergonomic direct certified `ℕ ×ₜ ℕ` readback (`vmFuel = 0`) using doubling normalizer fuel. -/
def readbackNatPairAuto (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat))
    (startFuel : Nat := 64) (maxRounds : Nat := 24) : Except ReadbackError (NatPairReadback pt) :=
  runDoublingFuel (fun fuel => readbackNatPair pt fuel 0) startFuel maxRounds

private theorem isCoprod_nat_nat_isPure : (isCoprod Ob.nat Ob.nat).isPure = true := by
  have _ := @singleton_isPure
  have _ := @emptySet_isPure
  have _ := @or_isPure
  dsimp only [isCoprod, isLeft, isRight]
  prove_pure

private theorem compIncInl_nat_isPure : (compIncInl (X := Ob.nat) (Y := Ob.nat)).isPure = true := by
  prove_pure

private theorem compIncInr_nat_isPure : (compIncInr (X := Ob.nat) (Y := Ob.nat)).isPure = true := by
  prove_pure

private theorem coprodDom_nat_isPure :
    (((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat))).isPure = true := rfl

private theorem singleton_nat_raw_eq (n : Nat) :
    (singleton Ob.nat ∘ Mor.numeral n).raw =
      .comp .top .nat (.exp .omega .nat) (.curry .nat .omega .nat (eqOp Ob.nat).raw) (rawNumeral n) := by
  change RawMor.comp .top .nat (.exp .omega .nat) (singleton Ob.nat).raw (Mor.numeral n).raw = _
  rw [numeral_raw n]
  rfl

private theorem emptySet_nat_id_raw_eq :
    (emptySet Ob.nat ∘ Mor.id (X := Ob.top)).raw =
      .comp .top .top (.exp .omega .nat) (.curry .nat .omega .top (ff (Γ := Ob.top ×ₜ Ob.nat)).raw) (.id .top) := rfl

private def buildCoprodSigmaProof (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat))
    (n : Nat)
    {wSyn pairSyn leftSyn rightSyn : RawMor}
    (eqPt : RawEq .top (Ob.nat +ₜ Ob.nat).raw pt.raw wSyn)
    (pCompInc : RawEq .top ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)).raw
      (.comp .top (Ob.nat +ₜ Ob.nat).raw ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)).raw
        (.pi1 ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)).raw .top .omega
          (isCoprod Ob.nat Ob.nat).raw .true) wSyn) pairSyn)
    (hPairWf : WfMor pairSyn .top (rawProd (.exp .omega .nat) (.exp .omega .nat)))
    (hPairP : pairSyn.isPure = true)
    (hLeftWf : WfMor leftSyn .top (.exp .omega .nat))
    (hRightWf : WfMor rightSyn .top (.exp .omega .nat))
    (hLeftP : leftSyn.isPure = true)
    (hRightP : rightSyn.isPure = true)
    (pLeft : RawEq .top (.exp .omega .nat)
      (.comp .top (rawProd (.exp .omega .nat) (.exp .omega .nat)) (.exp .omega .nat)
        (.pi1 (.exp .omega .nat) (.exp .omega .nat) .top (.bang (.exp .omega .nat)) (.bang (.exp .omega .nat)))
        pairSyn) leftSyn)
    (pRight : RawEq .top (.exp .omega .nat)
      (.comp .top (rawProd (.exp .omega .nat) (.exp .omega .nat)) (.exp .omega .nat)
        (.pi2 (.exp .omega .nat) (.exp .omega .nat) .top (.bang (.exp .omega .nat)) (.bang (.exp .omega .nat)))
        pairSyn) rightSyn)
    (σ : Ob.nat ⟶ ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)))
    (uRaw vRaw : RawMor)
    (hU : WfMor uRaw .nat (.exp .omega .nat))
    (hV : WfMor vRaw .nat (.exp .omega .nat))
    (hUP : uRaw.isPure = true)
    (hVP : vRaw.isPure = true)
    (hSigmaEq : σ.raw = rawPair .nat (.exp .omega .nat) (.exp .omega .nat) uRaw vRaw)
    (eqL : RawEq .top (.exp .omega .nat) leftSyn (.comp .top .nat (.exp .omega .nat) uRaw (rawNumeral n)))
    (eqR : RawEq .top (.exp .omega .nat) rightSyn (.comp .top .nat (.exp .omega .nat) vRaw (rawNumeral n))) :
    { p : (compInc (isCoprod Ob.nat Ob.nat) ∘ pt) ≅ (σ ∘ Mor.numeral n) // p.isPure = true } :=
  let P := ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)).raw
  let E := RawOb.exp .omega .nat
  let hCopP : (Ob.nat +ₜ Ob.nat).raw.isPure = true := coprodOb_isPure rfl rfl
  let hPP : P.isPure = true := coprodDom_nat_isPure
  let hIncWf : WfMor (compInc (isCoprod Ob.nat Ob.nat)).raw (Ob.nat +ₜ Ob.nat).raw P :=
    (compInc (isCoprod Ob.nat Ob.nat)).wf
  let hIncP : (compInc (isCoprod Ob.nat Ob.nat)).raw.isPure = true :=
    compInc_isPure isCoprod_nat_nat_isPure
  let eqPtComp : RawEq .top P
      (.comp .top (Ob.nat +ₜ Ob.nat).raw P (compInc (isCoprod Ob.nat Ob.nat)).raw pt.raw) pairSyn :=
    reTrans (reCongR hIncWf hCopP hPP hIncP eqPt) pCompInc
  let pairLR := rawPair .top E E leftSyn rightSyn
  let hPairLRWf : WfMor pairLR .top P := rawPair_wf hLeftWf hRightWf
  let hPairLRP : pairLR.isPure = true := rawPair_isPure .top E E leftSyn rightSyn rfl rfl rfl hLeftP hRightP
  let q1 := reTrans pLeft (reSym (rePair1 hLeftWf hRightWf rfl rfl rfl hLeftP hRightP))
  let q2 := reTrans pRight (reSym (rePair2 hLeftWf hRightWf rfl rfl rfl hLeftP hRightP))
  let eqToPairLR : RawEq .top P pairSyn pairLR :=
    rePairUnique .top E E rfl rfl rfl hPairWf hPairLRWf hPairP hPairLRP q1 q2
  let eqPairCong := rePairCong .top E E rfl rfl rfl eqL eqR
  let wk := rawNumeral_wf n
  let pk := rawNumeral_isPure n
  let eqPairComp := reSym (rePairComp hU hV wk rfl rfl rfl rfl hUP hVP pk)
  let eqFullRaw : RawEq .top P
      (.comp .top (Ob.nat +ₜ Ob.nat).raw P (compInc (isCoprod Ob.nat Ob.nat)).raw pt.raw)
      (.comp .top .nat P (rawPair .nat E E uRaw vRaw) (rawNumeral n)) :=
    reTrans (reTrans eqPtComp eqToPairLR) (reTrans eqPairCong eqPairComp)
  let hWfTyped : WfProof eqFullRaw.raw Ob.top.raw P
      (compInc (isCoprod Ob.nat Ob.nat) ∘ pt).raw (σ ∘ Mor.numeral n).raw := by
    have h := eqFullRaw.hWf
    change WfProof eqFullRaw.raw Ob.top.raw P
      (.comp .top (Ob.nat +ₜ Ob.nat).raw P (compInc (isCoprod Ob.nat Ob.nat)).raw pt.raw)
      (.comp .top .nat P σ.raw (Mor.numeral n).raw)
    rw [hSigmaEq, numeral_raw n]
    exact h
  let res := Proof.ofPureRawTyped
    (X := Ob.top) (Y := (Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat))
    (f := compInc (isCoprod Ob.nat Ob.nat) ∘ pt) (g := σ ∘ Mor.numeral n)
    eqFullRaw.raw hWfTyped eqFullRaw.hPure
  ⟨res.1, res.2.2⟩

private def finishNatCoprodBranch (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat))
    (n : Nat)
    (inj : Ob.nat ⟶ (Ob.nat +ₜ Ob.nat))
    (hInjP : inj.isPure = true)
    (σ : Ob.nat ⟶ ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)))
    (hCompIncInj : (compInc (isCoprod Ob.nat Ob.nat) ∘ inj) ≅ σ)
    (hCompIncInjP : hCompIncInj.isPure = true)
    (pCompIncPt : (compInc (isCoprod Ob.nat Ob.nat) ∘ pt) ≅ (σ ∘ Mor.numeral n))
    (pCompIncPtP : pCompIncPt.isPure = true)
    (mk : (n : Nat) → (rawProof : RawProof) → (proof : pt ≅ (inj ∘ Mor.numeral n)) →
      proof.raw = rawProof → proof.isPure = true → NatCoprodReadback pt) :
    NatCoprodReadback pt :=
  let numN := Mor.numeral n
  let hCompInj : (compInc (isCoprod Ob.nat Ob.nat) ∘ (inj ∘ numN)) ≅ (σ ∘ numN) :=
    Proof.sym (Proof.ass (compInc (isCoprod Ob.nat Ob.nat)) inj numN) ⟫
    Proof.compCongL hCompIncInj numN
  let hIncP : (compInc (isCoprod Ob.nat Ob.nat)).isPure = true :=
    compInc_isPure isCoprod_nat_nat_isPure
  let hCompInjP : hCompInj.isPure = true :=
    Proof.trans_isPure
      (Proof.sym_isPure (Proof.ass_isPure hIncP hInjP (Mor.numeral_isPure n)))
      (Proof.compCongL_isPure hCompIncInjP (Mor.numeral_isPure n))
  let pFull := compLiftUnique (isCoprod Ob.nat Ob.nat) (pCompIncPt ⟫ Proof.sym hCompInj)
  let hPrfP : pFull.isPure = true :=
    compLiftUnique_isPure isCoprod_nat_nat_isPure
      (Proof.trans_isPure pCompIncPtP (Proof.sym_isPure hCompInjP))
  mk n pFull.raw pFull rfl hPrfP

private def unFibNormVal {X Y S : RawOb} {f g syn : RawMor} (v : NormVal (.fib X Y S f g) syn) :
    Σ (syn₁ syn₂ : RawMor),
      PLift (WfMor syn .top (.fib X Y S f g) ∧ syn.isPure = true) ×
      NormVal X syn₁ × NormVal Y syn₂ ×
      RawEq .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) syn) syn₁ ×
      RawEq .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) syn) syn₂ :=
  match v with
  | .fib _ _ _ _ _ _ _ hWf hP v₁ v₂ p₁ p₂ _ => ⟨_, _, ⟨⟨hWf, hP⟩⟩, v₁, v₂, p₁, p₂⟩

private def unExpNormVal {Y X : RawOb} {syn : RawMor} (v : NormVal (.exp Y X) syn) :
    Σ (envOb : RawOb) (envSyn body : RawMor),
      NormVal envOb envSyn ×
      PLift (syn = .comp .top envOb (.exp Y X) (.curry X Y envOb body) envSyn) :=
  match v with
  | .exp _ _ _ _ _ _ envVal body _ _ => ⟨_, _, body, envVal, ⟨rfl⟩⟩

private def unTopNormVal {syn : RawMor} (v : NormVal .top syn) :
    PLift (syn = .id .top) :=
  match v with
  | .top => ⟨rfl⟩

private def unNatNormVal {syn : RawMor} (v : NormVal .nat syn) :
    Σ n : Nat, PLift (syn = rawNumeral n) :=
  match v with
  | .nat n => ⟨n, ⟨rfl⟩⟩

def readbackNatCoprod (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat))
    (hPure : pt.isPure = true)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (NatCoprodReadback pt) :=
  let codCop := (Ob.nat +ₜ Ob.nat).raw
  match evalNorm fuel vmFuel (dom := .top) (cod := codCop) pt.raw pt.wf hPure NormVal.top with
  | .error e => .error e
  | .ok ⟨wSyn, val, eqRes⟩ =>
    let eqPt : RawEq .top codCop pt.raw wSyn :=
      reTrans (reSym (reRightId pt.wf rfl (coprodOb_isPure rfl rfl) hPure)) eqRes
    let vFib : NormVal (.fib ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)).raw
        .top .omega (isCoprod Ob.nat Ob.nat).raw .true) wSyn := val
    let ⟨_, _, _, vPair, _, pCompInc, _⟩ := unFibNormVal vFib
    let ⟨leftSyn, rightSyn, ⟨⟨hPairWf, hPairP⟩⟩, vLeft, vRight, pLeft, pRight⟩ := unFibNormVal vPair
    let ⟨envObL, envSynL, bodyL, envValL, ⟨hLeftForm⟩⟩ := unExpNormVal vLeft
    let ⟨envObR, envSynR, bodyR, envValR, ⟨hRightForm⟩⟩ := unExpNormVal vRight
    let hEmptyWf : WfMor (emptySet Ob.nat).raw .top (.exp .omega .nat) := (emptySet Ob.nat).wf
    let hEmptyP : (emptySet Ob.nat).raw.isPure = true := emptySet_isPure rfl
    let hSingWf : WfMor (singleton Ob.nat).raw .nat (.exp .omega .nat) := (singleton Ob.nat).wf
    let hSingP : (singleton Ob.nat).raw.isPure = true := singleton_isPure rfl
    let hEmptyBangWf : WfMor (emptySet Ob.nat ∘ Mor.bang Ob.nat).raw .nat (.exp .omega .nat) :=
      (emptySet Ob.nat ∘ Mor.bang Ob.nat).wf
    let hEmptyBangP : (emptySet Ob.nat ∘ Mor.bang Ob.nat).raw.isPure = true :=
      Mor.comp_isPure hEmptyP rfl
    let emptyBangToComp (n : Nat) :
        RawEq .top (.exp .omega .nat)
          (emptySet Ob.nat ∘ Mor.id (X := Ob.top)).raw
          (.comp .top .nat (.exp .omega .nat) (emptySet Ob.nat ∘ Mor.bang Ob.nat).raw (rawNumeral n)) :=
      let wk := rawNumeral_wf n
      let pk := rawNumeral_isPure n
      let hBangN : WfMor (.comp .top .nat .top (.bang .nat) (rawNumeral n)) .top .top :=
        .comp (.bang .nat) wk
      let hBangNP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl rfl) rfl) rfl) pk
      let tEq := reTerm (.id .top) hBangN rfl rfl hBangNP
      let step1 := reCongR hEmptyWf rfl rfl hEmptyP tEq
      let step2 := reSym (reAss hEmptyWf (.bang .nat) wk rfl rfl rfl rfl hEmptyP rfl pk)
      castRawEq rfl rfl (reTrans step1 step2)
    let mkLeftBranch (n : Nat)
        (hLeftEq : leftSyn = (singleton Ob.nat ∘ Mor.numeral n).raw)
        (hRightEq : rightSyn = (emptySet Ob.nat ∘ Mor.id (X := Ob.top)).raw) :
        NatCoprodReadback pt :=
      let eqL0 := reRefl vLeft.wfSyn rfl rfl vLeft.pureSyn
      let eqL := castRawEq rfl (hLeftEq.trans (singleton_nat_raw_eq n)) eqL0
      let eqR := castRawEq hRightEq.symm rfl (emptyBangToComp n)
      let σL : Ob.nat ⟶ ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)) :=
        Mor.pair (singleton Ob.nat) (emptySet Ob.nat ∘ Mor.bang Ob.nat)
      let pSigma := buildCoprodSigmaProof pt n eqPt pCompInc hPairWf hPairP
        vLeft.wfSyn vRight.wfSyn vLeft.pureSyn vRight.pureSyn pLeft pRight
        σL (singleton Ob.nat).raw (emptySet Ob.nat ∘ Mor.bang Ob.nat).raw
        hSingWf hEmptyBangWf hSingP hEmptyBangP rfl eqL eqR
      finishNatCoprodBranch pt n (inl (X := Ob.nat) (Y := Ob.nat))
        (inl_isPure rfl rfl) σL (compIncInl (X := Ob.nat) (Y := Ob.nat))
        compIncInl_nat_isPure pSigma.1 pSigma.2 NatCoprodReadback.left
    let mkRightBranch (n : Nat)
        (hLeftEq : leftSyn = (emptySet Ob.nat ∘ Mor.id (X := Ob.top)).raw)
        (hRightEq : rightSyn = (singleton Ob.nat ∘ Mor.numeral n).raw) :
        NatCoprodReadback pt :=
      let eqL := castRawEq hLeftEq.symm rfl (emptyBangToComp n)
      let eqR0 := reRefl vRight.wfSyn rfl rfl vRight.pureSyn
      let eqR := castRawEq rfl (hRightEq.trans (singleton_nat_raw_eq n)) eqR0
      let σR : Ob.nat ⟶ ((Ob.omega ^ₜ Ob.nat) ×ₜ (Ob.omega ^ₜ Ob.nat)) :=
        Mor.pair (emptySet Ob.nat ∘ Mor.bang Ob.nat) (singleton Ob.nat)
      let pSigma := buildCoprodSigmaProof pt n eqPt pCompInc hPairWf hPairP
        vLeft.wfSyn vRight.wfSyn vLeft.pureSyn vRight.pureSyn pLeft pRight
        σR (emptySet Ob.nat ∘ Mor.bang Ob.nat).raw (singleton Ob.nat).raw
        hEmptyBangWf hSingWf hEmptyBangP hSingP rfl eqL eqR
      finishNatCoprodBranch pt n (inr (X := Ob.nat) (Y := Ob.nat))
        (inr_isPure rfl rfl) σR (compIncInr (X := Ob.nat) (Y := Ob.nat))
        compIncInr_nat_isPure pSigma.1 pSigma.2 NatCoprodReadback.right
    let tryRight : Unit → Except ReadbackError (NatCoprodReadback pt) := fun () =>
      match eqOb? envObL .top with
      | some ⟨hEnvL⟩ =>
        match eqMor? bodyL (ff (Γ := Ob.top ×ₜ Ob.nat)).raw with
        | some ⟨hBodyL⟩ =>
          match eqOb? envObR .nat with
          | some ⟨hEnvR⟩ =>
            match eqMor? bodyR (eqOp Ob.nat).raw with
            | some ⟨hBodyR⟩ =>
              let eL : NormVal .top envSynL := hEnvL ▸ envValL
              let eR : NormVal .nat envSynR := hEnvR ▸ envValR
              let ⟨hEnvSynL⟩ := unTopNormVal eL
              let ⟨n, ⟨hEnvSynR⟩⟩ := unNatNormVal eR
              let hLeftEq : leftSyn = (emptySet Ob.nat ∘ Mor.id (X := Ob.top)).raw := by
                rw [hLeftForm, hEnvL, hBodyL, hEnvSynL, emptySet_nat_id_raw_eq]; rfl
              let hRightEq : rightSyn = (singleton Ob.nat ∘ Mor.numeral n).raw := by
                rw [hRightForm, hEnvR, hBodyR, hEnvSynR, singleton_nat_raw_eq n]; rfl
              .ok (mkRightBranch n hLeftEq hRightEq)
            | none => .error (.unsupportedMorph "coprod: unrecognized normal form")
          | none => .error (.unsupportedMorph "coprod: unrecognized normal form")
        | none => .error (.unsupportedMorph "coprod: unrecognized normal form")
      | none => .error (.unsupportedMorph "coprod: unrecognized normal form")
    match eqOb? envObL .nat with
    | some ⟨hEnvL⟩ =>
      match eqMor? bodyL (eqOp Ob.nat).raw with
      | some ⟨hBodyL⟩ =>
        match eqOb? envObR .top with
        | some ⟨hEnvR⟩ =>
          match eqMor? bodyR (ff (Γ := Ob.top ×ₜ Ob.nat)).raw with
          | some ⟨hBodyR⟩ =>
            let eL : NormVal .nat envSynL := hEnvL ▸ envValL
            let eR : NormVal .top envSynR := hEnvR ▸ envValR
            let ⟨n, ⟨hEnvSynL⟩⟩ := unNatNormVal eL
            let ⟨hEnvSynR⟩ := unTopNormVal eR
            let hLeftEq : leftSyn = (singleton Ob.nat ∘ Mor.numeral n).raw := by
              rw [hLeftForm, hEnvL, hBodyL, hEnvSynL, singleton_nat_raw_eq n]; rfl
            let hRightEq : rightSyn = (emptySet Ob.nat ∘ Mor.id (X := Ob.top)).raw := by
              rw [hRightForm, hEnvR, hBodyR, hEnvSynR, emptySet_nat_id_raw_eq]; rfl
            .ok (mkLeftBranch n hLeftEq hRightEq)
          | none => tryRight ()
        | none => tryRight ()
      | none => tryRight ()
    | none => tryRight ()

-- ============================================================
-- Section 5b: Zero-Axiom Core-Fragment Readback Completeness
-- ============================================================

private inductive NormValCore : ∀ {ob : RawOb} {syn : RawMor}, NormVal ob syn → Prop where
  | top : NormValCore .top
  | nat (n : Nat) : NormValCore (.nat n)
  | fib {X Y S : RawOb} {f g syn syn₁ syn₂ : RawMor}
      {hf : WfMor f X S} {hg : WfMor g Y S}
      {hPX : X.isPure = true} {hPY : Y.isPure = true} {hPS : S.isPure = true}
      {hPF : f.isPure = true} {hPG : g.isPure = true}
      {hWfSyn : WfMor syn .top (.fib X Y S f g)} {hPureSyn : syn.isPure = true}
      {v₁ : NormVal X syn₁} {v₂ : NormVal Y syn₂}
      {p₁ : RawEq .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) syn) syn₁}
      {p₂ : RawEq .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) syn) syn₂}
      {compat : FibCompat X Y S f g syn₁ syn₂} :
      NormValCore v₁ → NormValCore v₂ →
      NormValCore (.fib hf hg hPX hPY hPS hPF hPG hWfSyn hPureSyn v₁ v₂ p₁ p₂ compat)
  | exp {Y X envOb : RawOb} {envSyn : RawMor}
      {hY : WfOb Y} {hX : WfOb X} {hEnv : WfOb envOb}
      {hPY : Y.isPure = true} {hPX : X.isPure = true} {hPEnv : envOb.isPure = true}
      {envVal : NormVal envOb envSyn}
      {body : RawMor} {hWfBody : WfMor body (rawProd envOb X) Y} {hPureBody : body.isPure = true} :
      NormValCore envVal → isCoreReadbackMor body = true →
      NormValCore (.exp hY hX hEnv hPY hPX hPEnv envVal body hWfBody hPureBody)
  | omega {syn : RawMor} {hWfSyn : WfMor syn .top .omega} {hPureSyn : syn.isPure = true} :
      NormValCore (.omega syn hWfSyn hPureSyn)

private def ResultCoreOk {dom cod : RawOb} {f vSyn : RawMor} :
    Except ReadbackError (NormRes dom cod f vSyn) → Prop
  | .ok r => NormValCore r.val
  | .error e => e = .outOfFuel

private theorem divModStepBody_isCore : isCoreReadbackMor divModStepBody.raw = true := rfl

private theorem normValCore_cast {ob ob' : RawOb} {syn : RawMor}
    (hOb : ob = ob') {v : NormVal ob syn} (hv : NormValCore v) :
    NormValCore (hOb ▸ v : NormVal ob' syn) := by
  cases hOb; exact hv

private theorem normValCore_castNormRes {dom dom' cod cod' : RawOb} {f f' vSyn : RawMor}
    (hd : dom = dom') (hc : cod = cod') (hf : f = f')
    {r : NormRes dom' cod' f' vSyn} (hr : NormValCore r.val) :
    NormValCore (castNormRes hd hc hf r).val := by
  cases hd; cases hc; cases hf; exact hr

private theorem normValCore_mkProdFibRes
    {Z X Y S : RawOb} {f₀ g₀ u w vSyn s₁ s₂ : RawMor} {q : RawProof}
    (hS : S = .top) (hfEq : f₀ = .bang X) (hgEq : g₀ = .bang Y)
    (hf₀ : WfMor f₀ X S) (hg₀ : WfMor g₀ Y S)
    (hu : WfMor u Z X) (hwM : WfMor w Z Y)
    (hq : WfProof q Z S (.comp Z X S f₀ u) (.comp Z Y S g₀ w))
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (hfP : f₀.isPure = true) (hgP : g₀.isPure = true)
    (huP : u.isPure = true) (hwP : w.isPure = true) (hqP : q.isPure = true)
    (hvWf : WfMor vSyn .top Z) (hvP : vSyn.isPure = true)
    {v₁ : NormVal X s₁} {v₂ : NormVal Y s₂}
    (hv₁ : NormValCore v₁) (hv₂ : NormValCore v₂)
    (p₁Raw : RawEq .top X (.comp .top (.fib X Y S f₀ g₀) X (.pi1 X Y S f₀ g₀) (.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn)) s₁)
    (p₂Raw : RawEq .top Y (.comp .top (.fib X Y S f₀ g₀) Y (.pi2 X Y S f₀ g₀) (.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn)) s₂) :
    NormValCore (mkProdFibRes hS hfEq hgEq hf₀ hg₀ hu hwM hq hZ hX hY hfP hgP huP hwP hqP
      hvWf hvP v₁ v₂ p₁Raw p₂Raw).val := by
  cases hS; cases hfEq; cases hgEq
  exact .fib hv₁ hv₂

private theorem normValCore_mkDivModFastRes
    {vSyn : RawMor} {k d : Nat}
    (hv : NormVal (rawProd .nat .nat) vSyn)
    (p₁ : RawEq .top .nat (.comp .top (rawProd .nat .nat) .nat (.pi1 .nat .nat .top (.bang .nat) (.bang .nat)) vSyn) (rawNumeral k))
    (p₂ : RawEq .top .nat (.comp .top (rawProd .nat .nat) .nat (.pi2 .nat .nat .top (.bang .nat) (.bang .nat)) vSyn) (rawNumeral d))
    {res : NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw (rawPair .top .nat .nat (rawNumeral k) (rawNumeral d))}
    (hres : NormValCore res.val) :
    NormValCore (mkDivModFastRes hv p₁ p₂ res).val :=
  hres

private theorem omegaIdFast_normValCore {X' X Y : RawOb} {mono : RawProof}
    (hIdX : X = X') (hIdY : Y = X') (hObX' : WfOb X')
    (hm : WfProof mono (.fib X X Y (.id X') (.id X')) X
      (.pi1 X X Y (.id X') (.id X')) (.pi2 X X Y (.id X') (.id X')))
    (hX' : X'.isPure = true) (hmP : mono.isPure = true)
    {vSyn : RawMor} (vFib : NormVal (.fib Y .top .omega (.chi X Y (.id X') mono) .true) vSyn)
    (hvFib : NormValCore vFib) :
    NormValCore (omegaIdFast hIdX hIdY hObX' hm hX' hmP vFib).val := by
  cases hIdX
  cases hIdY
  cases vFib with
  | fib _ _ _ _ _ _ _ _ _ vy _ p₁ _ _ =>
    cases hvFib with
    | fib hvy _ => exact hvy

private theorem omegaIdStep_normValCore {X' dom cod : RawOb} (X Y : RawOb) (g : RawMor) (mono : RawProof)
    (hId : g = .id X') (hw : WfMor (.omega X Y g mono) dom cod)
    (hfPure : (RawMor.omega X Y g mono).isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (hv : NormValCore v) :
    NormValCore (omegaIdStep X Y g mono hId hw hfPure v).val := by
  cases hId
  unfold omegaIdStep
  exact normValCore_castNormRes _ _ _ (omegaIdFast_normValCore _ _ _ _ _ _ _ (normValCore_cast _ hv))

private theorem mapNormRes_core {dom₁ cod₁ dom₂ cod₂ : RawOb} {f₁ f₂ vSyn₁ vSyn₂ : RawMor}
    (g : NormRes dom₁ cod₁ f₁ vSyn₁ → NormRes dom₂ cod₂ f₂ vSyn₂)
    (hg : ∀ r, NormValCore r.val → NormValCore (g r).val)
    (res : Except ReadbackError (NormRes dom₁ cod₁ f₁ vSyn₁))
    (hres : ResultCoreOk res) :
    ResultCoreOk (mapNormRes g res) := by
  cases res with
  | error e => exact hres
  | ok r => exact hg r hres

private theorem eval_core_sound : ∀ fuel : Nat,
    (∀ vmFuel {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod)
        (hfP : f.isPure = true), isCoreReadbackMor f = true →
        ∀ {vSyn : RawMor} (v : NormVal dom vSyn),
        NormValCore v → ResultCoreOk (evalNorm fuel vmFuel f hw hfP v)) ∧
    (∀ vmFuel (X : RawOb) (z s : RawMor) (hz : WfMor z .top X) (hs : WfMor s X X)
        (hX : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true),
        isCoreReadbackMor z = true → isCoreReadbackMor s = true → ∀ n : Nat,
        ResultCoreOk (evalNatRec fuel vmFuel X z s hz hs hX hzP hsP n)) ∧
    (∀ vmFuel (k d : Nat), ResultCoreOk (evalDivModSucc fuel vmFuel k d))
  | 0 =>
    ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl,
     fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
     fun _ _ _ => rfl⟩
  | fuel + 1 =>
    let ih := eval_core_sound fuel
    let ihNorm := ih.1
    let ihRec := ih.2.1
    let ihDiv := ih.2.2
    ⟨fun vmFuel dom cod f hw hfP hfC vSyn v hv => by
      dsimp only [evalNorm]
      cases hDm : matchDivModFast? f dom cod with
      | some p =>
        cases p with
        | up hEqs =>
          rcases hEqs with ⟨hDom, hCod, hfDm⟩
          cases hDom
          dsimp only
          cases hv with
          | fib hv1 hv2 =>
            cases hv1 with
            | nat k =>
              cases hv2 with
              | nat d =>
                change ResultCoreOk
                  (match evalDivModSucc fuel vmFuel k d with
                  | .error e => .error e
                  | .ok resDiv => .ok (castNormRes _ _ _ (mkDivModFastRes _ _ _ resDiv)))
                have hResDiv := ihDiv vmFuel k d
                cases hEqD : evalDivModSucc fuel vmFuel k d with
                | error e => rw [hEqD] at hResDiv; exact hResDiv
                | ok resDiv =>
                  rw [hEqD] at hResDiv
                  exact normValCore_castNormRes _ _ _ hResDiv
      | none =>
        dsimp only
        cases f with
        | id X =>
          exact normValCore_castNormRes _ _ _ (normValCore_cast _ hv)
        | comp X Y' Z' g h =>
          dsimp only
          let inv := wfMor_comp_inv hw
          have hgP : g.isPure = true := bool_and_right' (bool_and_left' hfP)
          have hhP : h.isPure = true := bool_and_right' hfP
          have hgC : isCoreReadbackMor g = true := bool_and_left' hfC
          have hhC : isCoreReadbackMor h = true := bool_and_right' hfC
          have hResH := ihNorm vmFuel h inv.2.2.2 hhP hhC (inv.1 ▸ v) (normValCore_cast _ hv)
          cases hEqH : evalNorm fuel vmFuel h inv.2.2.2 hhP (inv.1 ▸ v) with
          | error e =>
            rw [hEqH] at hResH
            exact hResH
          | ok rh =>
            dsimp only
            rw [hEqH] at hResH
            have hResG := ihNorm vmFuel g inv.2.2.1 hgP hgC rh.val hResH
            cases hEqG : evalNorm fuel vmFuel g inv.2.2.1 hgP rh.val with
            | error e =>
              rw [hEqG] at hResG
              exact hResG
            | ok rg =>
              rw [hEqG] at hResG
              exact normValCore_castNormRes _ _ _ hResG
        | bang X =>
          exact normValCore_castNormRes _ _ _ .top
        | pi1 X Y S f₀ g₀ =>
          dsimp only
          rcases wfMor_pi1_inv hw with ⟨rfl, rfl, _, _⟩
          cases hv with
          | fib hv₁ _ =>
            exact normValCore_castNormRes _ _ _ hv₁
        | pi2 X Y S f₀ g₀ =>
          dsimp only
          rcases wfMor_pi2_inv hw with ⟨rfl, rfl, _, _⟩
          cases hv with
          | fib _ hv₂ =>
            exact normValCore_castNormRes _ _ _ hv₂
        | fib X Y S Z f₀ g₀ u w q =>
          dsimp only
          let inv := wfMor_fib_inv hw
          have huP : u.isPure = true := bool_and_right' (bool_and_left' (bool_and_left' hfP))
          have hwP : w.isPure = true := bool_and_right' (bool_and_left' hfP)
          have huC : isCoreReadbackMor u = true := bool_and_left' hfC
          have hwC : isCoreReadbackMor w = true := bool_and_right' hfC
          have hResU := ihNorm vmFuel u inv.2.2.2.2.1 huP huC (inv.1 ▸ v) (normValCore_cast _ hv)
          cases hEqU : evalNorm fuel vmFuel u inv.2.2.2.2.1 huP (inv.1 ▸ v) with
          | error e =>
            rw [hEqU] at hResU
            exact hResU
          | ok ru =>
            dsimp only
            rw [hEqU] at hResU
            have hResW := ihNorm vmFuel w inv.2.2.2.2.2.1 hwP hwC (inv.1 ▸ v) (normValCore_cast _ hv)
            cases hEqW : evalNorm fuel vmFuel w inv.2.2.2.2.2.1 hwP (inv.1 ▸ v) with
            | error e =>
              rw [hEqW] at hResW
              exact hResW
            | ok rwM =>
              dsimp only
              rw [hEqW] at hResW
              cases hLegs : matchProdFibLegs? inv.2.2.1 inv.2.2.2.1 with
              | none => exact normValCore_castNormRes _ _ _ (.fib hResU hResW)
              | some pLegs =>
                rcases pLegs with ⟨⟨hSTop, hfEq, hgEq⟩⟩
                exact normValCore_castNormRes _ _ _ (normValCore_mkProdFibRes hSTop hfEq hgEq
                  inv.2.2.1 inv.2.2.2.1 inv.2.2.2.2.1 inv.2.2.2.2.2.1 inv.2.2.2.2.2.2
                  _ _ _ _ _ _ _ _ _ _ hResU hResW _ _)
        | eval X Y =>
          dsimp only
          rcases wfMor_eval_inv hw with ⟨rfl, rfl, _, _⟩
          have hV : ((wfMor_eval_inv hw).1 ▸ v) = v := rfl
          rw [hV]
          cases hv with
          | fib hvf hva =>
            cases hvf with
            | exp hEnvV hBodyC =>
              change ResultCoreOk
                (mapNormRes
                  (fun rBody => castNormRes _ _ _ (mkEvalRes _ _ _ _ _ _ _ _ _ _ _ _ _ _ rBody))
                  (evalNorm fuel vmFuel _ _ _ (mkProdPairVal _ _ _ _ _ _)))
              apply mapNormRes_core
              · intro _ hr
                exact normValCore_castNormRes _ _ _ hr
              · exact ihNorm vmFuel _ _ _ hBodyC _ (.fib hEnvV hva)
        | curry X Y Z body =>
          exact normValCore_castNormRes _ _ _ (.exp (normValCore_cast _ hv) hfC)
        | zero =>
          dsimp only
          rcases wfMor_zero_inv hw with ⟨rfl, rfl⟩
          cases hv with
          | top => exact normValCore_castNormRes _ _ _ (.nat 0)
        | suc =>
          dsimp only
          rcases wfMor_suc_inv hw with ⟨rfl, rfl⟩
          cases hv with
          | nat n => exact normValCore_castNormRes _ _ _ (.nat (n + 1))
        | natRec X z s =>
          dsimp only
          rcases wfMor_natRec_inv hw with ⟨rfl, _, hzWf, hsWf⟩
          have hX := bool_and_left' (bool_and_left' hfP)
          have hzP := bool_and_right' (bool_and_left' hfP)
          have hsP := bool_and_right' hfP
          have hzC : isCoreReadbackMor z = true := bool_and_left' hfC
          have hsC : isCoreReadbackMor s = true := bool_and_right' hfC
          cases hv with
          | nat n =>
            change ResultCoreOk
              (match evalNatRec fuel vmFuel X z s hzWf hsWf hX hzP hsP n with
              | .error e => .error e
              | .ok r => .ok (castNormRes _ _ _ r))
            have hRes := ihRec vmFuel X z s hzWf hsWf hX hzP hsP hzC hsC n
            cases hEqR : evalNatRec fuel vmFuel X z s hzWf hsWf hX hzP hsP n with
            | error e => rw [hEqR] at hRes; exact hRes
            | ok r => rw [hEqR] at hRes; exact normValCore_castNormRes _ _ _ hRes
        | true =>
          dsimp only
          rcases wfMor_true_inv hw with ⟨rfl, rfl⟩
          cases hv with
          | top => exact normValCore_castNormRes _ _ _ .omega
        | chi X Y g mono =>
          exact normValCore_castNormRes _ _ _ .omega
        | omega X Y g mono =>
          dsimp only
          cases g with
          | id X' =>
            exact omegaIdStep_normValCore X Y (.id X') mono rfl hw hfP v hv
          | comp _ _ _ _ _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
          | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | true | chi _ _ _ _
          | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ =>
            exact Bool.noConfusion hfC
        | im E B p =>
          exact normValCore_castNormRes _ _ _ .omega
        | imDescParam _ _ _ _ _ _ _ =>
          exact Bool.noConfusion hfC,
     fun vmFuel X z s hz hs hX hzP hsP hzC hsC n => by
      cases n with
      | zero =>
        change ResultCoreOk (match evalNorm fuel vmFuel z hz hzP .top with | .error e => .error e | .ok _ => .ok _)
        have hResZ := ihNorm vmFuel z hz hzP hzC .top .top
        cases hEqZ : evalNorm fuel vmFuel z hz hzP .top with
        | error e => rw [hEqZ] at hResZ; exact hResZ
        | ok rz => rw [hEqZ] at hResZ; exact hResZ
      | succ k =>
        change ResultCoreOk (match evalNatRec fuel vmFuel X z s hz hs hX hzP hsP k with
          | .error e => .error e
          | .ok resK => match evalNorm fuel vmFuel s hs hsP resK.val with | .error e => .error e | .ok _ => .ok _)
        have hRecK := ihRec vmFuel X z s hz hs hX hzP hsP hzC hsC k
        cases hEqK : evalNatRec fuel vmFuel X z s hz hs hX hzP hsP k with
        | error e => rw [hEqK] at hRecK; exact hRecK
        | ok resK =>
          dsimp only
          rw [hEqK] at hRecK
          have hStep := ihNorm vmFuel s hs hsP hsC resK.val hRecK
          cases hEqS : evalNorm fuel vmFuel s hs hsP resK.val with
          | error e => rw [hEqS] at hStep; exact hStep
          | ok resNext => rw [hEqS] at hStep; exact hStep,
     fun vmFuel k d => by
      cases k with
      | zero => exact .fib (.nat 0) (.nat 0)
      | succ k' =>
        dsimp only [evalDivModSucc]
        have hPrev := ihDiv vmFuel k' d
        cases hEqPrev : evalDivModSucc fuel vmFuel k' d with
        | error e => rw [hEqPrev] at hPrev; exact hPrev
        | ok resPrev =>
          dsimp only
          rw [hEqPrev] at hPrev
          let vIn := mkProdPairVal (rawProd_wf .nat .nat) .nat (rawProd_isPure .nat .nat rfl rfl) rfl resPrev.val (.nat d)
          have hStep := ihNorm vmFuel divModStepBody.raw divModStepBody.wf divModStepBody_isPure
            divModStepBody_isCore vIn (.fib hPrev (.nat d))
          cases hEqStep : evalNorm fuel vmFuel divModStepBody.raw divModStepBody.wf divModStepBody_isPure vIn with
          | error e => rw [hEqStep] at hStep; exact hStep
          | ok resNext => rw [hEqStep] at hStep; exact hStep⟩

theorem evalNorm_core_no_unsupported {fuel vmFuel : Nat} {dom cod : RawOb}
    (f : RawMor) (hw : WfMor f dom cod) (hfP : f.isPure = true)
    (hfC : isCoreReadbackMor f = true) {vSyn : RawMor} (v : NormVal dom vSyn)
    (hv : NormValCore v) {e : ReadbackError}
    (hErr : evalNorm fuel vmFuel f hw hfP v = .error e) : e = .outOfFuel := by
  have h := (eval_core_sound fuel).1 vmFuel f hw hfP hfC v hv
  rw [hErr] at h
  exact h

private theorem readbackNatPure_core_no_unsupported {pt : Ob.top ⟶ Ob.nat}
    (hp : pt.isPure = true) (hc : isCoreReadbackMor pt.raw = true)
    {fuel vmFuel : Nat} {e : ReadbackError}
    (hErr : readbackNatPure pt hp fuel vmFuel = .error e) : e = .outOfFuel := by
  unfold readbackNatPure at hErr
  cases hEval : evalNorm fuel vmFuel (dom := .top) (cod := .nat) pt.raw pt.wf hp NormVal.top with
  | error e' =>
    rw [hEval] at hErr
    have hCore := evalNorm_core_no_unsupported pt.raw pt.wf hp hc NormVal.top .top hEval
    cases hErr
    exact hCore
  | ok res =>
    rw [hEval] at hErr
    cases res with
    | mk _ val eqRes =>
      cases val with
      | nat n => cases hErr

theorem readbackNat_core_no_unsupported {pt : Ob.top ⟶ Ob.nat}
    (hp : pt.isPure = true) (hc : isCoreReadbackMor pt.raw = true)
    {fuel vmFuel : Nat} {e : ReadbackError}
    (hErr : readbackNat pt fuel vmFuel = .error e) : e = .outOfFuel := by
  unfold readbackNat at hErr
  rw [checkPureMorFast_true pt.wf hp] at hErr
  exact readbackNatPure_core_no_unsupported _ hc hErr

theorem readbackNat_pureEq {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel : Nat}
    {res : NatReadback pt}
    (h : readbackNat pt fuel vmFuel = .ok res) :
    PureEq pt (Mor.numeral res.val) :=
  let _ := h
  ⟨res.proof, res.hPure⟩

theorem readbackNat_verifyPureProof {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel : Nat}
    {res : NatReadback pt}
    (h : readbackNat pt fuel vmFuel = .ok res) :
    verifyPureProof Ob.top.raw Ob.nat.raw pt.raw (Mor.numeral res.val).raw res.rawProof =
      some ⟨⟨res.hRaw ▸ res.proof.wf, res.hRaw ▸ res.hPure⟩⟩ := by
  let _ := h
  have hWf : WfProof res.rawProof Ob.top.raw Ob.nat.raw pt.raw (Mor.numeral res.val).raw := by
    rw [← res.hRaw]; exact res.proof.wf
  have hP : res.rawProof.isPure = true := by
    rw [← res.hRaw]; exact res.hPure
  exact verifyPureProof_complete hWf hP

-- ============================================================
-- Section 5c: Zero-Axiom Core-Fragment Sufficient-Fuel Termination
-- ============================================================

private theorem omega_legacy_mono_step
    {fuel₁ fuel₂ vm : Nat}
    {X Y : RawOb} {g : RawMor} {mono : RawProof} {vSyn vySyn : RawMor}
    (hgM : WfMor g X Y) (hmM : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (hPure : (RawMor.omega X Y g mono).isPure = true)
    (hSynWf : WfMor vSyn .top (.fib Y .top .omega (.chi X Y g mono) .true))
    (hSynP : vSyn.isPure = true)
    (vy : NormVal Y vySyn)
    (p₁ : RawEq .top Y (.comp .top (.fib Y .top .omega (.chi X Y g mono) .true) Y
      (.pi1 Y .top .omega (.chi X Y g mono) .true) vSyn) vySyn)
    (ihNormVm : ∀ {dom' cod' : RawOb} (g' : RawMor) (hw' : WfMor g' dom' cod') (hgP' : g'.isPure = true)
      {uSyn : RawMor} (u : NormVal dom' uSyn) {r' : Except ReadbackError (NormRes dom' cod' g' uSyn)},
      r' ≠ .error .outOfFuel →
      evalNorm fuel₁ vm g' hw' hgP' u = r' → evalNorm fuel₂ vm g' hw' hgP' u = r')
    {r : Except ReadbackError (NormRes (.fib Y .top .omega (.chi X Y g mono) .true) X (.omega X Y g mono) vSyn)}
    (hr : r ≠ .error .outOfFuel)
    (h :
      (let h1 := bool_and_left' hPure
       let h2 := bool_and_left' h1
       let hX := bool_and_left' h2
       let hY := bool_and_right' h2
       let hgP := bool_and_right' h1
       let hmP := bool_and_right' hPure
       let hFibP : (RawOb.fib Y .top .omega (.chi X Y g mono) .true).isPure = true :=
         bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY rfl) rfl) hPure) rfl
       let cand := RawMor.comp .top (.fib Y .top .omega (.chi X Y g mono) .true) X (.omega X Y g mono) vSyn
       let hCand : WfMor cand .top X := .comp (.omega hgM hmM) hSynWf
       let hCandP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hFibP) hX) hPure) hSynP
       let hObX := (wfMor_obs hgM).1
       match extractNormValFromVM vm X hObX hX cand with
       | .error e => .error e
       | .ok ⟨_, vx⟩ =>
         match evalNorm fuel₁ vm g hgM hgP vx with
         | .error e => .error e
         | .ok rG =>
           match normValEqProof rG.val vy with
           | none => .error (.proofCheckFailed "omega: f(witness) /= target")
           | some peq =>
             let s₁ := reSym (reAss hgM (.omega hgM hmM) hSynWf rfl hFibP hX hY hgP hPure hSynP)
             let s₂ := reCongL (reOmegaFactor hgM hmM hX hY hgP hmP) hSynWf rfl hFibP hSynP
             let pPi1ToGx := reTrans p₁ (reSym (reTrans rG.eq peq))
             let eqBoth := reTrans (reTrans s₁ s₂) pPi1ToGx
             let finalP := reToMonic hgM hCand vx.wfSyn hmM hX hY hgP hCandP vx.pureSyn hmP eqBoth
             .ok (castNormRes rfl rfl rfl ⟨_, vx, finalP⟩)) = r) :
    (let h1 := bool_and_left' hPure
     let h2 := bool_and_left' h1
     let hX := bool_and_left' h2
     let hY := bool_and_right' h2
     let hgP := bool_and_right' h1
     let hmP := bool_and_right' hPure
     let hFibP : (RawOb.fib Y .top .omega (.chi X Y g mono) .true).isPure = true :=
       bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY rfl) rfl) hPure) rfl
     let cand := RawMor.comp .top (.fib Y .top .omega (.chi X Y g mono) .true) X (.omega X Y g mono) vSyn
     let hCand : WfMor cand .top X := .comp (.omega hgM hmM) hSynWf
     let hCandP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hFibP) hX) hPure) hSynP
     let hObX := (wfMor_obs hgM).1
     match extractNormValFromVM vm X hObX hX cand with
     | .error e => .error e
     | .ok ⟨_, vx⟩ =>
       match evalNorm fuel₂ vm g hgM hgP vx with
       | .error e => .error e
       | .ok rG =>
         match normValEqProof rG.val vy with
         | none => .error (.proofCheckFailed "omega: f(witness) /= target")
         | some peq =>
           let s₁ := reSym (reAss hgM (.omega hgM hmM) hSynWf rfl hFibP hX hY hgP hPure hSynP)
           let s₂ := reCongL (reOmegaFactor hgM hmM hX hY hgP hmP) hSynWf rfl hFibP hSynP
           let pPi1ToGx := reTrans p₁ (reSym (reTrans rG.eq peq))
           let eqBoth := reTrans (reTrans s₁ s₂) pPi1ToGx
           let finalP := reToMonic hgM hCand vx.wfSyn hmM hX hY hgP hCandP vx.pureSyn hmP eqBoth
           .ok (castNormRes rfl rfl rfl ⟨_, vx, finalP⟩)) = r := by
  dsimp only at h ⊢
  cases hEx : extractNormValFromVM vm X (wfMor_obs hgM).1
      (bool_and_left' (bool_and_left' (bool_and_left' hPure))) _ with
  | error _ => rw [hEx] at h; (try simp only at h ⊢); exact h
  | ok xRes =>
    rw [hEx] at h
    rcases xRes with ⟨vxSyn, vx⟩
    simp only at h ⊢
    cases hG : evalNorm fuel₁ vm g hgM (bool_and_right' (bool_and_left' hPure)) vx with
    | error _ =>
      rw [hG] at h; dsimp only at h; cases h
      rw [ihNormVm g hgM (bool_and_right' (bool_and_left' hPure)) vx (except_ne_outOfFuel hr) hG]
    | ok _ =>
      rw [hG] at h; dsimp only at h
      rw [ihNormVm g hgM (bool_and_right' (bool_and_left' hPure)) vx (by intro c; cases c) hG]
      exact h

private theorem imDescParam_tier2_mono_step
    {fuel₁ fuel₂ vm : Nat}
    {P E B Z : RawOb} {pr f : RawMor} {hResp : RawProof}
    {vSyn pSyn vimSyn vbSyn : RawMor}
    (hPOb : WfOb P) (hZOb : WfOb Z)
    (hPrM : WfMor pr E B) (hfM : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (hPure : (RawMor.imDescParam P E B Z pr f hResp).isPure = true)
    (hSynWf : WfMor vSyn .top (rawProd P (rawImComp E B pr))) (hSynP : vSyn.isPure = true)
    (hVimWf : WfMor vimSyn .top (rawImComp E B pr)) (hVimP : vimSyn.isPure = true)
    (vp : NormVal P pSyn) (vb : NormVal B vbSyn)
    (pFst : RawEq .top P (.comp .top (rawProd P (rawImComp E B pr)) P
      (.pi1 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) pSyn)
    (pSnd : RawEq .top (rawImComp E B pr) (.comp .top (rawProd P (rawImComp E B pr)) (rawImComp E B pr)
      (.pi2 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) vimSyn)
    (qB : RawEq .top B (.comp .top (rawImComp E B pr) B (.pi1 B .top .omega (.im E B pr) .true) vimSyn) vbSyn)
    (ihNormVm : ∀ {dom' cod' : RawOb} (g' : RawMor) (hw' : WfMor g' dom' cod') (hgP' : g'.isPure = true)
      {uSyn : RawMor} (u : NormVal dom' uSyn) {r' : Except ReadbackError (NormRes dom' cod' g' uSyn)},
      r' ≠ .error .outOfFuel →
      evalNorm fuel₁ vm g' hw' hgP' u = r' → evalNorm fuel₂ vm g' hw' hgP' u = r')
    {r : Except ReadbackError (NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn)}
    (hr : r ≠ .error .outOfFuel)
    (h :
      (let hRespP := bool_and_right' hPure
       let h1 := bool_and_left' hPure
       let hfP := bool_and_right' h1
       let h2 := bool_and_left' h1
       let hPrP := bool_and_right' h2
       let h3 := bool_and_left' h2
       let hZP := bool_and_right' h3
       let h4 := bool_and_left' h3
       let hBP := bool_and_right' h4
       let h5 := bool_and_left' h4
       let hPP := bool_and_left' h5
       let hEP := bool_and_right' h5
       let hE := (wfMor_obs hPrM).1
       let witExpr := Protop.VM.Expr.fst (.app (.snd (.thd4 (.app (Protop.VM.compileRawMor true vimSyn) .unit))) .unit)
       match Protop.VM.runFuel vm witExpr with
       | .error .outOfFuel => .error (.vmError "out of fuel")
       | .error (.unboundVar _) => .error (.vmError "unbound variable")
       | .error (.typeError msg) => .error (.vmError msg)
       | .ok (vE, _) =>
         match valToNormVal E hE hEP vE with
         | .error err => .error err
         | .ok ⟨_, ve⟩ =>
           match evalNorm fuel₁ vm pr hPrM hPrP ve with
           | .error err => .error err
           | .ok rPr =>
             match normValEqProof rPr.val vb with
             | none => .error (.proofCheckFailed "imDescParam: witness image /= point")
             | some pEqB =>
               let eqIm := mkImDescParamTier2Eq hE hPrM hEP hBP hPrP hVimWf hVimP ve qB (reTrans rPr.eq pEqB)
               let vPE := mkProdPairVal hPOb hE hPP hEP vp ve
               match evalNorm fuel₁ vm f hfM hfP vPE with
               | .error e => .error e
               | .ok rF =>
                 .ok (castNormRes rfl rfl rfl
                   (mkImDescParamRes hPOb hE hZOb hPrM hfM hRespWf hPP hEP hBP hZP hPrP hfP hRespP
                     hSynWf hSynP vp ve pFst pSnd eqIm rF))) = r) :
    (let hRespP := bool_and_right' hPure
     let h1 := bool_and_left' hPure
     let hfP := bool_and_right' h1
     let h2 := bool_and_left' h1
     let hPrP := bool_and_right' h2
     let h3 := bool_and_left' h2
     let hZP := bool_and_right' h3
     let h4 := bool_and_left' h3
     let hBP := bool_and_right' h4
     let h5 := bool_and_left' h4
     let hPP := bool_and_left' h5
     let hEP := bool_and_right' h5
     let hE := (wfMor_obs hPrM).1
     let witExpr := Protop.VM.Expr.fst (.app (.snd (.thd4 (.app (Protop.VM.compileRawMor true vimSyn) .unit))) .unit)
     match Protop.VM.runFuel vm witExpr with
     | .error .outOfFuel => .error (.vmError "out of fuel")
     | .error (.unboundVar _) => .error (.vmError "unbound variable")
     | .error (.typeError msg) => .error (.vmError msg)
     | .ok (vE, _) =>
       match valToNormVal E hE hEP vE with
       | .error err => .error err
       | .ok ⟨_, ve⟩ =>
         match evalNorm fuel₂ vm pr hPrM hPrP ve with
         | .error err => .error err
         | .ok rPr =>
           match normValEqProof rPr.val vb with
           | none => .error (.proofCheckFailed "imDescParam: witness image /= point")
           | some pEqB =>
             let eqIm := mkImDescParamTier2Eq hE hPrM hEP hBP hPrP hVimWf hVimP ve qB (reTrans rPr.eq pEqB)
             let vPE := mkProdPairVal hPOb hE hPP hEP vp ve
             match evalNorm fuel₂ vm f hfM hfP vPE with
             | .error e => .error e
             | .ok rF =>
               .ok (castNormRes rfl rfl rfl
                 (mkImDescParamRes hPOb hE hZOb hPrM hfM hRespWf hPP hEP hBP hZP hPrP hfP hRespP
                   hSynWf hSynP vp ve pFst pSnd eqIm rF))) = r := by
  dsimp only at h ⊢
  cases hRun : Protop.VM.runFuel vm _ with
  | error e => rw [hRun] at h; cases e <;> ((try simp only at h ⊢); exact h)
  | ok vPair =>
    rw [hRun] at h
    rcases vPair with ⟨vE, _⟩
    simp only at h ⊢
    cases hV2N : valToNormVal E (wfMor_obs hPrM).1
        (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' hPure)))))) vE with
    | error _ => rw [hV2N] at h; (try simp only at h ⊢); exact h
    | ok vePair =>
      rw [hV2N] at h
      rcases vePair with ⟨_, ve⟩
      simp only at h ⊢
      cases hPr : evalNorm fuel₁ vm pr hPrM
          (bool_and_right' (bool_and_left' (bool_and_left' hPure))) ve with
      | error _ =>
        rw [hPr] at h; dsimp only at h; cases h
        rw [ihNormVm pr hPrM (bool_and_right' (bool_and_left' (bool_and_left' hPure))) ve (except_ne_outOfFuel hr) hPr]
      | ok rPr =>
        rw [hPr] at h; simp only at h
        rw [ihNormVm pr hPrM (bool_and_right' (bool_and_left' (bool_and_left' hPure))) ve (by intro c; cases c) hPr]
        simp only
        cases hEqB : normValEqProof rPr.val vb with
        | none => rw [hEqB] at h; (try simp only at h ⊢); exact h
        | some _ =>
          rw [hEqB] at h; simp only at h ⊢
          cases hF₁ : evalNorm fuel₁ vm f hfM
              (bool_and_right' (bool_and_left' hPure)) (mkProdPairVal _ _ _ _ vp ve) with
          | error _ =>
            rw [hF₁] at h; dsimp only at h; cases h
            rw [ihNormVm f hfM (bool_and_right' (bool_and_left' hPure)) (mkProdPairVal _ _ _ _ vp ve)
              (except_ne_outOfFuel hr) hF₁]
          | ok _ =>
            rw [hF₁] at h; dsimp only at h
            rw [ihNormVm f hfM (bool_and_right' (bool_and_left' hPure)) (mkProdPairVal _ _ _ _ vp ve)
              (by intro c; cases c) hF₁]
            exact h

private theorem imDescParam_legacy_mono_step
    {fuel₁ fuel₂ vm : Nat}
    {P E B Z : RawOb} {pr f : RawMor} {hResp : RawProof}
    {vSyn pSyn vimSyn vbSyn : RawMor}
    (hPOb : WfOb P) (hZOb : WfOb Z)
    (hPrM : WfMor pr E B) (hfM : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (hPure : (RawMor.imDescParam P E B Z pr f hResp).isPure = true)
    (hSynWf : WfMor vSyn .top (rawProd P (rawImComp E B pr))) (hSynP : vSyn.isPure = true)
    (hVimWf : WfMor vimSyn .top (rawImComp E B pr)) (hVimP : vimSyn.isPure = true)
    (vp : NormVal P pSyn) (vb : NormVal B vbSyn)
    (pFst : RawEq .top P (.comp .top (rawProd P (rawImComp E B pr)) P
      (.pi1 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) pSyn)
    (pSnd : RawEq .top (rawImComp E B pr) (.comp .top (rawProd P (rawImComp E B pr)) (rawImComp E B pr)
      (.pi2 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr))) vSyn) vimSyn)
    (qB : RawEq .top B (.comp .top (rawImComp E B pr) B (.pi1 B .top .omega (.im E B pr) .true) vimSyn) vbSyn)
    (ihNormVm : ∀ {dom' cod' : RawOb} (g' : RawMor) (hw' : WfMor g' dom' cod') (hgP' : g'.isPure = true)
      {uSyn : RawMor} (u : NormVal dom' uSyn) {r' : Except ReadbackError (NormRes dom' cod' g' uSyn)},
      r' ≠ .error .outOfFuel →
      evalNorm fuel₁ vm g' hw' hgP' u = r' → evalNorm fuel₂ vm g' hw' hgP' u = r')
    {r : Except ReadbackError (NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn)}
    (hr : r ≠ .error .outOfFuel)
    (h :
      (let hRespP := bool_and_right' hPure
       let h1 := bool_and_left' hPure
       let hfP := bool_and_right' h1
       let h2 := bool_and_left' h1
       let hPrP := bool_and_right' h2
       let h3 := bool_and_left' h2
       let hZP := bool_and_right' h3
       let h4 := bool_and_left' h3
       let hBP := bool_and_right' h4
       let h5 := bool_and_left' h4
       let hPP := bool_and_left' h5
       let hEP := bool_and_right' h5
       let hE := (wfMor_obs hPrM).1
       let hIP := rawImComp_isPure E B pr hEP hBP hPrP
       let hLiftWf := rawImLift_wf hPrM
       let hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
       let finishImDescParam {veSyn : RawMor} (ve : NormVal E veSyn)
           (eqIm : RawEq .top (rawImComp E B pr) vimSyn
             (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn)) :
           Except ReadbackError (NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn) :=
         let vPE := mkProdPairVal hPOb hE hPP hEP vp ve
         match evalNorm fuel₁ vm f hfM hfP vPE with
         | .error e => .error e
         | .ok rF =>
           .ok (castNormRes rfl rfl rfl
             (mkImDescParamRes hPOb hE hZOb hPrM hfM hRespWf hPP hEP hBP hZP hPrP hfP hRespP
               hSynWf hSynP vp ve pFst pSnd eqIm rF))
       let tier2VM : Unit → Except ReadbackError (NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn) := fun () =>
         let witExpr := Protop.VM.Expr.fst (.app (.snd (.thd4 (.app (Protop.VM.compileRawMor true vimSyn) .unit))) .unit)
         match Protop.VM.runFuel vm witExpr with
         | .error .outOfFuel => .error (.vmError "out of fuel")
         | .error (.unboundVar _) => .error (.vmError "unbound variable")
         | .error (.typeError msg) => .error (.vmError msg)
         | .ok (vE, _) =>
           match valToNormVal E hE hEP vE with
           | .error err => .error err
           | .ok ⟨_, ve⟩ =>
             match evalNorm fuel₁ vm pr hPrM hPrP ve with
             | .error err => .error err
             | .ok rPr =>
               match normValEqProof rPr.val vb with
               | none => .error (.proofCheckFailed "imDescParam: witness image /= point")
               | some pEqB =>
                 let eqIm := mkImDescParamTier2Eq hE hPrM hEP hBP hPrP hVimWf hVimP ve qB (reTrans rPr.eq pEqB)
                 finishImDescParam ve eqIm
       match asImLiftComp? E B pr vimSyn with
       | some ⟨eSyn, ⟨hVimEq⟩⟩ =>
         let hVimWf' : WfMor (.comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn)
             .top (rawImComp E B pr) := hVimEq ▸ hVimWf
         let hESyn := (wfMor_comp_inv hVimWf').2.2.2
         let hVimP' : (RawMor.comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn).isPure = true :=
           hVimEq ▸ hVimP
         let hESynP : eSyn.isPure = true := bool_and_right' hVimP'
         match evalNorm fuel₁ vm eSyn hESyn hESynP .top with
         | .error e => .error e
         | .ok rE =>
           let eqE := reTrans (reSym (reRightId hESyn rfl hEP hESynP)) rE.eq
           let eqPre := reCongR hLiftWf hEP hIP hLiftP eqE
           let eqIm := castRawEq hVimEq.symm rfl eqPre
           finishImDescParam rE.val eqIm
       | none =>
         match eqOb? E .top with
         | none => tier2VM ()
         | some ⟨hETop⟩ =>
           match eqMor? vimSyn (rawImLift E B pr) with
           | none => tier2VM ()
           | some ⟨hVimLift⟩ =>
             let ⟨veTop, eqImTop⟩ := mkImDescParamTopEq hETop hVimLift hPrM hBP hPrP
             finishImDescParam veTop eqImTop) = r) :
    (let hRespP := bool_and_right' hPure
     let h1 := bool_and_left' hPure
     let hfP := bool_and_right' h1
     let h2 := bool_and_left' h1
     let hPrP := bool_and_right' h2
     let h3 := bool_and_left' h2
     let hZP := bool_and_right' h3
     let h4 := bool_and_left' h3
     let hBP := bool_and_right' h4
     let h5 := bool_and_left' h4
     let hPP := bool_and_left' h5
     let hEP := bool_and_right' h5
     let hE := (wfMor_obs hPrM).1
     let hIP := rawImComp_isPure E B pr hEP hBP hPrP
     let hLiftWf := rawImLift_wf hPrM
     let hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
     let finishImDescParam {veSyn : RawMor} (ve : NormVal E veSyn)
         (eqIm : RawEq .top (rawImComp E B pr) vimSyn
           (.comp .top E (rawImComp E B pr) (rawImLift E B pr) veSyn)) :
         Except ReadbackError (NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn) :=
       let vPE := mkProdPairVal hPOb hE hPP hEP vp ve
       match evalNorm fuel₂ vm f hfM hfP vPE with
       | .error e => .error e
       | .ok rF =>
         .ok (castNormRes rfl rfl rfl
           (mkImDescParamRes hPOb hE hZOb hPrM hfM hRespWf hPP hEP hBP hZP hPrP hfP hRespP
             hSynWf hSynP vp ve pFst pSnd eqIm rF))
     let tier2VM : Unit → Except ReadbackError (NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp) vSyn) := fun () =>
       let witExpr := Protop.VM.Expr.fst (.app (.snd (.thd4 (.app (Protop.VM.compileRawMor true vimSyn) .unit))) .unit)
       match Protop.VM.runFuel vm witExpr with
       | .error .outOfFuel => .error (.vmError "out of fuel")
       | .error (.unboundVar _) => .error (.vmError "unbound variable")
       | .error (.typeError msg) => .error (.vmError msg)
       | .ok (vE, _) =>
         match valToNormVal E hE hEP vE with
         | .error err => .error err
         | .ok ⟨_, ve⟩ =>
           match evalNorm fuel₂ vm pr hPrM hPrP ve with
           | .error err => .error err
           | .ok rPr =>
             match normValEqProof rPr.val vb with
             | none => .error (.proofCheckFailed "imDescParam: witness image /= point")
             | some pEqB =>
               let eqIm := mkImDescParamTier2Eq hE hPrM hEP hBP hPrP hVimWf hVimP ve qB (reTrans rPr.eq pEqB)
               finishImDescParam ve eqIm
     match asImLiftComp? E B pr vimSyn with
     | some ⟨eSyn, ⟨hVimEq⟩⟩ =>
       let hVimWf' : WfMor (.comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn)
           .top (rawImComp E B pr) := hVimEq ▸ hVimWf
       let hESyn := (wfMor_comp_inv hVimWf').2.2.2
       let hVimP' : (RawMor.comp .top E (rawImComp E B pr) (rawImLift E B pr) eSyn).isPure = true :=
         hVimEq ▸ hVimP
       let hESynP : eSyn.isPure = true := bool_and_right' hVimP'
       match evalNorm fuel₂ vm eSyn hESyn hESynP .top with
       | .error e => .error e
       | .ok rE =>
         let eqE := reTrans (reSym (reRightId hESyn rfl hEP hESynP)) rE.eq
         let eqPre := reCongR hLiftWf hEP hIP hLiftP eqE
         let eqIm := castRawEq hVimEq.symm rfl eqPre
         finishImDescParam rE.val eqIm
     | none =>
       match eqOb? E .top with
       | none => tier2VM ()
       | some ⟨hETop⟩ =>
         match eqMor? vimSyn (rawImLift E B pr) with
         | none => tier2VM ()
         | some ⟨hVimLift⟩ =>
           let ⟨veTop, eqImTop⟩ := mkImDescParamTopEq hETop hVimLift hPrM hBP hPrP
           finishImDescParam veTop eqImTop) = r := by
  dsimp only at h ⊢
  cases hIm : asImLiftComp? E B pr vimSyn with
  | some p =>
    rw [hIm] at h
    rcases p with ⟨eSyn, ⟨_⟩⟩
    simp only at h ⊢
    cases hE₁ : evalNorm fuel₁ vm eSyn _ _ .top with
    | error _ =>
      rw [hE₁] at h; dsimp only at h; cases h
      rw [ihNormVm eSyn _ _ .top (except_ne_outOfFuel hr) hE₁]
    | ok rE =>
      rw [hE₁] at h; dsimp only at h
      rw [ihNormVm eSyn _ _ .top (by intro c; cases c) hE₁]
      dsimp only
      cases hF₁ : evalNorm fuel₁ vm f hfM
          (bool_and_right' (bool_and_left' hPure)) (mkProdPairVal _ _ _ _ vp rE.val) with
      | error _ =>
        rw [hF₁] at h; dsimp only at h; cases h
        rw [ihNormVm f hfM (bool_and_right' (bool_and_left' hPure)) (mkProdPairVal _ _ _ _ vp rE.val)
          (except_ne_outOfFuel hr) hF₁]
      | ok _ =>
        rw [hF₁] at h; dsimp only at h
        rw [ihNormVm f hfM (bool_and_right' (bool_and_left' hPure)) (mkProdPairVal _ _ _ _ vp rE.val)
          (by intro c; cases c) hF₁]
        exact h
  | none =>
    rw [hIm] at h; simp only at h ⊢
    cases hEO : eqOb? E .top with
    | some _ =>
      rw [hEO] at h; simp only at h ⊢
      cases hVL : eqMor? vimSyn (rawImLift E B pr) with
      | some _ =>
        rw [hVL] at h; simp only at h ⊢
        cases hF₁ : evalNorm fuel₁ vm f hfM (bool_and_right' (bool_and_left' hPure)) _ with
        | error _ =>
          rw [hF₁] at h; dsimp only at h; cases h
          rw [ihNormVm f hfM (bool_and_right' (bool_and_left' hPure)) _ (except_ne_outOfFuel hr) hF₁]
        | ok _ =>
          rw [hF₁] at h; dsimp only at h
          rw [ihNormVm f hfM (bool_and_right' (bool_and_left' hPure)) _ (by intro c; cases c) hF₁]
          exact h
      | none =>
        rw [hVL] at h; simp only at h ⊢
        exact imDescParam_tier2_mono_step hPOb hZOb hPrM hfM hRespWf hPure hSynWf hSynP
          hVimWf hVimP vp vb pFst pSnd qB ihNormVm hr h
    | none =>
      rw [hEO] at h; simp only at h ⊢
      exact imDescParam_tier2_mono_step hPOb hZOb hPrM hfM hRespWf hPure hSynWf hSynP
        hVimWf hVimP vp vb pFst pSnd qB ihNormVm hr h

private theorem eval_fuel_mono_aux : ∀ fuel₁ fuel₂ : Nat, fuel₁ ≤ fuel₂ →
    (∀ vmFuel {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod)
        (hfP : f.isPure = true) {vSyn : RawMor} (v : NormVal dom vSyn)
        {r : Except ReadbackError (NormRes dom cod f vSyn)},
        r ≠ .error .outOfFuel →
        evalNorm fuel₁ vmFuel f hw hfP v = r →
        evalNorm fuel₂ vmFuel f hw hfP v = r) ∧
    (∀ vmFuel (X : RawOb) (z s : RawMor) (hz : WfMor z .top X) (hs : WfMor s X X)
        (hX : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true)
        (n : Nat) {r : Except ReadbackError (NormRes .nat X (.natRec X z s) (rawNumeral n))},
        r ≠ .error .outOfFuel →
        evalNatRec fuel₁ vmFuel X z s hz hs hX hzP hsP n = r →
        evalNatRec fuel₂ vmFuel X z s hz hs hX hzP hsP n = r) ∧
    (∀ vmFuel (k d : Nat)
        {r : Except ReadbackError (NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw
          (rawPair .top .nat .nat (rawNumeral k) (rawNumeral d)))},
        r ≠ .error .outOfFuel →
        evalDivModSucc fuel₁ vmFuel k d = r →
        evalDivModSucc fuel₂ vmFuel k d = r) ∧
    (∀ vmFuel {Y : RawOb} {pred vSyn : RawMor}
        (vFib : NormVal (.fib Y .top .omega pred .true) vSyn)
        {r : Except ReadbackError OmegaWit},
        r ≠ .error .outOfFuel →
        extractFibOmegaWitness fuel₁ vmFuel vFib = r →
        extractFibOmegaWitness fuel₂ vmFuel vFib = r) ∧
    (∀ vmFuel {dom cod : RawOb} {lhs rhs vSyn : RawMor}
        (p : RawProof) (hp : WfProof p dom cod lhs rhs) (hpP : p.isPure = true)
        (v : NormVal dom vSyn) (obs : OmegaObs cod) (dir : Bool) (w : OmegaWit)
        {r : Except ReadbackError OmegaWit},
        r ≠ .error .outOfFuel →
        evalProofObs fuel₁ vmFuel p hp hpP v obs dir w = r →
        evalProofObs fuel₂ vmFuel p hp hpP v obs dir w = r) ∧
    (∀ vmFuel {Y Z : RawOb} {f y₁Syn y₂Syn : RawMor}
        (hf : WfMor f Y Z) (hfP : f.isPure = true)
        (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
        (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y) (obs : OmegaObs Z) (dir : Bool) (w : OmegaWit)
        {r : Except ReadbackError OmegaWit},
        r ≠ .error .outOfFuel →
        transportObsPt fuel₁ vmFuel hf hfP v₁ v₂ eq plan obs dir w = r →
        transportObsPt fuel₂ vmFuel hf hfP v₁ v₂ eq plan obs dir w = r) ∧
    (∀ vmFuel {Y : RawOb} (plan : ObsEq Y) (obs : OmegaObs Y) (dir : Bool) (w : OmegaWit)
        {r : Except ReadbackError OmegaWit},
        r ≠ .error .outOfFuel →
        evalObsEq fuel₁ vmFuel plan obs dir w = r →
        evalObsEq fuel₂ vmFuel plan obs dir w = r)
  | 0, _, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro vmFuel dom cod f hw hfP vSyn v r hr h; dsimp only [evalNorm] at h; exact False.elim (hr h.symm)
    · intro vmFuel X z s hz hs hX hzP hsP n r hr h; dsimp only [evalNatRec] at h; exact False.elim (hr h.symm)
    · intro vmFuel k d r hr h; dsimp only [evalDivModSucc] at h; exact False.elim (hr h.symm)
    · intro vmFuel Y pred vSyn vFib r hr h; dsimp only [extractFibOmegaWitness] at h; exact False.elim (hr h.symm)
    · intro vmFuel dom cod lhs rhs vSyn p hp hpP v obs dir w r hr h; dsimp only [evalProofObs] at h; exact False.elim (hr h.symm)
    · intro vmFuel Y Z f y₁Syn y₂Syn hf hfP v₁ v₂ eq plan obs dir w r hr h; dsimp only [transportObsPt] at h; exact False.elim (hr h.symm)
    · intro vmFuel Y plan obs dir w r hr h; dsimp only [evalObsEq] at h; exact False.elim (hr h.symm)
  | fuel₁ + 1, 0, hle =>
    False.elim (Nat.not_succ_le_zero fuel₁ hle)
  | fuel₁ + 1, fuel₂ + 1, hle =>
    let ih := eval_fuel_mono_aux fuel₁ fuel₂ (Nat.le_of_succ_le_succ hle)
    let ihNorm := ih.1
    let ihRec := ih.2.1
    let ihDiv := ih.2.2.1
    let ihExt := ih.2.2.2.1
    let ihProof := ih.2.2.2.2.1
    let ihTrans := ih.2.2.2.2.2.1
    let ihObsEq := ih.2.2.2.2.2.2
    ⟨fun vmFuel dom cod f hw hfP vSyn v r hr h => by
      dsimp only [evalNorm] at h ⊢
      cases hDm : matchDivModFast? f dom cod with
      | some p =>
        rw [hDm] at h
        rcases p with ⟨⟨hDom, hCod, hfDm⟩⟩
        cases hDom
        dsimp only at h ⊢
        cases v with
        | fib _ _ _ _ _ _ _ _ _ v₁ v₂ p₁ p₂ _ =>
          cases v₁ with
          | nat k =>
            cases v₂ with
            | nat d =>
              simp only at h ⊢
              cases hD₁ : evalDivModSucc fuel₁ vmFuel k d with
              | error e =>
                rw [hD₁] at h; dsimp only at h; cases h
                rw [ihDiv vmFuel k d (except_ne_outOfFuel hr) hD₁]
              | ok resDiv =>
                rw [hD₁] at h; dsimp only at h
                rw [ihDiv vmFuel k d (by intro c; cases c) hD₁]
                exact h
      | none =>
        rw [hDm] at h
        dsimp only at h ⊢
        cases f with
        | id _ => exact h
        | comp _ _ _ g hM =>
          dsimp only at h ⊢
          rcases wfMor_comp_inv hw with ⟨rfl, rfl, hgM, hhM⟩
          cases hH : evalNorm fuel₁ vmFuel hM hhM (bool_and_right' hfP) v with
          | error e =>
            rw [hH] at h; dsimp only at h; cases h
            have hH₂ := ihNorm vmFuel hM hhM (bool_and_right' hfP) v (except_ne_outOfFuel hr) hH
            rw [hH₂]
          | ok rh =>
            rw [hH] at h; dsimp only at h
            have hH₂ := ihNorm vmFuel hM hhM (bool_and_right' hfP) v (by intro c; cases c) hH
            rw [hH₂]
            dsimp only
            cases hG : evalNorm fuel₁ vmFuel g hgM (bool_and_right' (bool_and_left' hfP)) rh.val with
            | error e =>
              rw [hG] at h; dsimp only at h; cases h
              have hG₂ := ihNorm vmFuel g hgM (bool_and_right' (bool_and_left' hfP)) rh.val (except_ne_outOfFuel hr) hG
              rw [hG₂]
            | ok rg =>
              rw [hG] at h; dsimp only at h
              have hG₂ := ihNorm vmFuel g hgM (bool_and_right' (bool_and_left' hfP)) rh.val (by intro c; cases c) hG
              rw [hG₂]
              exact h
        | bang _ => exact h
        | pi1 _ _ _ _ _ =>
          dsimp only at h ⊢
          rcases wfMor_pi1_inv hw with ⟨rfl, rfl, _, _⟩
          cases v with
          | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
        | pi2 _ _ _ _ _ =>
          dsimp only at h ⊢
          rcases wfMor_pi2_inv hw with ⟨rfl, rfl, _, _⟩
          cases v with
          | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
        | fib _ _ S _ f₀ g₀ u w _ =>
          dsimp only at h ⊢
          rcases wfMor_fib_inv hw with ⟨rfl, rfl, hf₀, hg₀, huM, hwM, hqM⟩
          cases hU : evalNorm fuel₁ vmFuel u huM
              (bool_and_right' (bool_and_left' (bool_and_left' hfP))) v with
          | error e =>
            rw [hU] at h; dsimp only at h; cases h
            have hU₂ := ihNorm vmFuel u huM
              (bool_and_right' (bool_and_left' (bool_and_left' hfP))) v (except_ne_outOfFuel hr) hU
            rw [hU₂]
          | ok ru =>
            rw [hU] at h; dsimp only at h
            have hU₂ := ihNorm vmFuel u huM
              (bool_and_right' (bool_and_left' (bool_and_left' hfP))) v (by intro c; cases c) hU
            rw [hU₂]
            dsimp only
            cases hW : evalNorm fuel₁ vmFuel w hwM
                (bool_and_right' (bool_and_left' hfP)) v with
            | error e =>
              rw [hW] at h; dsimp only at h; cases h
              have hW₂ := ihNorm vmFuel w hwM
                (bool_and_right' (bool_and_left' hfP)) v (except_ne_outOfFuel hr) hW
              rw [hW₂]
            | ok rwM =>
              rw [hW] at h; dsimp only at h
              have hW₂ := ihNorm vmFuel w hwM
                (bool_and_right' (bool_and_left' hfP)) v (by intro c; cases c) hW
              rw [hW₂]
              exact h
        | eval X Y =>
          dsimp only at h ⊢
          rcases wfMor_eval_inv hw with ⟨rfl, rfl, hXOb, _⟩
          cases v with
          | fib _ _ _ _ _ _ _ _ _ vf va _ _ _ =>
            cases vf with
            | exp _ _ _ _ _ hPEnv envVal body hWfBody hPureBody =>
              exact mapNormRes_mono_nonFuel hr
                (fun _ hr' h' => ihNorm vmFuel body hWfBody hPureBody _ hr' h') h
        | curry _ _ _ _ => exact h
        | zero => exact h
        | suc => exact h
        | natRec X z s =>
          dsimp only at h ⊢
          let inv := wfMor_natRec_inv hw
          cases hV : (inv.1 ▸ v : NormVal .nat vSyn) with
          | nat n =>
            rw [hV] at h
            dsimp only at h ⊢
            cases hR : evalNatRec fuel₁ vmFuel X z s inv.2.2.1 inv.2.2.2
                (bool_and_left' (bool_and_left' hfP))
                (bool_and_right' (bool_and_left' hfP))
                (bool_and_right' hfP) n with
            | error e =>
              rw [hR] at h; dsimp only at h; cases h
              rw [ihRec vmFuel X z s inv.2.2.1 inv.2.2.2
                (bool_and_left' (bool_and_left' hfP))
                (bool_and_right' (bool_and_left' hfP))
                (bool_and_right' hfP) n (except_ne_outOfFuel hr) hR]
            | ok resRec =>
              rw [hR] at h; dsimp only at h
              rw [ihRec vmFuel X z s inv.2.2.1 inv.2.2.2
                (bool_and_left' (bool_and_left' hfP))
                (bool_and_right' (bool_and_left' hfP))
                (bool_and_right' hfP) n (by intro c; cases c) hR]
              exact h
        | true => exact h
        | chi _ _ _ _ => exact h
        | omega X Y g mono =>
          dsimp only at h ⊢
          cases hAsId : asIdMor? g with
          | some p => rw [hAsId] at h; exact h
          | none =>
            rw [hAsId] at h
            dsimp only at h ⊢
            rcases wfMor_omega_inv hw with ⟨rfl, rfl, hgM, hmM⟩
            cases v with
            | fib _ _ _ _ _ _ _ hSynWf hSynP vy _ p₁ _ compat =>
              dsimp only at h ⊢
              cases compat with
              | none =>
                exact omega_legacy_mono_step hgM hmM hfP hSynWf hSynP vy p₁ (ihNorm vmFuel) hr h
              | proof _ _ _ _ _ _ _ _ _ _ _ | obs _ =>
                try dsimp only at h ⊢
                simp only at h ⊢
                cases vmFuel with
                | zero =>
                  exact bindEx_mono_nonFuel hr
                    (fun _ hr' h' => ihExt 0 _ hr' h')
                    (fun _ _ hk => hk) h
                | succ vmF =>
                  refine orElseNonFuel_mono hr
                    (fun _ hr' h' => bindEx_mono_nonFuel hr'
                      (fun _ hr'' h'' => ihExt (vmF + 1) _ hr'' h'')
                      (fun _ _ hk => hk) h')
                    (fun hL => omega_legacy_mono_step hgM hmM hfP hSynWf hSynP vy p₁ (ihNorm (vmF + 1)) hr hL) h
        | im _ _ _ => exact h
        | imDescParam P E B Z pr f hResp =>
          dsimp only at h ⊢
          rcases wfMor_imDescParam_inv hw with ⟨rfl, rfl, hPOb, hZOb, hPrM, hfM, hRespP⟩
          cases v with
          | fib _ _ _ _ _ _ _ hSynWf hSynP vp vim pFst pSnd _ =>
            dsimp only at h ⊢
            cases vim with
            | fib _ _ _ _ _ _ _ hVimWf hVimP vb _ qB _ innerCompat =>
              try dsimp only at h ⊢
              cases innerCompat with
              | none =>
                exact imDescParam_legacy_mono_step hPOb hZOb hPrM hfM hRespP hfP
                  hSynWf hSynP hVimWf hVimP vp vb pFst pSnd qB (ihNorm vmFuel) hr h
              | proof _ _ _ _ _ _ _ _ _ _ _ | obs _ =>
                try dsimp only at h ⊢
                simp only at h ⊢
                cases vmFuel with
                | zero =>
                  refine bindEx_mono_nonFuel hr (fun _ hr' h' => ihExt 0 _ hr' h')
                    (fun _ _ => bindOptEx_mono_nonFuel fun p _ hk => ?_) h
                  rcases p with ⟨eSyn, ve', _, _⟩
                  dsimp only at hk ⊢
                  cases hF₁ : evalNorm fuel₁ 0 f hfM
                      (bool_and_right' (bool_and_left' hfP)) (mkProdPairVal _ _ _ _ vp ve') with
                  | error e =>
                    rw [hF₁] at hk; dsimp only at hk; cases hk
                    have hF₂ := ihNorm 0 f hfM
                      (bool_and_right' (bool_and_left' hfP)) (mkProdPairVal _ _ _ _ vp ve') (except_ne_outOfFuel hr) hF₁
                    rw [hF₂]
                  | ok rF =>
                    rw [hF₁] at hk; dsimp only at hk
                    have hF₂ := ihNorm 0 f hfM
                      (bool_and_right' (bool_and_left' hfP)) (mkProdPairVal _ _ _ _ vp ve') (by intro c; cases c) hF₁
                    rw [hF₂]
                    exact hk
                | succ vmF =>
                  refine orElseNonFuel_mono hr
                    (fun r' hr' h' => bindEx_mono_nonFuel hr'
                      (fun _ hr'' h'' => ihExt (vmF + 1) _ hr'' h'')
                      (fun _ _ => bindOptEx_mono_nonFuel fun p _ hk => by
                        rcases p with ⟨eSyn, ve', _, _⟩
                        dsimp only at hk ⊢
                        cases hF₁ : evalNorm fuel₁ (vmF + 1) f hfM
                            (bool_and_right' (bool_and_left' hfP)) (mkProdPairVal _ _ _ _ vp ve') with
                        | error e =>
                          rw [hF₁] at hk; dsimp only at hk; cases hk
                          have hF₂ := ihNorm (vmF + 1) f hfM
                            (bool_and_right' (bool_and_left' hfP)) (mkProdPairVal _ _ _ _ vp ve') (except_ne_outOfFuel hr') hF₁
                          rw [hF₂]
                        | ok rF =>
                          rw [hF₁] at hk; dsimp only at hk
                          have hF₂ := ihNorm (vmF + 1) f hfM
                            (bool_and_right' (bool_and_left' hfP)) (mkProdPairVal _ _ _ _ vp ve') (by intro c; cases c) hF₁
                          rw [hF₂]
                          exact hk) h')
                    (fun hL => imDescParam_legacy_mono_step hPOb hZOb hPrM hfM hRespP hfP
                      hSynWf hSynP hVimWf hVimP vp vb pFst pSnd qB (ihNorm (vmF + 1)) hr hL) h,
     fun vmFuel X z s hz hs hX hzP hsP n r hr h => by
      dsimp only [evalNatRec] at h ⊢
      cases n with
      | zero =>
        simp only at h ⊢
        cases hZ : evalNorm fuel₁ vmFuel z hz hzP .top with
        | error e =>
          rw [hZ] at h; dsimp only at h; cases h
          rw [ihNorm vmFuel z hz hzP .top (except_ne_outOfFuel hr) hZ]
        | ok resZ =>
          rw [hZ] at h; dsimp only at h
          rw [ihNorm vmFuel z hz hzP .top (by intro c; cases c) hZ]
          exact h
      | succ k =>
        simp only at h ⊢
        cases hK : evalNatRec fuel₁ vmFuel X z s hz hs hX hzP hsP k with
        | error e =>
          rw [hK] at h; dsimp only at h; cases h
          rw [ihRec vmFuel X z s hz hs hX hzP hsP k (except_ne_outOfFuel hr) hK]
        | ok resK =>
          rw [hK] at h; dsimp only at h
          rw [ihRec vmFuel X z s hz hs hX hzP hsP k (by intro c; cases c) hK]
          dsimp only
          cases hS : evalNorm fuel₁ vmFuel s hs hsP resK.val with
          | error e =>
            rw [hS] at h; dsimp only at h; cases h
            rw [ihNorm vmFuel s hs hsP resK.val (except_ne_outOfFuel hr) hS]
          | ok resNext =>
            rw [hS] at h; dsimp only at h
            rw [ihNorm vmFuel s hs hsP resK.val (by intro c; cases c) hS]
            exact h,
     fun vmFuel k d r hr h => by
      dsimp only [evalDivModSucc] at h ⊢
      cases k with
      | zero => simp only at h ⊢; exact h
      | succ k' =>
        simp only at h ⊢
        cases hP : evalDivModSucc fuel₁ vmFuel k' d with
        | error e =>
          rw [hP] at h; dsimp only at h; cases h
          rw [ihDiv vmFuel k' d (except_ne_outOfFuel hr) hP]
        | ok resPrev =>
          rw [hP] at h; dsimp only at h
          rw [ihDiv vmFuel k' d (by intro c; cases c) hP]
          dsimp only
          cases hN : evalNorm fuel₁ vmFuel divModStepBody.raw divModStepBody.wf divModStepBody_isPure _ with
          | error e =>
            rw [hN] at h; dsimp only at h; cases h
            rw [ihNorm vmFuel divModStepBody.raw divModStepBody.wf divModStepBody_isPure _ (except_ne_outOfFuel hr) hN]
          | ok resNext =>
            rw [hN] at h; dsimp only at h
            rw [ihNorm vmFuel divModStepBody.raw divModStepBody.wf divModStepBody_isPure _ (by intro c; cases c) hN]
            exact h,
     fun vmFuel Y pred vSyn vFib r hr h => by
      dsimp only [extractFibOmegaWitness] at h ⊢
      cases vFib with
      | fib _ _ _ _ _ _ _ _ _ _ _ _ _ compat =>
        cases compat with
        | none => exact h
        | proof _ _ _ _ _ _ hq hqP vz _ _ => exact ihProof vmFuel _ hq hqP vz .done false .true hr h
        | obs plan => exact ihObsEq vmFuel plan .done false .true hr h,
     fun vmFuel dom cod lhs rhs vSyn p hp hpP v obs dir w r hr h => by
      dsimp only [evalProofObs] at h ⊢
      cases p with
      | refl | ass | leftId | rightId | fib1 | fib2 | recZ | recS => exact h
      | term => exact False.elim (omegaObs_top_absurd ((wfProof_term_inv hp).2 ▸ obs))
      | acNat => exact Bool.noConfusion hpP
      | sym _ _ _ _ p' => exact ihProof vmFuel p' _ _ _ _ (!dir) w hr h
      | trans _ _ _ _ _ p' q' =>
        dsimp only at h ⊢
        cases dir
        · exact bindEx_mono_nonFuel hr (fun _ hr' hw₁ => ihProof vmFuel q' _ _ _ _ false w hr' hw₁)
            (fun _ _ hw₂ => ihProof vmFuel p' _ _ _ _ false _ hr hw₂) h
        · exact bindEx_mono_nonFuel hr (fun _ hr' hw₁ => ihProof vmFuel p' _ _ _ _ true w hr' hw₁)
            (fun _ _ hw₂ => ihProof vmFuel q' _ _ _ _ true _ hr hw₂) h
      | cong _ _ _ f₁ f₂ g₁ g₂ p' q' =>
        dsimp only at h ⊢
        cases q' with
        | refl =>
          exact bindEx_mono_nonFuel hr (fun _ hr' hr₁ => ihNorm vmFuel g₁ _ _ _ hr' hr₁)
            (fun _ _ hk => ihProof vmFuel p' _ _ _ _ dir w hr hk) h
        | sym | trans | cong | ass | leftId | rightId | term | pi1Pi2 | fib1 | fib2
        | fibUnique | curryEval | curryUnique | recZ | recS | recUnique | chiComm
        | omegaFactor | chiUnique | imIntro | imElim | imElimParam | imDescParamBeta
        | diagElim | acNat =>
          dsimp only at h ⊢
          cases dir
          · exact bindEx_mono_nonFuel hr (fun _ hr' hr₂ => ihNorm vmFuel g₂ _ _ _ hr' hr₂)
              (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihProof vmFuel p' _ _ _ _ false w hr'' hw)
                (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hr₁ => ihNorm vmFuel g₁ _ _ _ hr''' hr₁)
                  (fun _ _ hk => ihTrans vmFuel _ _ _ _ _ _ _ false _ hr hk))) h
          · exact bindEx_mono_nonFuel hr (fun _ hr' hr₁ => ihNorm vmFuel g₁ _ _ _ hr' hr₁)
              (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihProof vmFuel p' _ _ _ _ true w hr'' hw)
                (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hr₂ => ihNorm vmFuel g₂ _ _ _ hr''' hr₂)
                  (fun _ _ hk => ihTrans vmFuel _ _ _ _ _ _ _ true _ hr hk))) h
      | pi1Pi2 X' Y' S' f' g' =>
        dsimp only at h ⊢
        cases hV : ((wfProof_pi1Pi2_inv hp).1 ▸ v : NormVal (.fib X' Y' S' f' g') vSyn) with
        | fib _ _ _ _ _ _ _ _ _ _ _ _ _ compat =>
          rw [hV] at h; try dsimp only at h ⊢
          cases compat with
          | none => exact h
          | proof _ _ _ _ _ _ hq hqP vz _ _ => exact ihProof vmFuel _ hq hqP vz _ dir w hr h
          | obs plan => exact ihObsEq vmFuel plan _ dir w hr h
      | fibUnique X' Y' S' Z' f' g' _ _ p₁' p₂' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_fibUnique_inv hp).2.1 ▸ obs : OmegaObs (.fib X' Y' S' f' g')) with
        | pi1 _ _ _ _ _ _ _ k =>
          rw [hObs] at h; try dsimp only at h ⊢
          exact ihProof vmFuel p₁' _ _ _ k dir w hr h
        | pi2 _ _ _ _ _ _ _ k =>
          rw [hObs] at h; try dsimp only at h ⊢
          exact ihProof vmFuel p₂' _ _ _ k dir w hr h
      | curryEval X' Y' Z' f' q' =>
        dsimp only at h ⊢
        cases hV : ((wfProof_curryEval_inv hp).1 ▸ v : NormVal (rawProd Z' X') vSyn) with
        | fib _ _ _ _ _ _ _ _ _ v₁ v₂ p₁ p₂ _ =>
          rw [hV] at h; try simp only at h ⊢
          exact ihTrans vmFuel _ _ _ _ _ _ _ (!dir) w hr h
      | curryUnique X' Y' Z' _ _ _ p' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_curryUnique_inv hp).2.1 ▸ obs : OmegaObs (.exp Y' X')) with
        | app _ _ _ _ va k =>
          rw [hObs] at h; try dsimp only at h ⊢
          exact ihProof vmFuel p' _ _ _ k dir w hr h
      | recUnique X' z' s' f' pz' ps' =>
        dsimp only at h ⊢
        cases hV : ((wfProof_recUnique_inv hp).1 ▸ v : NormVal .nat vSyn) with
        | nat n =>
          rw [hV] at h; try dsimp only at h ⊢
          cases n with
          | zero => exact ihProof vmFuel pz' _ _ .top _ dir w hr h
          | succ k =>
            dsimp only at h ⊢
            cases dir
            · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihNorm vmFuel f' _ _ (.nat k) hr' hw)
                (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihNorm vmFuel (.natRec X' z' s') _ _ (.nat k) hr'' hw)
                  (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihTrans vmFuel _ _ _ _ _ _ _ false w hr''' hw)
                    (fun _ _ hk => ihProof vmFuel ps' _ _ (.nat k) _ false _ hr hk))) h
            · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihProof vmFuel ps' _ _ (.nat k) _ true w hr' hw)
                (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihNorm vmFuel f' _ _ (.nat k) hr'' hw)
                  (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihNorm vmFuel (.natRec X' z' s') _ _ (.nat k) hr''' hw)
                    (fun _ _ hk => ihTrans vmFuel _ _ _ _ _ _ _ true _ hr hk))) h
      | chiComm X' Y' g' m' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_chiComm_inv hp).2.1 ▸ obs : OmegaObs .omega) with
        | done =>
          rw [hObs] at h; dsimp only at h ⊢
          cases dir
          · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihNorm vmFuel g' _ _ _ hr' hw) (fun _ _ hk => hk) h
          · exact h
      | omegaFactor X' Y' g' m' =>
        dsimp only at h ⊢
        cases hAsId : asIdMor? g' with
        | some _ => rw [hAsId] at h; exact h
        | none =>
          rw [hAsId] at h; try dsimp only at h ⊢
          cases hV : ((wfProof_omegaFactor_inv hp).1 ▸ v : NormVal (.fib Y' .top .omega (.chi X' Y' g' m') .true) vSyn) with
          | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hV] at h; try dsimp only at h ⊢
            exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihExt vmFuel _ hr' hw)
              (fun _ _ => bindOptEx_mono_nonFuel fun _ _ hk =>
                ihObsEq vmFuel _ _ dir w hr hk) h
      | chiUnique Y' f' g' u' vMor p₁' p₂' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_chiUnique_inv hp).2.1 ▸ obs : OmegaObs .omega) with
        | done =>
          rw [hObs] at h; dsimp only at h ⊢
          cases dir
          · refine bindEx_mono_nonFuel hr (fun _ hr' hw => ihNorm vmFuel g' _ _ _ hr' hw)
              (fun _ _ => bindOptEx_mono_nonFuel fun _ _ =>
                bindEx_mono_nonFuel hr (fun _ hr'' hw => ihNorm vmFuel vMor _ _ _ hr'' hw)
                  (fun rv _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihExt vmFuel rv.val hr''' hw)
                    fun wF _ hk₂ => ?_)) h
            cases hRV : rv.val with
            | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              rw [hRV] at hk₂; exact ihTrans vmFuel _ _ _ _ _ _ .done true wF hr hk₂
          · refine bindEx_mono_nonFuel hr (fun _ hr' hw => ihNorm vmFuel f' _ _ _ hr' hw)
              (fun _ _ => bindOptEx_mono_nonFuel fun _ _ =>
                bindEx_mono_nonFuel hr (fun _ hr'' hw => ihNorm vmFuel u' _ _ _ hr'' hw)
                  (fun ru _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihExt vmFuel ru.val hr''' hw)
                    fun wG _ hk₂ => ?_)) h
            cases hRU : ru.val with
            | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              rw [hRU] at hk₂; exact ihTrans vmFuel _ _ _ _ _ _ .done true wG hr hk₂
      | imIntro E' B' pr' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_imIntro_inv hp).2.1 ▸ obs : OmegaObs .omega) with
        | done =>
          rw [hObs] at h; dsimp only at h ⊢
          cases dir
          · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihNorm vmFuel pr' _ _ _ hr' hw) (fun _ _ hk => hk) h
          · exact h
      | imElim E' B' pr' ψ' h' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_imElim_inv hp).2.1 ▸ obs : OmegaObs .omega) with
        | done =>
          rw [hObs] at h; dsimp only at h ⊢
          cases dir
          · cases hV : ((wfProof_imElim_inv hp).1 ▸ v : NormVal (rawImComp E' B' pr') vSyn) with
            | fib _ _ _ _ _ _ _ _ _ vb _ _ _ _ =>
              rw [hV] at h; try dsimp only at h ⊢
              exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihExt vmFuel _ hr' hw)
                (fun _ _ => bindOptEx_mono_nonFuel fun _ _ =>
                  bindEx_mono_nonFuel hr (fun _ hr'' hw => ihProof vmFuel h' _ _ _ .done false .true hr'' hw)
                    (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihNorm vmFuel pr' _ _ _ hr''' hw)
                      (fun _ _ hk₂ => ihTrans vmFuel _ _ _ _ _ _ .done true _ hr hk₂))) h
          · exact h
      | imElimParam P' E' B' pr' ρ' h' =>
        dsimp only at h ⊢
        cases hObs : ((wfProof_imElimParam_inv hp).2.1 ▸ obs : OmegaObs .omega) with
        | done =>
          rw [hObs] at h; dsimp only at h ⊢
          cases dir
          · cases hV : ((wfProof_imElimParam_inv hp).1 ▸ v : NormVal (rawProd P' (rawImComp E' B' pr')) vSyn) with
            | fib _ _ _ _ _ _ _ _ _ vp vim _ _ _ =>
              rw [hV] at h; try dsimp only at h ⊢
              cases hVim : vim with
              | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                rw [hVim] at h; try simp only at h ⊢
                exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihExt vmFuel _ hr' hw)
                  (fun _ _ => bindOptEx_mono_nonFuel fun _ _ =>
                    bindEx_mono_nonFuel hr (fun _ hr'' hw => ihProof vmFuel h' _ _ _ .done false .true hr'' hw)
                      (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihNorm vmFuel (rawImParamMap P' E' B' pr') _ _ _ hr''' hw)
                        (fun _ _ hk₂ => ihTrans vmFuel _ _ _ _ _ _ .done true _ hr hk₂))) h
          · exact h
      | imDescParamBeta P' E' B' Z' pr' f' hResp' =>
        dsimp only at h ⊢
        cases hV : ((wfProof_imDescParamBeta_inv hp).1 ▸ v : NormVal (rawProd P' E') vSyn) with
        | fib _ _ _ _ _ _ _ _ _ v₁ v₂ p₁ p₂ _ =>
          rw [hV] at h; try simp only at h ⊢
          cases dir with
          | true =>
            exact bindEx_mono_nonFuel hr
              (fun _ hr' hw => ihProof vmFuel hResp' _ _ _ _ true w hr' hw)
              (fun _ _ hk => ihTrans vmFuel _ _ _ _ _ _ _ false _ hr hk) h
          | false =>
            exact bindEx_mono_nonFuel hr
              (fun _ hr' hw => ihTrans vmFuel _ _ _ _ _ _ _ true w hr' hw)
              (fun _ _ hk => ihProof vmFuel hResp' _ _ _ _ false _ hr hk) h
      | diagElim Γ' X' _ t' u' h' =>
        dsimp only at h ⊢
        exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihProof vmFuel h' _ _ _ .done false .true hr' hw)
          (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihNorm vmFuel t' _ _ _ hr'' hw)
            (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr''' hw => ihNorm vmFuel u' _ _ _ hr''' hw)
              (fun _ _ => bindOptEx_mono_nonFuel fun _ _ hk => ihObsEq vmFuel _ _ dir w hr hk))) h,
     fun vmFuel Y Z f y₁Syn y₂Syn hf hfP v₁ v₂ eq plan obs dir w r hr h => by
      dsimp only [transportObsPt] at h ⊢
      cases f with
        | id Y' => exact ihObsEq vmFuel _ _ dir w hr h
        | comp Y' Z' _ f₁ f₂ =>
          exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihNorm vmFuel f₂ _ _ _ hr' hw)
            (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihNorm vmFuel f₂ _ _ _ hr'' hw)
              (fun _ _ hk => ihTrans vmFuel _ _ _ _ _ _ _ dir w hr hk)) h
        | bang => exact False.elim (omegaObs_top_absurd ((wfMor_bang_inv hf).2.1 ▸ obs))
        | zero => exact False.elim (omegaObs_nat_absurd ((wfMor_zero_inv hf).2 ▸ obs))
        | suc => exact False.elim (omegaObs_nat_absurd ((wfMor_suc_inv hf).2 ▸ obs))
        | pi1 X₀ Y₀ S₀ f₀ g₀ => exact ihObsEq vmFuel _ _ dir w hr h
        | pi2 X₀ Y₀ S₀ f₀ g₀ => exact ihObsEq vmFuel _ _ dir w hr h
        | fib X₀ Y₀ S₀ Z₀ f₀ g₀ _ _ _ =>
          dsimp only at h ⊢
          cases hObs : ((wfMor_fib_inv hf).2.1 ▸ obs : OmegaObs (.fib X₀ Y₀ S₀ f₀ g₀)) with
          | pi1 _ _ _ _ _ _ _ k =>
            rw [hObs] at h; try dsimp only at h ⊢
            exact ihTrans vmFuel _ _ _ _ _ _ k dir w hr h
          | pi2 _ _ _ _ _ _ _ k =>
            rw [hObs] at h; try dsimp only at h ⊢
            exact ihTrans vmFuel _ _ _ _ _ _ k dir w hr h
        | eval X₀ Y₀ =>
          dsimp only at h ⊢
          cases hV₁ : ((wfMor_eval_inv hf).1 ▸ v₁ : NormVal (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) y₁Syn) with
          | fib _ _ _ _ _ _ _ _ _ _ _ _ p₁₂ _ =>
            cases hV₂ : ((wfMor_eval_inv hf).1 ▸ v₂ : NormVal (.fib (.exp Y₀ X₀) X₀ .top (.bang (.exp Y₀ X₀)) (.bang X₀)) y₂Syn) with
            | fib _ _ _ _ _ _ _ _ _ vf₂ _ _ p₂₂ _ =>
              rw [hV₁, hV₂] at h; try simp only at h ⊢
              cases dir
              · refine bindEx_mono_nonFuel hr (fun _ hr' hSA => ?_) (fun wMid _ hSF => ?_) h
                · cases vf₂ with
                  | exp _ _ _ _ _ _ _ body₂ _ _ =>
                    try simp only at hSA ⊢
                    exact ihTrans vmFuel _ _ _ _ _ _ _ false w hr' hSA
                · exact ihObsEq vmFuel _ _ false wMid hr hSF
              · refine bindEx_mono_nonFuel hr (fun _ hr' hSF => ?_) (fun wMid _ hSA => ?_) h
                · exact ihObsEq vmFuel _ _ true w hr' hSF
                · cases vf₂ with
                  | exp _ _ _ _ _ _ _ body₂ _ _ =>
                    try simp only at hSA ⊢
                    exact ihTrans vmFuel _ _ _ _ _ _ _ true wMid hr hSA
        | curry X₀ Y₀ Z₀ body =>
          dsimp only at h ⊢
          cases hObs : ((wfMor_curry_inv hf).2.1 ▸ obs : OmegaObs (.exp Y₀ X₀)) with
          | app _ _ _ _ va k =>
            rw [hObs] at h; try dsimp only at h ⊢
            exact ihTrans vmFuel _ _ _ _ _ _ k dir w hr h
        | natRec _ _ _ | true | chi _ _ _ _ | im _ _ _ => exact h
        | omega X₀ Y₀ g₀ mono₀ =>
          dsimp only at h ⊢
          cases hAsId : asIdMor? g₀ with
          | some _ => rw [hAsId] at h; exact ihObsEq vmFuel _ _ dir w hr h
          | none =>
            rw [hAsId] at h; dsimp only at h ⊢
            let inv := wfMor_omega_inv hf
            cases hV₁ : (inv.1 ▸ v₁ : NormVal (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) y₁Syn)
            cases hV₂ : (inv.1 ▸ v₂ : NormVal (.fib Y₀ .top .omega (.chi X₀ Y₀ g₀ mono₀) .true) y₂Syn)
            rw [hV₁, hV₂] at h; try simp only at h ⊢
            exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihExt vmFuel _ hr' hw)
              (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihExt vmFuel _ hr'' hw)
                (fun _ _ => bindOptEx_mono_nonFuel fun _ _ => bindOptEx_mono_nonFuel fun _ _ hk =>
                  ihProof vmFuel mono₀ _ _ _ _ dir w hr hk)) h
        | imDescParam P' E' B' Z' pr' body hResp =>
          dsimp only at h ⊢
          let inv := wfMor_imDescParam_inv hf
          cases hV₁ : (inv.1 ▸ v₁ : NormVal (rawProd P' (rawImComp E' B' pr')) y₁Syn) with
          | fib _ _ _ _ _ _ _ _ _ vp₁ vim₁ _ _ _ =>
            cases hV₂ : (inv.1 ▸ v₂ : NormVal (rawProd P' (rawImComp E' B' pr')) y₂Syn) with
            | fib _ _ _ _ _ _ _ _ _ vp₂ vim₂ _ _ _ =>
              rw [hV₁, hV₂] at h; try simp only at h ⊢
              cases hVim₁ : vim₁ with
              | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                cases hVim₂ : vim₂ with
                | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                  rw [hVim₁, hVim₂] at h; try simp only at h ⊢
                  refine bindEx_mono_nonFuel hr (fun _ hr' hw => ihExt vmFuel _ hr' hw)
                    (fun _ _ => bindEx_mono_nonFuel hr (fun _ hr'' hw => ihExt vmFuel _ hr'' hw)
                      (fun _ _ => bindOptEx_mono_nonFuel fun _ _ => bindOptEx_mono_nonFuel fun _ _ hk => ?_)) h
                  try dsimp only at hk ⊢
                  cases dir
                  · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihTrans vmFuel _ _ _ _ _ _ _ false w hr' hw)
                      (fun _ _ hk₂ => ihProof vmFuel hResp _ _ _ _ false _ hr hk₂) hk
                  · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihProof vmFuel hResp _ _ _ _ true w hr' hw)
                      (fun _ _ hk₂ => ihTrans vmFuel _ _ _ _ _ _ _ true _ hr hk₂) hk,
     fun vmFuel Y plan obs dir w r hr h => by
      dsimp only [evalObsEq] at h ⊢
      cases plan with
      | id _ => exact h
      | constTrue _ => cases dir <;> exact h
      | sym p => exact ihObsEq vmFuel p obs (!dir) w hr h
      | trans p q =>
        dsimp only at h ⊢
        cases dir
        · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihObsEq vmFuel q obs false w hr' hw)
            (fun _ _ hw => ihObsEq vmFuel p obs false _ hr hw) h
        · exact bindEx_mono_nonFuel hr (fun _ hr' hw => ihObsEq vmFuel p obs true w hr' hw)
            (fun _ _ hw => ihObsEq vmFuel q obs true _ hr hw) h
      | raw hp hpP v => exact ihProof vmFuel _ hp hpP v obs dir w hr h
      | cong hf hfP v₁ v₂ eq p => exact ihTrans vmFuel hf hfP v₁ v₂ eq p obs dir w hr h
      | pi1 hf hg hPX hPY hPS hPF hPG p => exact ihObsEq vmFuel p _ dir w hr h
      | pi2 hf hg hPX hPY hPS hPF hPG p => exact ihObsEq vmFuel p _ dir w hr h
      | fibUnique p₁ p₂ =>
        cases obs with
        | pi1 _ _ _ _ _ _ _ k => exact ihObsEq vmFuel p₁ k dir w hr h
        | pi2 _ _ _ _ _ _ _ k => exact ihObsEq vmFuel p₂ k dir w hr h⟩

theorem evalNorm_fuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod) (hfP : f.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) {res : NormRes dom cod f vSyn}
    (h : evalNorm fuel₁ vmFuel f hw hfP v = .ok res) :
    evalNorm fuel₂ vmFuel f hw hfP v = .ok res :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).1 vmFuel f hw hfP v (by intro hc; cases hc) h

theorem evalNatRec_fuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    (X : RawOb) (z s : RawMor) (hz : WfMor z .top X) (hs : WfMor s X X)
    (hX : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true) (n : Nat)
    {res : NormRes .nat X (.natRec X z s) (rawNumeral n)}
    (h : evalNatRec fuel₁ vmFuel X z s hz hs hX hzP hsP n = .ok res) :
    evalNatRec fuel₂ vmFuel X z s hz hs hX hzP hsP n = .ok res :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).2.1 vmFuel X z s hz hs hX hzP hsP n (by intro hc; cases hc) h

theorem evalDivModSucc_fuel_mono {fuel₁ fuel₂ vmFuel k d : Nat} (hle : fuel₁ ≤ fuel₂)
    {res : NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw
      (rawPair .top .nat .nat (rawNumeral k) (rawNumeral d))}
    (h : evalDivModSucc fuel₁ vmFuel k d = .ok res) :
    evalDivModSucc fuel₂ vmFuel k d = .ok res :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).2.2.1 vmFuel k d (by intro hc; cases hc) h

theorem extractFibOmegaWitness_fuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {Y : RawOb} {pred vSyn : RawMor}
    (vFib : NormVal (.fib Y .top .omega pred .true) vSyn) {w : OmegaWit}
    (h : extractFibOmegaWitness fuel₁ vmFuel vFib = .ok w) :
    extractFibOmegaWitness fuel₂ vmFuel vFib = .ok w :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).2.2.2.1 vmFuel vFib (by intro hc; cases hc) h

theorem evalProofObs_fuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {dom cod : RawOb} {lhs rhs vSyn : RawMor}
    (p : RawProof) (hp : WfProof p dom cod lhs rhs) (hpP : p.isPure = true)
    (v : NormVal dom vSyn) (obs : OmegaObs cod) (dir : Bool) (w : OmegaWit) {w' : OmegaWit}
    (h : evalProofObs fuel₁ vmFuel p hp hpP v obs dir w = .ok w') :
    evalProofObs fuel₂ vmFuel p hp hpP v obs dir w = .ok w' :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).2.2.2.2.1 vmFuel p hp hpP v obs dir w (by intro hc; cases hc) h

theorem transportObsPt_fuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {Y Z : RawOb} {f y₁Syn y₂Syn : RawMor}
    (hf : WfMor f Y Z) (hfP : f.isPure = true)
    (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
    (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y) (obs : OmegaObs Z) (dir : Bool) (w : OmegaWit) {w' : OmegaWit}
    (h : transportObsPt fuel₁ vmFuel hf hfP v₁ v₂ eq plan obs dir w = .ok w') :
    transportObsPt fuel₂ vmFuel hf hfP v₁ v₂ eq plan obs dir w = .ok w' :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).2.2.2.2.2.1 vmFuel hf hfP v₁ v₂ eq plan obs dir w (by intro hc; cases hc) h

theorem evalObsEq_fuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {Y : RawOb} (plan : ObsEq Y) (obs : OmegaObs Y) (dir : Bool) (w : OmegaWit) {w' : OmegaWit}
    (h : evalObsEq fuel₁ vmFuel plan obs dir w = .ok w') :
    evalObsEq fuel₂ vmFuel plan obs dir w = .ok w' :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).2.2.2.2.2.2 vmFuel plan obs dir w (by intro hc; cases hc) h

theorem readbackNat_fuel_mono {pt : Ob.top ⟶ Ob.nat} {fuel₁ fuel₂ vmFuel : Nat}
    (hle : fuel₁ ≤ fuel₂) {res : NatReadback pt}
    (h : readbackNat pt fuel₁ vmFuel = .ok res) :
    readbackNat pt fuel₂ vmFuel = .ok res := by
  unfold readbackNat readbackNatPure at h ⊢
  cases hPure : checkPureMorFast pt.raw pt.wf with
  | none =>
    rw [hPure] at h
    cases h
  | some p =>
    rcases p with ⟨hp⟩
    rw [hPure] at h
    dsimp only at h ⊢
    cases hEval : evalNorm fuel₁ vmFuel (dom := .top) (cod := .nat) pt.raw pt.wf hp NormVal.top with
    | error e =>
      rw [hEval] at h
      cases h
    | ok _ =>
      erw [hEval] at h
      erw [evalNorm_fuel_mono hle pt.raw pt.wf hp NormVal.top hEval]
      exact h

theorem evalNorm_nonFuel_mono {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod) (hfP : f.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn)
    {r : Except ReadbackError (NormRes dom cod f vSyn)}
    (hr : r ≠ .error .outOfFuel)
    (h : evalNorm fuel₁ vmFuel f hw hfP v = r) :
    evalNorm fuel₂ vmFuel f hw hfP v = r :=
  (eval_fuel_mono_aux fuel₁ fuel₂ hle).1 vmFuel f hw hfP v hr h

theorem readbackNat_nonFuel_mono {pt : Ob.top ⟶ Ob.nat} {fuel₁ fuel₂ vmFuel : Nat}
    (hle : fuel₁ ≤ fuel₂) {r : Except ReadbackError (NatReadback pt)}
    (hr : r ≠ .error .outOfFuel)
    (h : readbackNat pt fuel₁ vmFuel = r) :
    readbackNat pt fuel₂ vmFuel = r := by
  unfold readbackNat readbackNatPure at h ⊢
  cases hPure : checkPureMorFast pt.raw pt.wf with
  | none =>
    rw [hPure] at h
    exact h
  | some p =>
    rcases p with ⟨hp⟩
    rw [hPure] at h
    dsimp only at h ⊢
    cases hEval : evalNorm fuel₁ vmFuel (dom := .top) (cod := .nat) pt.raw pt.wf hp NormVal.top with
    | error e =>
      rw [hEval] at h
      have hNe : (Except.error e : Except ReadbackError (NormRes .top .nat pt.raw (.id .top))) ≠ .error .outOfFuel := by
        intro hEq
        cases hEq
        rw [← h] at hr
        exact hr rfl
      erw [evalNorm_nonFuel_mono hle pt.raw pt.wf hp NormVal.top hNe hEval]
      exact h
    | ok _ =>
      erw [hEval] at h
      erw [evalNorm_fuel_mono hle pt.raw pt.wf hp NormVal.top hEval]
      exact h

theorem readbackNatPair_fuel_mono {pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂) {res : NatPairReadback pt}
    (h : readbackNatPair pt fuel₁ vmFuel = .ok res) :
    readbackNatPair pt fuel₂ vmFuel = .ok res := by
  unfold readbackNatPair at h ⊢
  cases hPure : checkPureMorFast pt.raw pt.wf with
  | none =>
    rw [hPure] at h
    cases h
  | some p =>
    rcases p with ⟨hp⟩
    rw [hPure] at h
    dsimp only at h ⊢
    cases h1 : readbackNat (Mor.fst ∘ pt) fuel₁ vmFuel with
    | error e =>
      rw [h1] at h
      cases h
    | ok r₁ =>
      rw [h1] at h
      rw [readbackNat_fuel_mono hle h1]
      dsimp only at h ⊢
      cases h2 : readbackNat (Mor.snd ∘ pt) fuel₁ vmFuel with
      | error e =>
        rw [h2] at h
        cases h
      | ok r₂ =>
        rw [h2] at h
        rw [readbackNat_fuel_mono hle h2]
        exact h

private theorem runDoublingFuelAux_ok_exists {α : Type} (run : Nat → Except ReadbackError α) :
    ∀ {r curFuel : Nat} {a : α},
      runDoublingFuelAux run r curFuel = .ok a → ∃ fuel, run fuel = .ok a
  | 0, _, _, h => by cases h
  | _ + 1, curFuel, a, h => by
    dsimp only [runDoublingFuelAux] at h
    cases hCur : run curFuel with
    | ok _ =>
      rw [hCur] at h
      cases Except.ok.inj h
      exact ⟨curFuel, hCur⟩
    | error e =>
      rw [hCur] at h
      cases e with
      | outOfFuel => exact runDoublingFuelAux_ok_exists run h
      | impureTerm | vmError _ | unsupportedMorph _ | proofCheckFailed _ => cases h

theorem runDoublingFuel_ok_exists {α : Type} (run : Nat → Except ReadbackError α)
    {startFuel maxRounds : Nat} {a : α}
    (h : runDoublingFuel run startFuel maxRounds = .ok a) :
    ∃ fuel, run fuel = .ok a :=
  runDoublingFuelAux_ok_exists run h

private theorem runDoublingFuelAux_mono {α : Type} (run : Nat → Except ReadbackError α) :
    ∀ {r₁ r₂ curFuel : Nat} {a : α}, r₁ ≤ r₂ →
      runDoublingFuelAux run r₁ curFuel = .ok a →
      runDoublingFuelAux run r₂ curFuel = .ok a
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, curFuel, a, hle, h => by
    dsimp only [runDoublingFuelAux] at h ⊢
    cases hCur : run curFuel with
    | ok _ =>
      rw [hCur] at h
      exact h
    | error e =>
      rw [hCur] at h
      cases e with
      | outOfFuel => exact runDoublingFuelAux_mono run (Nat.le_of_succ_le_succ hle) h
      | impureTerm | vmError _ | unsupportedMorph _ | proofCheckFailed _ => cases h

theorem runDoublingFuel_mono {α : Type} (run : Nat → Except ReadbackError α)
    {startFuel r₁ r₂ : Nat} {a : α} (hle : r₁ ≤ r₂)
    (h : runDoublingFuel run startFuel r₁ = .ok a) :
    runDoublingFuel run startFuel r₂ = .ok a :=
  runDoublingFuelAux_mono run hle h

private theorem one_le_two_pow' : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => Nat.le_refl _
  | k + 1 =>
    Nat.le_trans (one_le_two_pow' k)
      (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.le_add_right _ _)

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | k + 1 =>
    have ih := nat_le_two_pow k
    have hPos : 1 ≤ 2 ^ k := one_le_two_pow' k
    Nat.le_trans (Nat.succ_le_succ ih)
      (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add_left hPos (2 ^ k))

private theorem nat_mul_assoc' (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => by rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | k + 1 => by
    rw [Nat.mul_succ, nat_mul_assoc' a b k, Nat.mul_succ, Nat.mul_add]

private theorem nat_one_le_max (n : Nat) : 1 ≤ Nat.max n 1 := by
  change 1 ≤ max n 1
  rw [Nat.max_def]
  split
  · exact Nat.le_refl 1
  · rename_i hF
    cases n with
    | zero => exact False.elim (hF (Nat.zero_le 1))
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

private theorem runDoublingFuelAux_reaches {α : Type} (run : Nat → Except ReadbackError α)
    (hMono : ∀ f₁ f₂ a, f₁ ≤ f₂ → run f₁ = .ok a → run f₂ = .ok a)
    (hNoErr : ∀ f e, run f = .error e → e = .outOfFuel)
    {targetFuel : Nat} {res : α} (hOk : run targetFuel = .ok res) :
    ∀ k curFuel, 1 ≤ curFuel → targetFuel ≤ curFuel * 2 ^ k →
      runDoublingFuelAux run (k + 1) curFuel = .ok res
  | 0, curFuel, _, hLe => by
    dsimp only [runDoublingFuelAux]
    cases hCur : run curFuel with
    | ok _ =>
      have h2 := hMono targetFuel curFuel res
        (by rw [Nat.pow_zero, Nat.mul_one] at hLe; exact hLe) hOk
      rw [hCur] at h2
      cases Except.ok.inj h2
      rfl
    | error e =>
      have hErr := hNoErr curFuel e hCur
      subst hErr
      have h2 := hMono targetFuel curFuel res
        (by rw [Nat.pow_zero, Nat.mul_one] at hLe; exact hLe) hOk
      rw [hCur] at h2
      cases h2
  | k + 1, curFuel, hPos, hLe => by
    dsimp only [runDoublingFuelAux]
    cases hCur : run curFuel with
    | ok a =>
      let topFuel := curFuel + targetFuel
      have h1 := hMono curFuel topFuel a (Nat.le_add_right _ _) hCur
      have h2 := hMono targetFuel topFuel res (Nat.le_add_left _ _) hOk
      rw [h1] at h2
      cases Except.ok.inj h2
      rfl
    | error e =>
      have hErr := hNoErr curFuel e hCur
      subst hErr
      have hLe' : targetFuel ≤ (curFuel * 2) * 2 ^ k := by
        calc targetFuel ≤ curFuel * 2 ^ (k + 1) := hLe
          _ = curFuel * (2 ^ k * 2) := by rw [Nat.pow_succ]
          _ = curFuel * (2 * 2 ^ k) := by rw [Nat.mul_comm (2 ^ k) 2]
          _ = (curFuel * 2) * 2 ^ k := (nat_mul_assoc' curFuel 2 (2 ^ k)).symm
      exact runDoublingFuelAux_reaches run hMono hNoErr hOk k (curFuel * 2)
        (Nat.le_trans hPos (by rw [Nat.mul_two]; exact Nat.le_add_right _ _)) hLe'

theorem runDoublingFuel_reaches {α : Type} (run : Nat → Except ReadbackError α)
    (hMono : ∀ f₁ f₂ a, f₁ ≤ f₂ → run f₁ = .ok a → run f₂ = .ok a)
    (hNoErr : ∀ f e, run f = .error e → e = .outOfFuel)
    {targetFuel : Nat} {res : α} (hOk : run targetFuel = .ok res)
    (startFuel : Nat) :
    ∃ maxRounds, runDoublingFuel run startFuel maxRounds = .ok res := by
  let cur := Nat.max startFuel 1
  have hCurPos : 1 ≤ cur := nat_one_le_max startFuel
  have hLe : targetFuel ≤ cur * 2 ^ targetFuel := by
    have h1 : targetFuel ≤ 2 ^ targetFuel := nat_le_two_pow targetFuel
    have h2 : 1 * 2 ^ targetFuel ≤ cur * 2 ^ targetFuel :=
      Nat.mul_le_mul_right (2 ^ targetFuel) hCurPos
    rw [Nat.one_mul] at h2
    exact Nat.le_trans h1 h2
  exact ⟨targetFuel + 1, runDoublingFuelAux_reaches run hMono hNoErr hOk targetFuel cur hCurPos hLe⟩

def NormValTerm : (ob : RawOb) → {syn : RawMor} → NormVal ob syn → Prop
  | .top, _, .top => True
  | .nat, _, .nat _ => True
  | .omega, _, .omega _ _ _ => True
  | .fib X Y _ _ _, _, .fib _ _ _ _ _ _ _ _ _ v₁ v₂ _ _ _ =>
      NormValTerm X v₁ ∧ NormValTerm Y v₂
  | .exp Y X, _, .exp _ hX hEnv _ hPX hPEnv envVal body hWfBody hPureBody =>
      ∀ {aSyn : RawMor} (va : NormVal X aSyn), NormValTerm X va →
        ∃ fuel res,
          evalNorm fuel 0 body hWfBody hPureBody (mkProdPairVal hEnv hX hPEnv hPX envVal va) = .ok res ∧
          NormValTerm Y res.val

private theorem normValTerm_cast {ob ob' : RawOb} {syn : RawMor}
    (hOb : ob = ob') {v : NormVal ob syn} (hv : NormValTerm ob v) :
    NormValTerm ob' (hOb ▸ v : NormVal ob' syn) := by
  cases hOb; exact hv

private theorem normValTerm_castNormRes {dom dom' cod cod' : RawOb} {f f' vSyn : RawMor}
    (hd : dom = dom') (hc : cod = cod') (hf : f = f')
    {r : NormRes dom' cod' f' vSyn} (hr : NormValTerm cod' r.val) :
    NormValTerm cod (castNormRes hd hc hf r).val := by
  cases hd; cases hc; cases hf; exact hr

private theorem normValTerm_fib {X Y S : RawOb} {f₀ g₀ syn syn₁ syn₂ : RawMor}
    {hf : WfMor f₀ X S} {hg : WfMor g₀ Y S}
    {hPX : X.isPure = true} {hPY : Y.isPure = true} {hPS : S.isPure = true}
    {hPF : f₀.isPure = true} {hPG : g₀.isPure = true}
    {hWfSyn : WfMor syn .top (.fib X Y S f₀ g₀)} {hPureSyn : syn.isPure = true}
    {v₁ : NormVal X syn₁} {v₂ : NormVal Y syn₂}
    {p₁ : RawEq .top X (.comp .top (.fib X Y S f₀ g₀) X (.pi1 X Y S f₀ g₀) syn) syn₁}
    {p₂ : RawEq .top Y (.comp .top (.fib X Y S f₀ g₀) Y (.pi2 X Y S f₀ g₀) syn) syn₂}
    {compat : FibCompat X Y S f₀ g₀ syn₁ syn₂}
    (hv₁ : NormValTerm X v₁) (hv₂ : NormValTerm Y v₂) :
    NormValTerm (.fib X Y S f₀ g₀)
      (NormVal.fib hf hg hPX hPY hPS hPF hPG hWfSyn hPureSyn v₁ v₂ p₁ p₂ compat) :=
  ⟨hv₁, hv₂⟩

private theorem normValTerm_mkProdPairVal {A B : RawOb} {s₁ s₂ : RawMor}
    (hA : WfOb A) (hB : WfOb B) (hAP : A.isPure = true) (hBP : B.isPure = true)
    {v₁ : NormVal A s₁} {v₂ : NormVal B s₂}
    (hv₁ : NormValTerm A v₁) (hv₂ : NormValTerm B v₂) :
    NormValTerm (rawProd A B) (mkProdPairVal hA hB hAP hBP v₁ v₂) :=
  ⟨hv₁, hv₂⟩

private theorem normValTerm_mkProdFibRes
    {Z X Y S : RawOb} {f₀ g₀ u w vSyn s₁ s₂ : RawMor} {q : RawProof}
    (hS : S = .top) (hfEq : f₀ = .bang X) (hgEq : g₀ = .bang Y)
    (hf₀ : WfMor f₀ X S) (hg₀ : WfMor g₀ Y S)
    (hu : WfMor u Z X) (hwM : WfMor w Z Y)
    (hq : WfProof q Z S (.comp Z X S f₀ u) (.comp Z Y S g₀ w))
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (hfP : f₀.isPure = true) (hgP : g₀.isPure = true)
    (huP : u.isPure = true) (hwP : w.isPure = true) (hqP : q.isPure = true)
    (hvWf : WfMor vSyn .top Z) (hvP : vSyn.isPure = true)
    {v₁ : NormVal X s₁} {v₂ : NormVal Y s₂}
    (hv₁ : NormValTerm X v₁) (hv₂ : NormValTerm Y v₂)
    (p₁Raw : RawEq .top X (.comp .top (.fib X Y S f₀ g₀) X (.pi1 X Y S f₀ g₀) (.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn)) s₁)
    (p₂Raw : RawEq .top Y (.comp .top (.fib X Y S f₀ g₀) Y (.pi2 X Y S f₀ g₀) (.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w q) vSyn)) s₂) :
    NormValTerm (.fib X Y S f₀ g₀) (mkProdFibRes hS hfEq hgEq hf₀ hg₀ hu hwM hq hZ hX hY hfP hgP huP hwP hqP
      hvWf hvP v₁ v₂ p₁Raw p₂Raw).val := by
  cases hS; cases hfEq; cases hgEq
  exact ⟨hv₁, hv₂⟩

private theorem omegaIdStep_normValTerm {X' dom cod : RawOb} (X Y : RawOb) (g : RawMor) (mono : RawProof)
    (hId : g = .id X') (hw : WfMor (.omega X Y g mono) dom cod)
    (hfPure : (RawMor.omega X Y g mono).isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (hv : NormValTerm dom v) :
    NormValTerm cod (omegaIdStep X Y g mono hId hw hfPure v).val := by
  cases hId
  unfold omegaIdStep
  let inv := wfMor_omega_inv hw
  let idInv := wfMor_id_inv inv.2.2.1
  have hvFib : NormValTerm _ (inv.1 ▸ v) := normValTerm_cast inv.1 hv
  apply normValTerm_castNormRes inv.1 inv.2.1 rfl
  rcases idInv with ⟨h1, h2, _⟩
  cases h1; cases h2
  cases hV : (inv.1 ▸ v) with
  | fib _ _ _ _ _ _ _ _ _ vy _ p₁ _ _ =>
    rw [hV] at hvFib
    exact hvFib.1

private def isDivModFree (f : RawMor) : Bool :=
  if (eqMor? f divModSucc.raw).isSome then false
  else match f with
    | .comp _ _ _ g h => isDivModFree g && isDivModFree h
    | .fib _ _ _ _ _ _ u w _ => isDivModFree u && isDivModFree w
    | .curry _ _ _ body => isDivModFree body
    | .natRec _ z s => isDivModFree z && isDivModFree s
    | _ => true

private theorem divModStepBody_isDivModFree : isDivModFree divModStepBody.raw = true := rfl

private theorem isDivModFree_matchDivModFast_none {f : RawMor} {dom cod : RawOb}
    (hf : isDivModFree f = true) :
    matchDivModFast? f dom cod = none := by
  unfold isDivModFree at hf
  cases hEq : eqMor? f divModSucc.raw with
  | none =>
    unfold matchDivModFast?
    cases asNatProdOb? dom with
    | none => rfl
    | some _ =>
      dsimp only
      cases asNatProdOb? cod with
      | none => rfl
      | some _ =>
        dsimp only
        rw [hEq]
  | some _ =>
    rw [hEq] at hf
    cases hf

private def extractPairNatFst : {s : RawMor} → NormVal (rawProd .nat .nat) s → Nat
  | _, .fib _ _ _ _ _ _ _ _ _ (.nat k) _ _ _ _ => k

private def extractPairNatSnd : {s : RawMor} → NormVal (rawProd .nat .nat) s → Nat
  | _, .fib _ _ _ _ _ _ _ _ _ _ (.nat d) _ _ _ => d

private def DivModSuccTerminates : Prop :=
  ∀ k d : Nat, ∃ fuel res,
    evalDivModSucc fuel 0 k d = .ok res ∧ NormValTerm (rawProd .nat .nat) res.val

private theorem evalNorm_terminates_with (allowDivMod : Bool)
    (hDivOk : allowDivMod = true → DivModSuccTerminates) :
    ∀ (f : RawMor),
      (allowDivMod = false → isDivModFree f = true) →
      ∀ {dom cod : RawOb} (hw : WfMor f dom cod) (hfP : f.isPure = true),
        isCoreReadbackMor f = true → {vSyn : RawMor} → (v : NormVal dom vSyn) →
        NormValTerm dom v →
        ∃ fuel res, evalNorm fuel 0 f hw hfP v = .ok res ∧ NormValTerm cod res.val := by
  intro f hFree dom cod hw hfP hfC vSyn v hv
  cases hDm : matchDivModFast? f dom cod with
  | some p =>
    cases hAllow : allowDivMod with
    | false =>
      have hNone := isDivModFree_matchDivModFast_none (dom := dom) (cod := cod) (hFree hAllow)
      rw [hNone] at hDm
      cases hDm
    | true =>
      rcases p with ⟨⟨hDom, hCod, hfDm⟩⟩
      cases hDom
      have hv' : NormValTerm (rawProd .nat .nat) v := hv
      let k := extractPairNatFst v
      let d := extractPairNatSnd v
      rcases hDivOk hAllow k d with ⟨fuel, resDiv, hResDiv, hTermDiv⟩
      cases hOut : evalNorm (fuel + 1) 0 f hw hfP v with
      | error e =>
        cases v with
        | fib _ _ _ _ _ _ _ _ _ v₁ v₂ _ _ _ =>
          cases v₁ with
          | nat k' =>
            cases v₂ with
            | nat d' =>
              have hResDiv' : evalDivModSucc fuel 0 k' d' = .ok resDiv := hResDiv
              simp only [evalNorm, hDm] at hOut
              rw [hResDiv'] at hOut; cases hOut
      | ok res =>
        refine ⟨fuel + 1, res, hOut, ?_⟩
        cases v with
        | fib _ _ _ _ _ _ _ _ _ v₁ v₂ _ _ _ =>
          cases v₁ with
          | nat k' =>
            cases v₂ with
            | nat d' =>
              have hResDiv' : evalDivModSucc fuel 0 k' d' = .ok resDiv := hResDiv
              have hTermDiv' : NormValTerm (rawProd .nat .nat) resDiv.val := hTermDiv
              simp only [evalNorm, hDm] at hOut
              rw [hResDiv'] at hOut
              cases (Except.ok.inj hOut)
              exact normValTerm_castNormRes rfl hCod hfDm hTermDiv'
  | none =>
    have subFree :
        (allowDivMod = false → isDivModFree f = true) →
        match f with
        | .comp _ _ _ g h => (allowDivMod = false → isDivModFree g = true) ∧ (allowDivMod = false → isDivModFree h = true)
        | .fib _ _ _ _ _ _ u w _ => (allowDivMod = false → isDivModFree u = true) ∧ (allowDivMod = false → isDivModFree w = true)
        | .curry _ _ _ body => (allowDivMod = false → isDivModFree body = true)
        | .natRec _ z s => (allowDivMod = false → isDivModFree z = true) ∧ (allowDivMod = false → isDivModFree s = true)
        | _ => True := by
      intro hF
      cases f with
      | comp _ _ _ g h | fib _ _ _ _ _ _ g h _ | natRec _ g h =>
        constructor <;> intro hA <;> have hF' := hF hA <;> unfold isDivModFree at hF' <;> split at hF'
        · exact Bool.noConfusion hF'
        · exact bool_and_left' hF'
        · exact Bool.noConfusion hF'
        · exact bool_and_right' hF'
      | curry _ _ _ body =>
        intro hA
        have hF' := hF hA
        unfold isDivModFree at hF'
        split at hF'
        · exact Bool.noConfusion hF'
        · exact hF'
      | _ => trivial
    cases f with
    | id X =>
      cases hOut : evalNorm 1 0 (.id X) hw hfP v with
      | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut
        cases (Except.ok.inj hOut)
        exact normValTerm_castNormRes _ _ _ (normValTerm_cast _ hv)
    | comp _ _ _ g h =>
      let inv := wfMor_comp_inv hw
      have hgP : g.isPure = true := bool_and_right' (bool_and_left' hfP)
      have hhP : h.isPure = true := bool_and_right' hfP
      have hgC : isCoreReadbackMor g = true := bool_and_left' hfC
      have hhC : isCoreReadbackMor h = true := bool_and_right' hfC
      have hSub := subFree hFree
      have ⟨fH, rh, hResH, hTermH⟩ :=
        evalNorm_terminates_with allowDivMod hDivOk h hSub.2 inv.2.2.2 hhP hhC (inv.1 ▸ v)
          (normValTerm_cast inv.1 hv)
      have ⟨fG, rg, hResG, hTermG⟩ :=
        evalNorm_terminates_with allowDivMod hDivOk g hSub.1 inv.2.2.1 hgP hgC rh.val hTermH
      let fuelM := fH + fG
      have hResH' := evalNorm_fuel_mono (Nat.le_add_right fH fG) h inv.2.2.2 hhP (inv.1 ▸ v) hResH
      have hResG' := evalNorm_fuel_mono (Nat.add_comm fH fG ▸ Nat.le_add_right fG fH) g inv.2.2.1 hgP rh.val hResG
      cases hOut : evalNorm (fuelM + 1) 0 (.comp _ _ _ g h) hw hfP v with
      | error e =>
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hResH'] at hOut; dsimp only at hOut; rw [hResG'] at hOut; cases hOut
      | ok res =>
        refine ⟨fuelM + 1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hResH'] at hOut; dsimp only at hOut; rw [hResG'] at hOut
        cases (Except.ok.inj hOut)
        exact normValTerm_castNormRes inv.1 inv.2.1 rfl hTermG
    | bang X =>
      cases hOut : evalNorm 1 0 (.bang X) hw hfP v with
      | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut
        cases (Except.ok.inj hOut)
        exact normValTerm_castNormRes _ _ _ trivial
    | pi1 X' Y' S f₀ g₀ =>
      cases hOut : evalNorm 1 0 (.pi1 X' Y' S f₀ g₀) hw hfP v with
      | error e =>
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut
        rcases wfMor_pi1_inv hw with ⟨rfl, rfl, _, _⟩
        cases v with | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut
        rcases wfMor_pi1_inv hw with ⟨rfl, rfl, _, _⟩
        cases v with
        | fib _ _ _ _ _ _ _ _ _ v₁ _ _ _ _ =>
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes rfl rfl rfl hv.1
    | pi2 X' Y' S f₀ g₀ =>
      cases hOut : evalNorm 1 0 (.pi2 X' Y' S f₀ g₀) hw hfP v with
      | error e =>
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut
        rcases wfMor_pi2_inv hw with ⟨rfl, rfl, _, _⟩
        cases v with | fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut
        rcases wfMor_pi2_inv hw with ⟨rfl, rfl, _, _⟩
        cases v with
        | fib _ _ _ _ _ _ _ _ _ _ v₂ _ _ _ =>
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes rfl rfl rfl hv.2
    | fib X Y S Z f₀ g₀ u w q =>
      let inv := wfMor_fib_inv hw
      have huP : u.isPure = true := bool_and_right' (bool_and_left' (bool_and_left' hfP))
      have hwP : w.isPure = true := bool_and_right' (bool_and_left' hfP)
      have huC : isCoreReadbackMor u = true := bool_and_left' hfC
      have hwC : isCoreReadbackMor w = true := bool_and_right' hfC
      have hSub := subFree hFree
      have ⟨fU, ru, hResU, hTermU⟩ :=
        evalNorm_terminates_with allowDivMod hDivOk u hSub.1 inv.2.2.2.2.1 huP huC (inv.1 ▸ v)
          (normValTerm_cast inv.1 hv)
      have ⟨fW, rwM, hResW, hTermW⟩ :=
        evalNorm_terminates_with allowDivMod hDivOk w hSub.2 inv.2.2.2.2.2.1 hwP hwC (inv.1 ▸ v)
          (normValTerm_cast inv.1 hv)
      let fuelM := fU + fW
      have hResU' := evalNorm_fuel_mono (Nat.le_add_right fU fW) u inv.2.2.2.2.1 huP (inv.1 ▸ v) hResU
      have hResW' := evalNorm_fuel_mono (Nat.add_comm fU fW ▸ Nat.le_add_right fW fU) w inv.2.2.2.2.2.1 hwP (inv.1 ▸ v) hResW
      cases hLegs : matchProdFibLegs? inv.2.2.1 inv.2.2.2.1 with
      | none =>
        cases hOut : evalNorm (fuelM + 1) 0 (.fib X Y S Z f₀ g₀ u w q) hw hfP v with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hResU'] at hOut; dsimp only at hOut; rw [hResW'] at hOut; dsimp only at hOut; rw [hLegs] at hOut; cases hOut
        | ok res =>
          refine ⟨fuelM + 1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hResU'] at hOut; dsimp only at hOut; rw [hResW'] at hOut; dsimp only at hOut; rw [hLegs] at hOut
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes inv.1 inv.2.1 rfl (normValTerm_fib hTermU hTermW)
      | some pLegs =>
        rcases pLegs with ⟨⟨hSTop, hfEq, hgEq⟩⟩
        cases hOut : evalNorm (fuelM + 1) 0 (.fib X Y S Z f₀ g₀ u w q) hw hfP v with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hResU'] at hOut; dsimp only at hOut; rw [hResW'] at hOut; dsimp only at hOut; rw [hLegs] at hOut; cases hOut
        | ok res =>
          refine ⟨fuelM + 1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hResU'] at hOut; dsimp only at hOut; rw [hResW'] at hOut; dsimp only at hOut; rw [hLegs] at hOut
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes inv.1 inv.2.1 rfl
            (normValTerm_mkProdFibRes hSTop hfEq hgEq
              inv.2.2.1 inv.2.2.2.1 inv.2.2.2.2.1 inv.2.2.2.2.2.1 inv.2.2.2.2.2.2
              _ _ _ _ _ _ _ _ _ _ hTermU hTermW _ _)
    | eval X' Y' =>
      let inv := wfMor_eval_inv hw
      have hv' : NormValTerm (rawProd (RawOb.exp Y' X') X') (inv.1 ▸ v) := normValTerm_cast inv.1 hv
      cases hV : (inv.1 ▸ v : NormVal (.fib (.exp Y' X') X' .top (.bang (.exp Y' X')) (.bang X')) vSyn) with
      | fib _ _ _ _ _ _ _ _ _ vf va _ _ _ =>
        rw [hV] at hv'
        rcases hv' with ⟨hvf, hva⟩
        cases hVf : vf with
        | exp _ _ _ _ _ _ envVal body hWfBody hPureBody =>
          rw [hVf] at hvf
          rcases hvf va hva with ⟨fuelB, rBody, hResB, hTermB⟩
          cases hOut : evalNorm (fuelB + 1) 0 (.eval X' Y') hw hfP v with
          | error e =>
            dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only [mapNormRes] at hOut
            rw [hV, hVf] at hOut; simp only at hOut; rw [hResB] at hOut; cases hOut
          | ok res =>
            refine ⟨fuelB + 1, res, hOut, ?_⟩
            dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only [mapNormRes] at hOut
            rw [hV, hVf] at hOut; simp only at hOut; rw [hResB] at hOut
            cases (Except.ok.inj hOut)
            exact normValTerm_castNormRes inv.1 inv.2.1 rfl hTermB
    | curry X Y Z body =>
      let inv := wfMor_curry_inv hw
      have h1 := bool_and_left' hfP
      have h2 := bool_and_left' h1
      have hX := bool_and_left' h2
      have hZ := bool_and_right' h1
      have hBodyP := bool_and_right' hfP
      have hSub := subFree hFree
      have hvZ : NormValTerm Z (inv.1 ▸ v) := normValTerm_cast inv.1 hv
      cases hOut : evalNorm 1 0 (.curry X Y Z body) hw hfP v with
      | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut
        cases (Except.ok.inj hOut)
        refine normValTerm_castNormRes inv.1 inv.2.1 rfl ?_
        intro aSyn va hva
        exact evalNorm_terminates_with allowDivMod hDivOk body hSub inv.2.2.2.2.2 hBodyP hfC
          (mkProdPairVal inv.2.2.2.2.1 inv.2.2.1 hZ hX (inv.1 ▸ v) va)
          (normValTerm_mkProdPairVal inv.2.2.2.2.1 inv.2.2.1 hZ hX hvZ hva)
    | zero =>
      rcases wfMor_zero_inv hw with ⟨rfl, rfl⟩
      cases v with
      | top =>
        cases hOut : evalNorm 1 0 .zero hw hfP .top with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
        | ok res =>
          refine ⟨1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes rfl rfl rfl trivial
    | suc =>
      rcases wfMor_suc_inv hw with ⟨rfl, rfl⟩
      cases v with
      | nat n =>
        cases hOut : evalNorm 1 0 .suc hw hfP (.nat n) with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
        | ok res =>
          refine ⟨1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes rfl rfl rfl trivial
    | natRec X z s =>
      let inv := wfMor_natRec_inv hw
      have h1 := bool_and_left' hfP
      have hX := bool_and_left' h1
      have hzP := bool_and_right' h1
      have hsP := bool_and_right' hfP
      have hzC : isCoreReadbackMor z = true := bool_and_left' hfC
      have hsC : isCoreReadbackMor s = true := bool_and_right' hfC
      have hSub := subFree hFree
      have natRecTerm : ∀ n : Nat,
          ∃ fuel res,
            evalNatRec fuel 0 X z s inv.2.2.1 inv.2.2.2 hX hzP hsP n = .ok res ∧
            NormValTerm X res.val := by
        intro n
        induction n with
        | zero =>
          have ⟨fz, resZ, hZ, hTZ⟩ :=
            evalNorm_terminates_with allowDivMod hDivOk z hSub.1 inv.2.2.1 hzP hzC .top trivial
          cases hOut : evalNatRec (fz + 1) 0 X z s inv.2.2.1 inv.2.2.2 hX hzP hsP 0 with
          | error e => dsimp only [evalNatRec] at hOut; rw [hZ] at hOut; cases hOut
          | ok res =>
            refine ⟨fz + 1, res, hOut, ?_⟩
            dsimp only [evalNatRec] at hOut; rw [hZ] at hOut
            cases (Except.ok.inj hOut)
            exact hTZ
        | succ k ihK =>
          rcases ihK with ⟨fk, resK, hK, hTK⟩
          have ⟨fs, resNext, hS, hTS⟩ :=
            evalNorm_terminates_with allowDivMod hDivOk s hSub.2 inv.2.2.2 hsP hsC resK.val hTK
          let fm := fk + fs
          have hK' := evalNatRec_fuel_mono (Nat.le_add_right fk fs) X z s inv.2.2.1 inv.2.2.2 hX hzP hsP k hK
          have hS' := evalNorm_fuel_mono (Nat.add_comm fk fs ▸ Nat.le_add_right fs fk) s inv.2.2.2 hsP resK.val hS
          cases hOut : evalNatRec (fm + 1) 0 X z s inv.2.2.1 inv.2.2.2 hX hzP hsP (k + 1) with
          | error e => dsimp only [evalNatRec] at hOut; rw [hK'] at hOut; dsimp only at hOut; rw [hS'] at hOut; cases hOut
          | ok res =>
            refine ⟨fm + 1, res, hOut, ?_⟩
            dsimp only [evalNatRec] at hOut; rw [hK'] at hOut; dsimp only at hOut; rw [hS'] at hOut
            cases (Except.ok.inj hOut)
            exact hTS
      cases hV : (inv.1 ▸ v : NormVal .nat vSyn) with
      | nat n =>
        rcases natRecTerm n with ⟨fn, resN, hN, hTN⟩
        cases hOut : evalNorm (fn + 1) 0 (.natRec X z s) hw hfP v with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hV] at hOut; dsimp only at hOut; rw [hN] at hOut; cases hOut
        | ok res =>
          refine ⟨fn + 1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only at hOut; rw [hV] at hOut; dsimp only at hOut; rw [hN] at hOut
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes inv.1 inv.2.1 rfl hTN
    | true =>
      rcases wfMor_true_inv hw with ⟨rfl, rfl⟩
      cases v with
      | top =>
        cases hOut : evalNorm 1 0 .true hw hfP .top with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
        | ok res =>
          refine ⟨1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut
          cases (Except.ok.inj hOut)
          exact normValTerm_castNormRes rfl rfl rfl trivial
    | chi X Y g mono =>
      cases hOut : evalNorm 1 0 (.chi X Y g mono) hw hfP v with
      | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut
        cases (Except.ok.inj hOut)
        exact normValTerm_castNormRes _ _ _ trivial
    | omega X Y g mono =>
      cases g with
      | id X' =>
        cases hOut : evalNorm 1 0 (.omega X Y (.id X') mono) hw hfP v with
        | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
        | ok res =>
          refine ⟨1, res, hOut, ?_⟩
          dsimp only [evalNorm] at hOut; rw [hDm] at hOut; dsimp only [asIdMor?] at hOut
          cases (Except.ok.inj hOut)
          exact omegaIdStep_normValTerm X Y (.id X') mono rfl hw hfP v hv
      | comp _ _ _ _ _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
      | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | true | chi _ _ _ _
      | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ =>
        exact Bool.noConfusion hfC
    | im E B p =>
      cases hOut : evalNorm 1 0 (.im E B p) hw hfP v with
      | error e => dsimp only [evalNorm] at hOut; rw [hDm] at hOut; cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut; rw [hDm] at hOut
        cases (Except.ok.inj hOut)
        exact normValTerm_castNormRes _ _ _ trivial
    | imDescParam _ _ _ _ _ _ _ =>
      exact Bool.noConfusion hfC

private theorem evalDivModSucc_terminates : DivModSuccTerminates := by
  intro k d
  induction k with
  | zero =>
    cases hOut : evalDivModSucc 1 0 0 d with
    | error e => cases hOut
    | ok res =>
      refine ⟨1, res, hOut, ?_⟩
      cases (Except.ok.inj hOut)
      exact ⟨trivial, trivial⟩
  | succ k' ihK =>
    rcases ihK with ⟨f₁, resPrev, hPrev, hTermPrev⟩
    let vIn := mkProdPairVal (rawProd_wf .nat .nat) .nat (rawProd_isPure .nat .nat rfl rfl) rfl resPrev.val (.nat d)
    have hTermIn : NormValTerm (rawProd (rawProd .nat .nat) .nat) vIn := ⟨hTermPrev, trivial⟩
    have ⟨f₂, resNext, hNext, hTermNext⟩ :=
      evalNorm_terminates_with false (fun h => Bool.noConfusion h)
        divModStepBody.raw (fun _ => divModStepBody_isDivModFree)
        divModStepBody.wf divModStepBody_isPure divModStepBody_isCore vIn hTermIn
    let fm := f₁ + f₂
    have hPrev' := evalDivModSucc_fuel_mono (Nat.le_add_right f₁ f₂) hPrev
    have hNext' := evalNorm_fuel_mono (Nat.add_comm f₁ f₂ ▸ Nat.le_add_right f₂ f₁)
      divModStepBody.raw divModStepBody.wf divModStepBody_isPure vIn hNext
    cases hOut : evalDivModSucc (fm + 1) 0 (k' + 1) d with
    | error e => dsimp only [evalDivModSucc] at hOut; rw [hPrev'] at hOut; dsimp only at hOut; rw [hNext'] at hOut; cases hOut
    | ok res =>
      refine ⟨fm + 1, res, hOut, ?_⟩
      dsimp only [evalDivModSucc] at hOut; rw [hPrev'] at hOut; dsimp only at hOut; rw [hNext'] at hOut
      cases (Except.ok.inj hOut)
      exact hTermNext

theorem evalNorm_core_terminates {dom cod : RawOb} (f : RawMor)
    (hw : WfMor f dom cod) (hfP : f.isPure = true) (hfC : isCoreReadbackMor f = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (hv : NormValTerm dom v) :
    ∃ fuel res, evalNorm fuel 0 f hw hfP v = .ok res := by
  rcases evalNorm_terminates_with true (fun _ => evalDivModSucc_terminates)
      f (fun h => Bool.noConfusion h) hw hfP hfC v hv with
    ⟨fuel, res, hOk, _⟩
  exact ⟨fuel, res, hOk⟩

theorem readbackNat_core_terminates (pt : Ob.top ⟶ Ob.nat)
    (hPure : pt.isPure = true) (hCore : isCoreReadbackMor pt.raw = true) :
    ∃ fuel res, readbackNat pt fuel 0 = .ok res := by
  rcases evalNorm_core_terminates pt.raw pt.wf hPure hCore NormVal.top trivial with
    ⟨fuel, res, hEval⟩
  refine ⟨fuel, ?_⟩
  cases hOut : readbackNat pt fuel 0 with
  | error e =>
    exact False.elim (by
      unfold readbackNat readbackNatPure at hOut
      rw [checkPureMorFast_true pt.wf hPure] at hOut
      dsimp only at hOut
      erw [hEval] at hOut
      cases res with
      | mk _ val _ => cases val with | nat n => cases hOut)
  | ok resRb => exact ⟨resRb, rfl⟩

-- ============================================================
-- Section 6: Semantic Agreement (Erased Standard-Axiom Proofs)
-- ============================================================

section SemanticAgreement

theorem readbackNat_eq_sem {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel : Nat}
    {res : NatReadback pt}
    (_h : readbackNat pt fuel vmFuel = .ok res) :
    res.val = Protop.Eff.semMor pt.raw .top .nat () := by
  have hSound := Protop.Eff.proof_sound_nat res.proof (x₁ := ()) (x₂ := ()) (e := .unit)
    (by change Protop.Eff.semOb .top () () .unit; simp)
  change Protop.Eff.semMor pt.raw .top .nat () = Protop.Eff.semMor (Mor.numeral res.val).raw .top .nat () at hSound
  rw [Protop.Eff.semMor_numeral] at hSound
  exact hSound.symm

theorem readbackNat_eq_evalNat {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel evalFuel n : Nat}
    {res : NatReadback pt}
    (hRb : readbackNat pt fuel vmFuel = .ok res)
    (hEval : Protop.VM.evalNat evalFuel pt = .ok n) :
    res.val = n := by
  rcases Protop.Eff.adequacy_nat pt with ⟨fuelSem, hEvalSem⟩
  have hEq : n = Protop.Eff.semMor pt.raw .top .nat () :=
    Protop.Eff.eval_eq_of_proof (Proof.refl pt) hEval hEvalSem
  exact (readbackNat_eq_sem hRb).trans hEq.symm

theorem readbackNatPair_eq_sem {pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)} {fuel vmFuel : Nat}
    {res : NatPairReadback pt}
    (_h : readbackNatPair pt fuel vmFuel = .ok res) :
    res.fstVal = Protop.Eff.semMor (Mor.fst ∘ pt).raw .top .nat () ∧
    res.sndVal = Protop.Eff.semMor (Mor.snd ∘ pt).raw .top .nat () := by
  have hFst : (Mor.fst ∘ pt) ≅ Mor.numeral res.fstVal :=
    Proof.compCongR Mor.fst res.proof ⟫ Proof.pair1 (Mor.numeral res.fstVal) (Mor.numeral res.sndVal)
  have hSnd : (Mor.snd ∘ pt) ≅ Mor.numeral res.sndVal :=
    Proof.compCongR Mor.snd res.proof ⟫ Proof.pair2 (Mor.numeral res.fstVal) (Mor.numeral res.sndVal)
  have h1 := Protop.Eff.proof_sound_nat hFst (x₁ := ()) (x₂ := ()) (e := .unit)
    (by change Protop.Eff.semOb .top () () .unit; simp)
  have h2 := Protop.Eff.proof_sound_nat hSnd (x₁ := ()) (x₂ := ()) (e := .unit)
    (by change Protop.Eff.semOb .top () () .unit; simp)
  change Protop.Eff.semMor (Mor.fst ∘ pt).raw .top .nat () =
      Protop.Eff.semMor (Mor.numeral res.fstVal).raw .top .nat () at h1
  change Protop.Eff.semMor (Mor.snd ∘ pt).raw .top .nat () =
      Protop.Eff.semMor (Mor.numeral res.sndVal).raw .top .nat () at h2
  rw [Protop.Eff.semMor_numeral] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

end SemanticAgreement

end Protop.Canonicity
