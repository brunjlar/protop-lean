import Protop

set_option relaxedAutoImplicit false

open Protop
open Protop.Canonicity
open Protop.Internal

-- ============================================================
-- 1. Zero-Axiom Raw Lifting Sanity Checks
-- ============================================================

def rawSevenTyped :=
  Mor.ofPureRawTyped (X := Ob.top) (Y := Ob.nat) (Mor.numeral 7).raw (Mor.numeral 7).wf (Mor.numeral_isPure 7)

example : rawSevenTyped.1.raw = (Mor.numeral 7).raw := rawSevenTyped.2.1
example : rawSevenTyped.1.isPure = true := rawSevenTyped.2.2

def rawSevenReflTyped :=
  Proof.ofPureRawTyped (X := Ob.top) (Y := Ob.nat) (f := Mor.numeral 7) (g := Mor.numeral 7)
    (Proof.refl (Mor.numeral 7)).raw (Proof.refl (Mor.numeral 7)).wf
    (Proof.refl_isPure (Mor.numeral_isPure 7))

example : rawSevenReflTyped.1.raw = (Proof.refl (Mor.numeral 7)).raw := rawSevenReflTyped.2.1
example : rawSevenReflTyped.1.isPure = true := rawSevenReflTyped.2.2

-- Standalone DAG verifier soundness: prefix/independent verification implies self-contained endpoint validity
example {ep : DagEndpointSpec} {cert : DagCert} {vp : VerifiedEndpointProof}
    (h : verifyDagCertPrefix ep cert = some vp) :
    verifyEndpointDag ep = some vp.epSpec :=
  verifyDagCertPrefix_implies_endpoint_valid h

example {ep : DagEndpointSpec} {cert : DagCert} {vp : VerifiedEndpointProof}
    (h : verifyDagCertAgainstDag ep cert = some vp) :
    verifyEndpointDag ep = some vp.epSpec :=
  verifyDagCertAgainstDag_implies_endpoint_valid h

example {pt : Ob.top ⟶ Ob.nat} {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {res : NatReadback pt} (h : readbackNat pt fuel₁ vmFuel = .ok res) :
    readbackNat pt fuel₂ vmFuel = .ok res :=
  readbackNat_fuel_mono hle h

-- ============================================================
-- 2. Closed Natural Canonicity (`pt ≅ Mor.numeral n` & Readback)
-- ============================================================

theorem addPt_isPure (m n : Nat) : (Protop.Examples.addPt m n).isPure = true :=
  Mor.comp_isPure Protop.add_isPure (Mor.pair_isPure (Mor.numeral_isPure m) (Mor.numeral_isPure n))

theorem sucMono_isPure : Protop.Examples.sucMono.isPure = true := by
  prove_pure

theorem posProof_isPure (n : Nat) : (Protop.Examples.posProof n).isPure = true := by
  have _ := sucMono_isPure
  prove_pure

theorem predViaOmega_isPure (n : Nat) : (Protop.Examples.predViaOmega n).isPure = true :=
  Mor.omegaOf_isPure Mor.suc_isPure sucMono_isPure (Mor.numeral_isPure (n + 1)) (posProof_isPure n)

-- Concrete closed terms (canonical witness + semantic agreement)
example : ∃ n : Nat, ∃ p : Mor.numeral 42 ≅ Mor.numeral n, p.isPure = true :=
  pure_canonicity_nat (Mor.numeral 42) (Mor.numeral_isPure 42)

example : ∃ p : Mor.numeral 42 ≅ Mor.numeral (Protop.Eff.semMor (Mor.numeral 42).raw .top .nat ()),
    p.isPure = true :=
  pure_canonicity_nat_eq_sem (Mor.numeral 42) (Mor.numeral_isPure 42)

example : ∃ p : Protop.Examples.addPt 17 25 ≅
    Mor.numeral (Protop.Eff.semMor (Protop.Examples.addPt 17 25).raw .top .nat ()),
    p.isPure = true :=
  pure_canonicity_nat_eq_sem (Protop.Examples.addPt 17 25) (addPt_isPure 17 25)

example : ∃ p : Protop.Examples.predViaOmega 41 ≅
    Mor.numeral (Protop.Eff.semMor (Protop.Examples.predViaOmega 41).raw .top .nat ()),
    p.isPure = true :=
  pure_canonicity_nat_eq_sem (Protop.Examples.predViaOmega 41) (predViaOmega_isPure 41)

-- Large pure analysis terms (reusing precomputed `*_isPure` certificates)
example : ∃ n : Nat, ∃ p : Protop.Analysis.Examples.exDiv42By5 ≅ Mor.numeral n, p.isPure = true :=
  pure_canonicity_nat Protop.Analysis.Examples.exDiv42By5 Protop.Analysis.Examples.exDiv42By5_isPure

example : ∃ p : Protop.Analysis.Examples.exFloor10Sqrt2C ≅
    Mor.numeral (Protop.Eff.semMor Protop.Analysis.Examples.exFloor10Sqrt2C.raw .top .nat ()),
    p.isPure = true :=
  pure_canonicity_nat_eq_sem
    Protop.Analysis.Examples.exFloor10Sqrt2C
    Protop.Analysis.Examples.exFloor10Sqrt2C_isPure

example : ∃ p : Protop.Analysis.Examples.exRoundSqrt2CSq ≅
    Mor.numeral (Protop.Eff.semMor Protop.Analysis.Examples.exRoundSqrt2CSq.raw .top .nat ()),
    p.isPure = true :=
  pure_canonicity_nat_eq_sem
    Protop.Analysis.Examples.exRoundSqrt2CSq
    Protop.Analysis.Examples.exRoundSqrt2CSq_isPure

-- Readback bundle (`pureReadbackNat`) & CEK reflection (`pure_eval_reflects`)
noncomputable def readbackFloor10Sqrt2C :=
  pureReadbackNat
    Protop.Analysis.Examples.exFloor10Sqrt2C
    Protop.Analysis.Examples.exFloor10Sqrt2C_isPure

example : ∃ p : Mor.numeral 3 ≅ Mor.numeral 3, p.isPure = true :=
  pure_eval_reflects (Mor.numeral_isPure 3) (by rfl : Protop.VM.evalNat 20 (Mor.numeral 3) = .ok 3)

example : ∃ p : Protop.Examples.addPt 17 25 ≅ Mor.numeral 42, p.isPure = true :=
  pure_eval_reflects (addPt_isPure 17 25) (by rfl : Protop.VM.evalNat 200 (Protop.Examples.addPt 17 25) = .ok 42)

-- Quotient bijection `PureHom Ob.top Ob.nat ≃ Nat`
example (a : PureMor Ob.top Ob.nat) :
    pureHomTopNatEquiv.invFun (pureHomTopNatEquiv.toFun (Quotient.mk _ a)) = Quotient.mk _ a :=
  pureHomTopNatEquiv.left_inv (Quotient.mk _ a)

example (n : Nat) :
    pureHomTopNatEquiv.toFun (pureHomTopNatEquiv.invFun n) = n :=
  pureHomTopNatEquiv.right_inv n

-- Equality reflection & compositional pair canonicity (derived probes)
example : PureEq (Protop.Examples.addPt 1 2) (Mor.numeral 3) ↔ 3 = 3 :=
  pureEq_iff_same_successful_outputs (Protop.Examples.addPt 1 2) (Mor.numeral 3)
    (addPt_isPure 1 2) (Mor.numeral_isPure 3)
    (by rfl : Protop.VM.evalNat 200 (Protop.Examples.addPt 1 2) = .ok 3)
    (by rfl : Protop.VM.evalNat 20 (Mor.numeral 3) = .ok 3)

example (f g : Ob.top ⟶ Ob.nat) (hf : f.isPure = true) (hg : g.isPure = true)
    {fuelF fuelG m n : Nat}
    (ef : Protop.VM.evalNat fuelF f = .ok m) (eg : Protop.VM.evalNat fuelG g = .ok n) :
    PureEq f g ↔ m = n :=
  pureEq_iff_same_successful_outputs f g hf hg ef eg

example (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hp : pt.isPure = true) :
    ∃ m n : Nat, ∃ p : pt ≅ Mor.pair (Mor.numeral m) (Mor.numeral n), p.isPure = true :=
  pure_canonicity_nat_pair pt hp

example : ∃ m n : Nat, ∃ p :
    Mor.pair (Protop.Examples.addPt 17 25) (Mor.numeral 7) ≅ Mor.pair (Mor.numeral m) (Mor.numeral n),
    p.isPure = true :=
  pure_canonicity_nat_pair
    (Mor.pair (Protop.Examples.addPt 17 25) (Mor.numeral 7))
    (Mor.pair_isPure (addPt_isPure 17 25) (Mor.numeral_isPure 7))

-- ============================================================
-- 3. Global Image Existence & Pure Existential Witness Extraction
-- ============================================================

def pairSndSelfEq : Pred (Ob.top ×ₜ Ob.nat) :=
  (Mor.snd (X := Ob.top) (Y := Ob.nat)) =ₜ Mor.snd

theorem pairSndSelfEq_isPure : pairSndSelfEq.isPure = true :=
  eq_isPure (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure) (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure)

def pairSndSelfEqValid : Valid (existsₜ pairSndSelfEq) :=
  let wit : Ob.top ⟶ Ob.nat := Mor.numeral 7
  let subPair : Ob.top ⟶ (Ob.top ×ₜ Ob.nat) := Mor.pair Mor.id wit
  let reflPrf : Valid ((Mor.snd ∘ subPair) =ₜ (Mor.snd ∘ subPair)) :=
    eqRefl (Mor.snd (X := Ob.top) (Y := Ob.nat) ∘ subPair)
  let bodyValid : Valid (pairSndSelfEq ∘ subPair) :=
    validCong (Proof.sym (eqSubstMap subPair (Mor.snd (X := Ob.top) (Y := Ob.nat)) Mor.snd)) reflPrf
  existsIntroValid wit bodyValid

theorem pairSndSelfEqValid_isPure : pairSndSelfEqValid.isPure = true := by
  have hWit : (Mor.numeral 7).isPure = true := Mor.numeral_isPure 7
  have hSub : (Mor.pair (Mor.id (X := Ob.top)) (Mor.numeral 7)).isPure = true :=
    Mor.pair_isPure (Mor.id_isPure Ob.top_isPure) hWit
  have hSnd : (Mor.snd (X := Ob.top) (Y := Ob.nat)).isPure = true :=
    Mor.snd_isPure Ob.top_isPure Ob.nat_isPure
  have hRefl : (eqRefl (Mor.snd (X := Ob.top) (Y := Ob.nat) ∘ Mor.pair Mor.id (Mor.numeral 7))).isPure = true :=
    eqRefl_isPure (Mor.comp_isPure hSnd hSub)
  have hBody :
      (validCong
        (Proof.sym (eqSubstMap (Mor.pair Mor.id (Mor.numeral 7)) (Mor.snd (X := Ob.top) (Y := Ob.nat)) Mor.snd))
        (eqRefl (Mor.snd (X := Ob.top) (Y := Ob.nat) ∘ Mor.pair Mor.id (Mor.numeral 7)))).isPure = true :=
    validCong_isPure (Proof.sym_isPure (eqSubstMap_isPure hSub hSnd hSnd)) hRefl
  exact existsIntroValid_isPure hBody

example : ∃ e : Ob.top ⟶ Comp pairSndSelfEq, e.isPure = true :=
  pure_im_existence
    (Mor.fst ∘ compInc pairSndSelfEq)
    (Mor.comp_isPure (Mor.fst_isPure Ob.top_isPure Ob.nat_isPure) (compInc_isPure pairSndSelfEq_isPure))
    ⟨pairSndSelfEqValid, pairSndSelfEqValid_isPure⟩

example : ∃ x : Ob.top ⟶ Ob.nat, x.isPure = true ∧
    ∃ q' : Valid (pairSndSelfEq ∘ Mor.pair Mor.id x), q'.isPure = true :=
  pure_exists_witness pairSndSelfEq pairSndSelfEq_isPure ⟨pairSndSelfEqValid, pairSndSelfEqValid_isPure⟩

-- ============================================================
-- 4. Runtime Check of Executed Terms
--    (VM numeric execution `evalNat`, distinct from noncomputable `pureReadbackNat`)
-- ============================================================

#eval (do
  let check (label : String) (pt : Ob.top ⟶ Ob.nat) (expected : Nat) : IO Unit := do
    match Protop.VM.evalNat Protop.Examples.defaultFuel pt with
    | .ok n =>
      if n != expected then
        throw (IO.userError s!"Canonicity test `{label}` mismatch: got {n}, expected {expected}")
    | .error err =>
      throw (IO.userError s!"Canonicity test `{label}` failed: {err}")
  check "addPt 17 25" (Protop.Examples.addPt 17 25) 42
  check "predViaOmega 41" (Protop.Examples.predViaOmega 41) 41
  check "exDiv42By5" Protop.Analysis.Examples.exDiv42By5 8
  check "exFloor10Sqrt2C" Protop.Analysis.Examples.exFloor10Sqrt2C 14
  check "exRoundSqrt2CSq" Protop.Analysis.Examples.exRoundSqrt2CSq 2
  IO.println "Canonicity tests passed."
  : IO Unit)

-- ============================================================
-- 5. Track B2 Metatheoretic Product / Sum / Disjunction Normal Forms
-- ============================================================

example :
    (∃ qP : Valid (tt (Γ := Ob.top)), qP.isPure = true) ∨
    (∃ qQ : Valid (ff (Γ := Ob.top)), qQ.isPure = true) :=
  let hValid : Valid (tt (Γ := Ob.top) ∨ₜ ff (Γ := Ob.top)) :=
    orIntro1Valid (Proof.refl (tt (Γ := Ob.top)))
  pure_disjunction rfl rfl ⟨hValid, orIntro1Valid_isPure (Proof.refl_isPure rfl) rfl⟩

example (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hpt : pt.isPure = true)
    (m n : Nat) (p₁ : (Mor.fst ∘ pt) ≅ Mor.numeral m) (hp₁ : p₁.isPure = true)
    (p₂ : (Mor.snd ∘ pt) ≅ Mor.numeral n) (hp₂ : p₂.isPure = true) :
    ∃ p : pt ≅ Mor.pair (Mor.numeral m) (Mor.numeral n), p.isPure = true :=
  pure_canonicity_prod hpt (Mor.numeral_isPure m) (Mor.numeral_isPure n) p₁ hp₁ p₂ hp₂

example (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat)) (hpt : pt.isPure = true) :
    (∃ x : Ob.top ⟶ Ob.nat, x.isPure = true ∧ ∃ p : pt ≅ (inl ∘ x), p.isPure = true) ∨
    (∃ y : Ob.top ⟶ Ob.nat, y.isPure = true ∧ ∃ p : pt ≅ (inr ∘ y), p.isPure = true) :=
  pure_canonicity_coprod pt hpt

example :
    (∃ n : Nat, ∃ p : (inl (X := Ob.nat) (Y := Ob.nat) ∘ Protop.Examples.addPt 17 25) ≅
        (inl (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral n), p.isPure = true) ∨
    (∃ n : Nat, ∃ p : (inl (X := Ob.nat) (Y := Ob.nat) ∘ Protop.Examples.addPt 17 25) ≅
        (inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral n), p.isPure = true) :=
  pure_canonicity_nat_coprod (inl ∘ Protop.Examples.addPt 17 25)
    (Mor.comp_isPure (inl_isPure rfl rfl) (addPt_isPure 17 25))

example :
    (∃ n : Nat, ∃ p : (inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 7) ≅
        (inl (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral n), p.isPure = true) ∨
    (∃ n : Nat, ∃ p : (inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 7) ≅
        (inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral n), p.isPure = true) :=
  pure_canonicity_nat_coprod (inr ∘ Mor.numeral 7)
    (Mor.comp_isPure (inr_isPure rfl rfl) (Mor.numeral_isPure 7))

example :
    ¬ Nonempty ((inl (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 0) ≅
                (inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 0)) :=
  pure_coprod_disjoint (Mor.numeral 0) (Mor.numeral 0)

-- ============================================================
-- 6. Track B2 Compile-Time Readback & Impurity Rejection Contracts
-- ============================================================

example :
    readbackNat Protop.Analysis.Examples.exRoundSqrt2DSq = .error .impureTerm :=
  readbackNat_impure Protop.Analysis.Examples.exRoundSqrt2DSq_not_pure

example :
    readbackNat Protop.Analysis.Examples.exRound10Sqrt2D = .error .impureTerm :=
  readbackNat_impure Protop.Analysis.Examples.exRound10Sqrt2D_not_pure

private def idMono (X : Ob) : Mor.pi1 (Mor.id (X := X)) Mor.id ≅ Mor.pi2 (Mor.id (X := X)) Mor.id :=
  Proof.sym (Proof.leftId _) ⟫ Proof.pi1Pi2 Mor.id Mor.id ⟫ Proof.leftId _

private def omegaId (X : Ob) : X ⟶ X :=
  let mono := idMono X
  Mor.omega mono ∘ Mor.fib (Mor.chi mono) Mor.true Mor.id (Mor.bang X) (Proof.chiComm mono)

private theorem idMono_isPure {X : Ob} (hx : X.isPure = true) : (idMono X).isPure = true := by
  dsimp only [idMono]
  prove_pure

private theorem omegaId_isPure {X : Ob} (hx : X.isPure = true) : (omegaId X).isPure = true := by
  have _ := idMono_isPure hx
  dsimp only [omegaId]
  prove_pure

private def exponentialOmega : Ob.top ⟶ Ob.nat :=
  let funId : Ob.top ⟶ (Ob.nat ^ₜ Ob.nat) := Mor.curry (Mor.snd (X := Ob.top) (Y := Ob.nat))
  Mor.eval ∘ Mor.pair (omegaId (Ob.nat ^ₜ Ob.nat) ∘ funId) (Mor.numeral 3)

private theorem exponentialOmega_isPure : exponentialOmega.isPure = true := by
  have _ := omegaId_isPure (X := Ob.nat ^ₜ Ob.nat) rfl
  dsimp only [exponentialOmega]
  prove_pure

example {fuel vmFuel : Nat} {e : ReadbackError}
    (hErr : readbackNat (Protop.Examples.addPt 17 25) fuel vmFuel = .error e) : e = .outOfFuel :=
  readbackNat_core_no_unsupported (addPt_isPure 17 25) rfl hErr

example {fuel vmFuel : Nat} {e : ReadbackError}
    (hErr : readbackNat exponentialOmega fuel vmFuel = .error e) : e = .outOfFuel :=
  readbackNat_core_no_unsupported exponentialOmega_isPure rfl hErr

example {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel : Nat} {res : NatReadback pt}
    (h : readbackNat pt fuel vmFuel = .ok res) : PureEq pt (Mor.numeral res.val) :=
  readbackNat_pureEq h

example {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel : Nat} {res : NatReadback pt}
    (h : readbackNat pt fuel vmFuel = .ok res) :=
  readbackNat_verifyPureProof h

example {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel evalFuel n : Nat} {res : NatReadback pt}
    (hRb : readbackNat pt fuel vmFuel = .ok res)
    (hEval : Protop.VM.evalNat evalFuel pt = .ok n) : res.val = n :=
  readbackNat_eq_evalNat hRb hEval

example {pt : Ob.top ⟶ Ob.nat} {fuel vmFuel : Nat} {res : NatReadback pt}
    (hRb : readbackNat pt fuel vmFuel = .ok res) :
    res.val = Protop.Eff.semMor pt.raw .top .nat () :=
  readbackNat_eq_sem hRb

example {pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)} {fuel vmFuel : Nat} {res : NatPairReadback pt}
    (hRb : readbackNatPair pt fuel vmFuel = .ok res) :
    res.fstVal = Protop.Eff.semMor (Mor.fst ∘ pt).raw .top .nat () ∧
    res.sndVal = Protop.Eff.semMor (Mor.snd ∘ pt).raw .top .nat () :=
  readbackNatPair_eq_sem hRb

example :
    certifyPureProof (Mor.numeral 7) (Mor.numeral 7) (Proof.refl (Mor.numeral 7)).raw =
      some (Proof.ofPureRawTyped (Proof.refl (Mor.numeral 7)).raw
        (Proof.refl (Mor.numeral 7)).wf (Proof.refl_isPure (Mor.numeral_isPure 7))) :=
  certifyPureProof_complete (Proof.refl (Mor.numeral 7)) (Proof.refl_isPure (Mor.numeral_isPure 7))

example {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod) (hfP : f.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) {res}
    (h : evalNorm fuel₁ vmFuel f hw hfP v = .ok res) :
    evalNorm fuel₂ vmFuel f hw hfP v = .ok res :=
  evalNorm_fuel_mono hle f hw hfP v h

example {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod) (hfP : f.isPure = true)
    (hfC : isCoreReadbackMor f = true) {vSyn : RawMor} (v : NormVal dom vSyn)
    (hv : NormValTerm dom v) :
    ∃ fuel res, evalNorm fuel 0 f hw hfP v = .ok res :=
  evalNorm_core_terminates f hw hfP hfC v hv

example :
    ∃ fuel res, readbackNat (Protop.Examples.addPt 17 25) fuel 0 = .ok res :=
  readbackNat_core_terminates (Protop.Examples.addPt 17 25) (addPt_isPure 17 25) rfl

example {cod : RawOb} (f : RawMor) (hw : WfMor f .top cod) (hfP : f.isPure = true) :
    ∃ fuel res, evalNorm fuel 0 f hw hfP NormVal.top = .ok res :=
  evalNorm_terminates f hw hfP

example (pt : Ob.top ⟶ Ob.nat) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackNat pt fuel 0 = .ok res :=
  readbackNat_terminates pt hPure

example (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackNatPair pt fuel 0 = .ok res :=
  readbackNatPair_terminates pt hPure

example {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod) (hfP : f.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn)
    {r : Except ReadbackError (NormRes dom cod f vSyn)}
    (hr : r ≠ .error .outOfFuel) (h : evalNorm fuel₁ vmFuel f hw hfP v = r) :
    evalNorm fuel₂ vmFuel f hw hfP v = r :=
  evalNorm_nonFuel_mono hle f hw hfP v hr h

example {pt : Ob.top ⟶ Ob.nat} {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {r : Except ReadbackError (NatReadback pt)}
    (hr : r ≠ .error .outOfFuel) (h : readbackNat pt fuel₁ vmFuel = r) :
    readbackNat pt fuel₂ vmFuel = r :=
  readbackNat_nonFuel_mono hle hr h

example {pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)} {fuel₁ fuel₂ vmFuel : Nat}
    (hle : fuel₁ ≤ fuel₂) {res : NatPairReadback pt}
    (h : readbackNatPair pt fuel₁ vmFuel = .ok res) :
    readbackNatPair pt fuel₂ vmFuel = .ok res :=
  readbackNatPair_fuel_mono hle h

example {α : Type} (run : Nat → Except ReadbackError α)
    {startFuel r₁ r₂ : Nat} {a : α} (hle : r₁ ≤ r₂)
    (h : runDoublingFuel run startFuel r₁ = .ok a) :
    runDoublingFuel run startFuel r₂ = .ok a :=
  runDoublingFuel_mono run hle h

example {α : Type} (run : Nat → Except ReadbackError α)
    (hMono : ∀ f₁ f₂ a, f₁ ≤ f₂ → run f₁ = .ok a → run f₂ = .ok a)
    (hNoErr : ∀ f e, run f = .error e → e = .outOfFuel)
    {targetFuel : Nat} {res : α} (hOk : run targetFuel = .ok res)
    (startFuel : Nat) :
    ∃ maxRounds, runDoublingFuel run startFuel maxRounds = .ok res :=
  runDoublingFuel_reaches run hMono hNoErr hOk startFuel

example {cod : RawOb} (f : RawMor) (hw : WfMor f .top cod) (hfP : f.isPure = true)
    {fuel : Nat} {e : ReadbackError}
    (hErr : evalNorm fuel 0 f hw hfP NormVal.top = .error e) : e = .outOfFuel :=
  evalNorm_no_nonfuel_error f hw hfP hErr

example (pt : Ob.top ⟶ Ob.nat) (hPure : pt.isPure = true) {fuel : Nat} {e : ReadbackError}
    (hErr : readbackNat pt fuel 0 = .error e) : e = .outOfFuel :=
  readbackNat_no_nonfuel_error pt hPure hErr

example (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hPure : pt.isPure = true)
    {fuel : Nat} {e : ReadbackError}
    (hErr : readbackNatPair pt fuel 0 = .error e) : e = .outOfFuel :=
  readbackNatPair_no_nonfuel_error pt hPure hErr

example (pt : Ob.top ⟶ Ob.nat) (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackNatAuto pt startFuel maxRounds = .ok res :=
  readbackNatAuto_terminates pt hPure startFuel

example (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hPure : pt.isPure = true)
    (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackNatPairAuto pt startFuel maxRounds = .ok res :=
  readbackNatPairAuto_terminates pt hPure startFuel

namespace ImageDescentBetaRegression

def E : Ob := Ob.nat
def P : Ob := Ob.top
def pr : E ⟶ E := Mor.id ∘ Mor.id
def K : Ob := Ob.fib pr pr
def body : (Ob.top ×ₜ Ob.nat) ⟶ Ob.omega :=
  Mor.true ∘ Mor.bang (Ob.top ×ₜ Ob.nat)
def close : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) := Mor.curry body
def f : (P ×ₜ E) ⟶ (Ob.omega ^ₜ Ob.nat) := close ∘ Mor.bang (P ×ₜ E)
def m₁ : (P ×ₜ K) ⟶ (P ×ₜ E) :=
  Mor.fib (Mor.bang P) (Mor.bang E)
    (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang K))
    (Mor.pi1 pr pr ∘ Mor.pi2 (Mor.bang P) (Mor.bang K))
    (Proof.term _ _)
def m₂ : (P ×ₜ K) ⟶ (P ×ₜ E) :=
  Mor.fib (Mor.bang P) (Mor.bang E)
    (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang K))
    (Mor.pi2 pr pr ∘ Mor.pi2 (Mor.bang P) (Mor.bang K))
    (Proof.term _ _)
def hResp : (f ∘ m₁) ≅ (f ∘ m₂) :=
  Proof.ass close (Mor.bang (P ×ₜ E)) m₁ ⟫
  Proof.compCongR close (Proof.term _ _) ⟫
  Proof.sym (Proof.ass close (Mor.bang (P ×ₜ E)) m₂)
def imMap : (P ×ₜ E) ⟶ (P ×ₜ Ob.fib (Mor.im pr) Mor.true) :=
  Mor.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im pr) Mor.true))
    (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang E))
    (Mor.fib (Mor.im pr) Mor.true pr (Mor.bang E) (Proof.imIntro pr) ∘
      Mor.pi2 (Mor.bang P) (Mor.bang E))
    (Proof.term _ _)
def input : Ob.top ⟶ (P ×ₜ E) := Mor.pair Mor.id (Mor.numeral 7)
def left : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) :=
  (Mor.imDescParam pr f hResp ∘ imMap) ∘ input
def right : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) := f ∘ input
def betaClosed : left ≅ right :=
  Proof.compCongL (Proof.imDescParamBeta pr f hResp) input
def app (x : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat)) : Ob.top ⟶ Ob.omega :=
  Mor.eval ∘ Mor.pair x (Mor.numeral 5)
def appsEq : app left ≅ app right :=
  Proof.compCongR Mor.eval (Proof.pairCong betaClosed (Proof.refl (Mor.numeral 5)))
def rightClose : right ≅ (close ∘ Mor.id) :=
  Proof.ass close (Mor.bang (P ×ₜ E)) input ⟫
  Proof.compCongR close (Proof.term _ _)
def appRightTrue : app right ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.compCongR Mor.eval (Proof.pairCong rightClose (Proof.refl (Mor.numeral 5))) ⟫
  Proof.betaExp body Mor.id (Mor.numeral 5) ⟫
  Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.pair Mor.id (Mor.numeral 5)) ⟫
  Proof.compCongR Mor.true (Proof.term _ _)
def truthLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.sym appRightTrue ⟫ Proof.sym appsEq ⟫ appsEq ⟫ appRightTrue
def point (reverseLoop : Bool) : Ob.top ⟶ Ob.nat :=
  Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42)
    (Protop.Examples.posProof 41 ⟫
      (if reverseLoop then Proof.sym truthLoop else truthLoop))
def point_eq41 (reverseLoop : Bool) : point reverseLoop ≅ Mor.numeral 41 :=
  Proof.toMonic Protop.Examples.sucMono
    (Proof.omegaOfComm Protop.Examples.sucMono (Mor.numeral 42)
      (Protop.Examples.posProof 41 ⟫
        (if reverseLoop then Proof.sym truthLoop else truthLoop)))
theorem point_isPure (reverseLoop : Bool) : (point reverseLoop).isPure = true := by
  cases reverseLoop <;> rfl
theorem point_eq41_isPure (reverseLoop : Bool) : (point_eq41 reverseLoop).isPure = true := by
  cases reverseLoop <;> rfl

def runCheck (reverseLoop : Bool) : IO Unit := do
  let label := if reverseLoop then "ImageDescentBetaRegression bwd" else "ImageDescentBetaRegression fwd"
  let pt := point reverseLoop
  match hResp.raw with
  | .refl _ _ _ => throw (IO.userError s!"{label}: hResp unexpectedly reflexive")
  | _ => pure ()
  match (Proof.imDescParamBeta pr f hResp).raw with
  | .imDescParamBeta _ _ _ _ _ _ _ => pure ()
  | _ => throw (IO.userError s!"{label}: imDescParamBeta constructor absent")
  if !pt.isPure || isCoreReadbackMor pt.raw then
    throw (IO.userError s!"{label}: expected pure noncore point")
  match Protop.VM.evalNat 1000000 pt with
  | .error e => throw (IO.userError s!"{label}: VM failed: {repr e}")
  | .ok n => if n != 41 then throw (IO.userError s!"{label}: VM got {n}")
  match readbackNat pt defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"{label}: readbackNat (vmFuel=0) failed: {repr e}")
  | .ok r =>
    if r.val != 41 then throw (IO.userError s!"{label}: wrong numeral {r.val}")
    match rawProofToDag r.rawProof with
    | none => throw (IO.userError s!"{label}: rawProofToDag failed")
    | some cert =>
      if (verifyDagCertEndpointsWf pt.wf (Mor.numeral 41).wf cert).isNone then
        throw (IO.userError s!"{label}: verifyDagCertEndpointsWf failed")
      if (certifyDagCert pt (Mor.numeral 41) cert).isNone then
        throw (IO.userError s!"{label}: certifyDagCert failed")
      if (verifyDagCertEndpointsWf pt.wf (Mor.numeral 42).wf cert).isSome then
        throw (IO.userError s!"{label}: accepted wrong RHS numeral 42")
      if (verifyDagCertEndpointsWf (Mor.numeral 41).wf (Mor.numeral 41).wf cert).isSome then
        throw (IO.userError s!"{label}: accepted wrong LHS numeral 41")
  match readbackNatAuto pt 1 20 with
  | .error e => throw (IO.userError s!"{label}: readbackNatAuto failed: {repr e}")
  | .ok rA => if rA.val != 41 then throw (IO.userError s!"{label}: auto wrong numeral {rA.val}")

end ImageDescentBetaRegression

def tinyImpureProof :
    Valid (Mor.im (Protop.AC.secProj (Mor.id (X := Ob.top ×ₜ Ob.nat)))) :=
  let idTN := Mor.id (X := Ob.top ×ₜ Ob.nat)
  let hSurj : Valid (Mor.im idTN) :=
    Proof.sym (Proof.rightId (Mor.im idTN)) ⟫ Proof.imIntro idTN
  Protop.AC.Proof.acNat idTN hSurj

def tinyImpureNat : Ob.top ⟶ Ob.nat :=
  let f := Mor.im (Protop.AC.secProj (Mor.id (X := Ob.top ×ₜ Ob.nat)))
  let lift : Ob.top ⟶ Ob.fib f Mor.true :=
    Mor.fib f Mor.true Mor.id (Mor.bang Ob.top) (Proof.rightId f ⟫ tinyImpureProof)
  Mor.zero ∘ Mor.pi1 f Mor.true ∘ lift

namespace NestedLoopReadbackProbes

private def fail (msg : String) : IO Unit :=
  throw (IO.userError s!"Track B2 test failure: {msg}")

private def checkPtZeroVm (label : String) (pt : Ob.top ⟶ Ob.nat) (expected : Nat) : IO Unit := do
  if !pt.isPure || isCoreReadbackMor pt.raw then
    fail s!"{label}: intended pure noncore input was not such"
  match Protop.VM.evalNat 1000000 pt with
  | .error e => fail s!"{label}: main VM rejected input: {repr e}"
  | .ok n => if n != expected then fail s!"{label}: VM numeral {n}"
  match readbackNat pt defaultReadbackFuel 0 with
  | .error e => fail s!"{label}: zero-VM readback failed: {repr e}"
  | .ok r =>
    if r.val != expected then fail s!"{label}: wrong numeral {r.val}"
    match rawProofToDag r.rawProof with
    | none => fail s!"{label}: certificate serialization failed"
    | some cert =>
      if (verifyDagCertEndpointsWf pt.wf (Mor.numeral expected).wf cert).isNone then
        fail s!"{label}: exact endpoints/purity rejected"
      if (certifyDagCert pt (Mor.numeral expected) cert).isNone then
        fail s!"{label}: typed certificate rejected"
      if (verifyDagCertEndpointsWf pt.wf (Mor.numeral (expected + 1)).wf cert).isSome then
        fail s!"{label}: wrong numeral accepted"
      if (verifyDagCertEndpointsWf (Mor.numeral expected).wf (Mor.numeral expected).wf cert).isSome then
        fail s!"{label}: wrong raw input accepted"

private def checkNested : IO Unit := do
  let nestedEnv : Ob := Ob.top ×ₜ Ob.nat
  let nestedBody : (nestedEnv ×ₜ Ob.nat) ⟶ Ob.omega := Mor.true ∘ Mor.bang (nestedEnv ×ₜ Ob.nat)
  let nestedBodyAlt : (nestedEnv ×ₜ Ob.nat) ⟶ Ob.omega := Mor.true ∘ (Mor.id ∘ Mor.bang (nestedEnv ×ₜ Ob.nat))
  let nestedBodiesEq : nestedBodyAlt ≅ nestedBody :=
    Proof.compCongR Mor.true (Proof.leftId (Mor.bang (nestedEnv ×ₜ Ob.nat)))
  let nestedInnerClosuresEq : Mor.curry nestedBodyAlt ≅ Mor.curry nestedBody :=
    Proof.curryUnique nestedBody (Mor.curry nestedBodyAlt) (p := Proof.curryEval nestedBodyAlt ⟫ nestedBodiesEq)
  let nestedClosuresEq : Mor.curry (Mor.curry nestedBodyAlt) ≅ Mor.curry (Mor.curry nestedBody) :=
    Proof.curryUnique (Mor.curry nestedBody) (Mor.curry (Mor.curry nestedBodyAlt))
      (p := Proof.curryEval (Mor.curry nestedBodyAlt) ⟫ nestedInnerClosuresEq)
  let nestedFirstApp (f : (nestedEnv ×ₜ Ob.nat) ⟶ Ob.omega) : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) :=
    Mor.eval ∘ Mor.pair (Mor.curry (Mor.curry f) ∘ Mor.id) Mor.zero
  let nestedApp (f : (nestedEnv ×ₜ Ob.nat) ⟶ Ob.omega) : Ob.top ⟶ Ob.omega :=
    Mor.eval ∘ Mor.pair (nestedFirstApp f) (Mor.numeral 1)
  let nestedAppTrue (f : (nestedEnv ×ₜ Ob.nat) ⟶ Ob.omega) (pf : f ≅ nestedBody) :
      nestedApp f ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.compCongR Mor.eval
      (Proof.pairCong (Proof.betaExp (Mor.curry f) Mor.id Mor.zero) (Proof.refl (Mor.numeral 1))) ⟫
    Proof.betaExp f (Mor.pair Mor.id Mor.zero) (Mor.numeral 1) ⟫
    Proof.compCongL pf (Mor.pair (Mor.pair Mor.id Mor.zero) (Mor.numeral 1)) ⟫
    Proof.ass Mor.true (Mor.bang (nestedEnv ×ₜ Ob.nat)) (Mor.pair (Mor.pair Mor.id Mor.zero) (Mor.numeral 1)) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let nestedAppsEq : nestedApp nestedBody ≅ nestedApp nestedBodyAlt :=
    Proof.compCongR Mor.eval
      (Proof.pairCong
        (Proof.compCongR Mor.eval
          (Proof.pairCong
            (Proof.compCongL (Proof.sym nestedClosuresEq) (Mor.id (X := Ob.top)))
            (Proof.refl Mor.zero)))
        (Proof.refl (Mor.numeral 1)))
  let nestedTruthLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (nestedAppTrue nestedBody (Proof.refl nestedBody)) ⟫
    nestedAppsEq ⟫
    nestedAppTrue nestedBodyAlt nestedBodiesEq
  if !(eqMor? (Mor.curry (Mor.curry nestedBody)).raw (Mor.curry (Mor.curry nestedBodyAlt)).raw).isNone then
    fail "nested closures unexpectedly syntactically identical"
  for reverseLoop in [false, true] do
    let label := if reverseLoop then "nested loop reversed" else "nested loop forward"
    let pt := Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42)
      (Protop.Examples.posProof 41 ⟫
        (if reverseLoop then Proof.sym nestedTruthLoop else nestedTruthLoop))
    checkPtZeroVm label pt 41

private def checkOmegaFactor : IO Unit := do
  let trueMono : Mor.pi1 Mor.true Mor.true ≅ Mor.pi2 Mor.true Mor.true := Proof.term _ _
  let trueComm : (Mor.chi trueMono ∘ (Mor.true ∘ Mor.id)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (Proof.ass (Mor.chi trueMono) Mor.true (Mor.id (X := Ob.top))) ⟫
    Proof.compCongL (Proof.chiComm trueMono) (Mor.id (X := Ob.top)) ⟫
    Proof.ass Mor.true (Mor.bang Ob.top) (Mor.id (X := Ob.top)) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let vFibTrue : Ob.top ⟶ Ob.fib (Mor.chi trueMono) Mor.true :=
    Mor.fib (Mor.chi trueMono) Mor.true (Mor.true ∘ Mor.id) (Mor.bang Ob.top) trueComm
  let trueBangEq : ((Mor.true ∘ Mor.omega trueMono) ∘ vFibTrue) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.ass Mor.true (Mor.omega trueMono) vFibTrue ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let trueFib1Eq : (Mor.pi1 (Mor.chi trueMono) Mor.true ∘ vFibTrue) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.fib1 (Mor.chi trueMono) Mor.true (Mor.true ∘ Mor.id) (Mor.bang Ob.top) trueComm ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let omegaFactorNonIdLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym trueBangEq ⟫ Proof.compCongL (Proof.omegaFactor trueMono) vFibTrue ⟫ trueFib1Eq
  for reverseLoop in [false, true] do
    let label := if reverseLoop then "omegaFactor non-id reversed" else "omegaFactor non-id forward"
    let pt := Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42)
      (Protop.Examples.posProof 41 ⟫
        (if reverseLoop then Proof.sym omegaFactorNonIdLoop else omegaFactorNonIdLoop))
    checkPtZeroVm label pt 41
  let idOmegaMono : Mor.pi1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega)) ≅
      Mor.pi2 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega)) :=
    Proof.sym (Proof.leftId _) ⟫ Proof.pi1Pi2 _ _ ⟫ Proof.leftId _
  let idOmegaComm : (Mor.chi idOmegaMono ∘ (Mor.id ∘ Mor.true)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (Proof.ass (Mor.chi idOmegaMono) (Mor.id (X := Ob.omega)) Mor.true) ⟫
    Proof.compCongL (Proof.chiComm idOmegaMono) Mor.true ⟫
    Proof.ass Mor.true (Mor.bang Ob.omega) Mor.true ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let vFibIdOmega : Ob.top ⟶ Ob.fib (Mor.chi idOmegaMono) Mor.true :=
    Mor.fib (Mor.chi idOmegaMono) Mor.true (Mor.id ∘ Mor.true) (Mor.bang Ob.top) idOmegaComm
  let pi1IdToTrue : (Mor.pi1 (Mor.chi idOmegaMono) Mor.true ∘ vFibIdOmega) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.fib1 (Mor.chi idOmegaMono) Mor.true (Mor.id ∘ Mor.true) (Mor.bang Ob.top) idOmegaComm ⟫
    Proof.leftId Mor.true ⟫
    Proof.sym (Proof.rightId Mor.true) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let omegaFactorIdLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym pi1IdToTrue ⟫
    Proof.sym (Proof.compCongL (Proof.omegaFactor idOmegaMono) vFibIdOmega) ⟫
    Proof.compCongL (Proof.omegaFactor idOmegaMono) vFibIdOmega ⟫
    pi1IdToTrue
  let ptOmegaFactorId := Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42)
    (Protop.Examples.posProof 41 ⟫ omegaFactorIdLoop)
  checkPtZeroVm "omegaFactor id loop" ptOmegaFactorId 41

private def checkNonIdOmegaChiUnique : IO Unit := do
  let diag : Ob.omega ⟶ (Ob.omega ×ₜ Ob.omega) :=
    Mor.pair (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega))
  let diagMono : Mor.pi1 diag diag ≅ Mor.pi2 diag diag :=
    Proof.sym (Proof.leftId (Mor.pi1 diag diag)) ⟫
    Proof.cong (Proof.sym (Proof.pair1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega)))) (Proof.refl (Mor.pi1 diag diag)) ⟫
    Proof.ass Mor.fst diag (Mor.pi1 diag diag) ⟫
    Proof.compCongR Mor.fst (Proof.pi1Pi2 diag diag) ⟫
    Proof.sym (Proof.ass Mor.fst diag (Mor.pi2 diag diag)) ⟫
    Proof.cong (Proof.pair1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega))) (Proof.refl (Mor.pi2 diag diag)) ⟫
    Proof.leftId (Mor.pi2 diag diag)
  let diagTrue : Ob.top ⟶ (Ob.omega ×ₜ Ob.omega) := diag ∘ Mor.true
  let diagComm : (Mor.chi diagMono ∘ diagTrue) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (Proof.ass (Mor.chi diagMono) diag Mor.true) ⟫
    Proof.compCongL (Proof.chiComm diagMono) Mor.true ⟫
    Proof.ass Mor.true (Mor.bang Ob.omega) Mor.true ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let vFib : Ob.top ⟶ Ob.fib (Mor.chi diagMono) Mor.true :=
    Mor.fib (Mor.chi diagMono) Mor.true diagTrue (Mor.bang Ob.top) diagComm
  let cand : Ob.top ⟶ Ob.omega := Mor.omega diagMono ∘ vFib
  let diagCandEq : (diag ∘ cand) ≅ (diag ∘ Mor.true) :=
    Proof.sym (Proof.ass diag (Mor.omega diagMono) vFib) ⟫
    Proof.compCongL (Proof.omegaFactor diagMono) vFib ⟫
    Proof.fib1 (Mor.chi diagMono) Mor.true diagTrue (Mor.bang Ob.top) diagComm
  let candEqTrue : cand ≅ Mor.true :=
    Proof.sym (Proof.leftId cand) ⟫
    Proof.cong (Proof.sym (Proof.pair1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega)))) (Proof.refl cand) ⟫
    Proof.ass Mor.fst diag cand ⟫
    Proof.compCongR Mor.fst diagCandEq ⟫
    Proof.sym (Proof.ass Mor.fst diag Mor.true) ⟫
    Proof.compCongL (Proof.pair1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega))) Mor.true ⟫
    Proof.leftId Mor.true
  let trueEqIdTrue : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.id ∘ Mor.true) :=
    Proof.compCongR Mor.true (Proof.term _ _) ⟫ Proof.rightId Mor.true ⟫ Proof.sym (Proof.leftId Mor.true)
  let idCandToTrue : (Mor.id ∘ cand) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.cong (Proof.refl (Mor.id (X := Ob.omega))) candEqTrue ⟫ Proof.sym trueEqIdTrue
  let nonIdMonicLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym idCandToTrue ⟫ idCandToTrue
  let ptNonId := Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42)
    (Protop.Examples.posProof 41 ⟫ nonIdMonicLoop)
  checkPtZeroVm "nonIdOmega cong(id, candEqTrue)" ptNonId 41
  let chiSrc := Mor.pi1 (Mor.chi diagMono) Mor.true
  let f' : Ob.fib (Mor.chi diagMono) Mor.true ⟶ Ob.omega := Mor.omega diagMono
  let g' : Ob.fib (Mor.chi diagMono) Mor.true ⟶ Ob.omega := Mor.fst ∘ chiSrc
  let fEqG_direct : f' ≅ g' :=
    Proof.sym (Proof.leftId f') ⟫
    Proof.cong (Proof.sym (Proof.pair1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega)))) (Proof.refl f') ⟫
    Proof.ass Mor.fst diag f' ⟫
    Proof.compCongR Mor.fst (Proof.omegaFactor diagMono)
  let u' : Ob.fib f' Mor.true ⟶ Ob.fib g' Mor.true :=
    Mor.fib g' Mor.true (Mor.pi1 f' Mor.true) (Mor.pi2 f' Mor.true)
      (Proof.compCongL (Proof.sym fEqG_direct) (Mor.pi1 f' Mor.true) ⟫ Proof.pi1Pi2 f' Mor.true)
  let vMor' : Ob.fib g' Mor.true ⟶ Ob.fib f' Mor.true :=
    Mor.fib f' Mor.true (Mor.pi1 g' Mor.true) (Mor.pi2 g' Mor.true)
      (Proof.compCongL fEqG_direct (Mor.pi1 g' Mor.true) ⟫ Proof.pi1Pi2 g' Mor.true)
  let p₁' : (Mor.pi1 g' Mor.true ∘ u') ≅ Mor.pi1 f' Mor.true := Proof.fib1 g' Mor.true _ _ _
  let p₂' : (Mor.pi1 f' Mor.true ∘ vMor') ≅ Mor.pi1 g' Mor.true := Proof.fib1 f' Mor.true _ _ _
  let pChiU : f' ≅ g' := Proof.chiUnique u' vMor' p₁' p₂'
  let gVfibEqTrue : (g' ∘ vFib) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.ass Mor.fst chiSrc vFib ⟫
    Proof.compCongR Mor.fst (Proof.fib1 (Mor.chi diagMono) Mor.true diagTrue (Mor.bang Ob.top) diagComm) ⟫
    Proof.sym (Proof.ass Mor.fst diag Mor.true) ⟫
    Proof.compCongL (Proof.pair1 (Mor.id (X := Ob.omega)) (Mor.id (X := Ob.omega))) Mor.true ⟫
    Proof.leftId Mor.true ⟫
    Proof.sym (Proof.rightId Mor.true) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let candViaChiUniqueEq : cand ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.compCongL pChiU vFib ⟫ gVfibEqTrue
  let chiUniqueLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym candViaChiUniqueEq ⟫ candViaChiUniqueEq
  let ptChiU := Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42)
    (Protop.Examples.posProof 41 ⟫ chiUniqueLoop)
  checkPtZeroVm "nonIdOmega chiUnique loop" ptChiU 41

def runChecks : IO Unit := do
  checkNested
  checkOmegaFactor
  checkNonIdOmegaChiUnique

end NestedLoopReadbackProbes

-- ============================================================
-- 7. Track B2 Executable Readback & Proof-Checker Runtime Suite
-- ============================================================

#eval (do
  let fail (msg : String) : IO Unit := throw (IO.userError s!"Track B2 test failure: {msg}")

  -- A. Independent structural proof checker (positive & negative cases)
  let pos41 := Protop.Examples.posProof 41
  let isPos41 := Protop.Examples.isPos ∘ Mor.numeral 42
  let trueTop := Mor.true ∘ Mor.bang Ob.top
  if (verifyPureProof Ob.top.raw Ob.omega.raw isPos41.raw trueTop.raw pos41.raw).isNone then
    fail "verifyPureProof rejected posProof 41"
  if (certifyPureProof isPos41 trueTop pos41.raw).isNone then
    fail "certifyPureProof rejected posProof 41"
  let sm := Protop.Examples.sucMono
  if (verifyPureProof
      (Ob.fib Mor.suc Mor.suc).raw Ob.nat.raw
      (Mor.pi1 Mor.suc Mor.suc).raw (Mor.pi2 Mor.suc Mor.suc).raw sm.raw).isNone then
    fail "verifyPureProof rejected sucMono"
  let refl7 := Proof.refl (Mor.numeral 7)
  if (verifyPureProof Ob.top.raw Ob.nat.raw (Mor.numeral 7).raw (Mor.numeral 7).raw refl7.raw).isNone then
    fail "verifyPureProof rejected refl 7"

  -- Negative checks: wrong endpoint, impure acNat proof, ill-typed transitivity
  let refl0 := Proof.refl (Mor.numeral 0)
  if (verifyPureProof Ob.top.raw Ob.nat.raw (Mor.numeral 0).raw (Mor.numeral 1).raw refl0.raw).isSome then
    fail "verifyPureProof accepted wrong endpoint"
  if (verifyPureProof Ob.top.raw Ob.omega.raw
      (Mor.im (Protop.AC.secProj (Mor.id (X := Ob.top ×ₜ Ob.nat)))).raw
      trueTop.raw tinyImpureProof.raw).isSome then
    fail "verifyPureProof accepted impure acNat proof"
  let illTypedTrans : RawProof :=
    .trans Ob.top.raw Ob.nat.raw (Mor.numeral 0).raw (Mor.numeral 1).raw (Mor.numeral 2).raw
      refl0.raw (Proof.refl (Mor.numeral 2)).raw
  if (verifyPureProof Ob.top.raw Ob.nat.raw (Mor.numeral 0).raw (Mor.numeral 2).raw illTypedTrans).isSome then
    fail "verifyPureProof accepted ill-typed trans"
  -- Negative DAG certificate checks (all 6 malformed/tampered cases)
  let badRootCert : DagCert := { entries := #[], root := 0 }
  if (verifyDagCert badRootCert).isSome then
    fail "verifyDagCert accepted out-of-range root"
  let forwardRefCert : DagCert :=
    { entries := #[.ob .top, .mor ⟨0, 0, .id 0⟩, .proof ⟨0, 0, 1, 1, .sym 3⟩, .proof ⟨0, 0, 1, 1, .refl 1⟩]
      root := 2 }
  if (verifyDagCert forwardRefCert).isSome then
    fail "verifyDagCert accepted forward reference entry"
  let validZeroCert : DagCert :=
    { entries := #[.ob .top, .ob .nat, .mor ⟨0, 1, .zero⟩, .proof ⟨0, 1, 2, 2, .refl 2⟩]
      root := 3 }
  if (verifyDagCert validZeroCert).isNone then
    fail "verifyDagCert rejected validZeroCert"
  if (verifyDagCertEndpoints Ob.top.raw Ob.nat.raw (Mor.numeral 0).raw (Mor.numeral 0).raw validZeroCert).isNone then
    fail "verifyDagCertEndpoints rejected validZeroCert"
  if (verifyDagCertEndpoints Ob.top.raw Ob.nat.raw (Mor.numeral 0).raw (Mor.numeral 1).raw validZeroCert).isSome then
    fail "verifyDagCertEndpoints accepted wrong endpoints"
  if (verifyDagCertEndpointsWf (Mor.numeral 0).wf (Mor.numeral 1).wf validZeroCert).isSome then
    fail "verifyDagCertEndpointsWf accepted wrong endpoints"
  let badTransCert : DagCert :=
    { entries :=
        #[ .ob .top
         , .ob .nat
         , .mor ⟨0, 1, .zero⟩
         , .mor ⟨1, 1, .suc⟩
         , .mor ⟨0, 1, .comp 0 1 1 3 2⟩
         , .proof ⟨0, 1, 2, 2, .refl 2⟩
         , .proof ⟨0, 1, 4, 4, .refl 4⟩
         , .proof ⟨0, 1, 2, 4, .trans 5 6⟩ ]
      root := 7 }
  if (verifyDagCert badTransCert).isSome then
    fail "verifyDagCert accepted mismatched trans midpoint"
  if (rawProofToDag tinyImpureProof.raw).isSome then
    fail "rawProofToDag accepted impure acNat proof"
  let tamperedReflCert : DagCert :=
    { entries :=
        #[ .ob .top
         , .ob .nat
         , .mor ⟨0, 1, .zero⟩
         , .mor ⟨1, 1, .suc⟩
         , .mor ⟨0, 1, .comp 0 1 1 3 2⟩
         , .proof ⟨0, 1, 2, 4, .refl 2⟩ ]
      root := 5 }
  if (verifyDagCert tamperedReflCert).isSome then
    fail "verifyDagCert accepted tampered refl entry (lhs != rhs)"

  -- B. Executable proof-producing `readbackNat` + runtime `verifyPureProof` on compact proofs
  let checkNatVerified (label : String) (pt : Ob.top ⟶ Ob.nat) (expected : Nat) : IO Unit := do
    match readbackNat pt with
    | .ok res =>
      if res.val != expected then
        fail s!"{label}: got {res.val}, expected {expected}"
      if rawProofNodeCount res.rawProof == 0 then
        fail s!"{label}: zero rawProofNodeCount"
      if (verifyPureProof Ob.top.raw Ob.nat.raw pt.raw (Mor.numeral expected).raw res.rawProof).isNone then
        fail s!"{label}: runtime verifyPureProof rejected emitted proof"
    | .error e =>
      fail s!"{label}: readback failed with {repr e}"

  checkNatVerified "numeral 42" (Mor.numeral 42) 42
  checkNatVerified "addPt 17 25" (Protop.Examples.addPt 17 25) 42

  -- C. Kernel-certified `readbackNat` & DAG certificate check on larger `ω` & `Analysis` DAGs
  let checkProofDagCertified {X Y : Ob} (label : String) (f g : X ⟶ Y) (p : RawProof) : IO Unit := do
    match rawProofToDag p with
    | none => fail s!"{label}: rawProofToDag returned none"
    | some cert =>
      let st := dagCertStats cert
      if !(st.obEntries > 0 && st.morEntries > 0 && st.proofEntries > 0) then
        fail s!"{label}: unexpected empty DAG stats"
      if (verifyDagCertEndpointsWf f.wf g.wf cert).isNone then
        fail s!"{label}: verifyDagCertEndpointsWf failed"
      if (certifyDagCert f g cert).isNone then
        fail s!"{label}: certifyDagCert failed"

  let checkNatCertified (label : String) (pt : Ob.top ⟶ Ob.nat) (expected : Nat) : IO Unit := do
    match readbackNat pt with
    | .ok res =>
      if res.val != expected then
        fail s!"{label}: got {res.val}, expected {expected}"
      if rawProofNodeCount res.rawProof == 0 then
        fail s!"{label}: zero rawProofNodeCount"
      checkProofDagCertified label pt (Mor.numeral expected) res.rawProof
    | .error e =>
      fail s!"{label}: readback failed with {repr e}"

  let checkNatZeroVmCertified (label : String) (pt : Ob.top ⟶ Ob.nat)
      (expected : Nat) (verifyPure : Bool := false) : IO Unit := do
    match readbackNat pt defaultReadbackFuel 0 with
    | .ok res =>
      if res.val != expected then
        fail s!"{label} (vmFuel=0): got {res.val}, expected {expected}"
      if rawProofNodeCount res.rawProof == 0 then
        fail s!"{label} (vmFuel=0): zero rawProofNodeCount"
      if verifyPure &&
          (verifyPureProof Ob.top.raw Ob.nat.raw pt.raw (Mor.numeral expected).raw res.rawProof).isNone then
        fail s!"{label} (vmFuel=0): runtime verifyPureProof rejected emitted proof"
      checkProofDagCertified s!"{label} (vmFuel=0)" pt (Mor.numeral expected) res.rawProof
    | .error e =>
      fail s!"{label} (vmFuel=0): readback failed with {repr e}"

  checkNatCertified "predViaOmega 41" (Protop.Examples.predViaOmega 41) 41
  checkNatCertified "exDiv42By5" Protop.Analysis.Examples.exDiv42By5 8
  checkNatCertified "exMod42By5" Protop.Analysis.Examples.exMod42By5 2
  checkNatCertified "natSqrtT 9" (Protop.Analysis.natSqrtT (Protop.Analysis.natNumT 9)) 3
  -- Exact public expansion of `sqrt2Num 1` in `Protop.Analysis.CauchyReal`
  let sqrt2Num1 :=
    Protop.Analysis.natMulT (Protop.Analysis.natNumT 2)
      (Protop.Analysis.natPow2T
        (Protop.Analysis.natAddT (Protop.Analysis.natNumT 1) (Protop.Analysis.natNumT 1)))
  checkNatCertified "natSqrtT (sqrt2Num 1)" (Protop.Analysis.natSqrtT sqrt2Num1) 2

  -- Readback reproducers: `imDescParam` (Tier 1 & Tier 2 VM witness) and exponential `ω`
  let pZero : Ob.top ⟶ Ob.top := Mor.id (X := Ob.top)
  let fZero : (Ob.top ×ₜ Ob.top) ⟶ Ob.nat := Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.top)
  let hRespZero :
      (fZero ∘ Mor.fib (Mor.bang Ob.top) (Mor.bang Ob.top)
        (Mor.id ∘ Mor.pi1 (Mor.bang Ob.top) (Mor.bang (Ob.fib pZero pZero)))
        (Mor.pi1 pZero pZero ∘ Mor.pi2 (Mor.bang Ob.top) (Mor.bang (Ob.fib pZero pZero)))
        (Proof.term _ _)) ≅
      (fZero ∘ Mor.fib (Mor.bang Ob.top) (Mor.bang Ob.top)
        (Mor.id ∘ Mor.pi1 (Mor.bang Ob.top) (Mor.bang (Ob.fib pZero pZero)))
        (Mor.pi2 pZero pZero ∘ Mor.pi2 (Mor.bang Ob.top) (Mor.bang (Ob.fib pZero pZero)))
        (Proof.term _ _)) :=
    Proof.ass Mor.zero (Mor.bang _) _ ⟫
    Proof.compCongR Mor.zero (Proof.term _ _) ⟫
    Proof.sym (Proof.ass Mor.zero (Mor.bang _) _)
  let descendedZero : Ob.top ⟶ Ob.nat :=
    Mor.imDescParam pZero fZero hRespZero ∘
      Mor.pair Mor.id (Mor.fib (Mor.im pZero) Mor.true Mor.id (Mor.bang Ob.top) (Proof.imIntro pZero))
  checkNatCertified "descendedZero" descendedZero 0

  let Ksuc := Ob.fib Mor.suc Mor.suc
  let hRespSuc :
      (Mor.snd (X := Ob.top) (Y := Ob.nat) ∘ Mor.fib (Mor.bang Ob.top) (Mor.bang Ob.nat)
        (Mor.id ∘ Mor.pi1 (Mor.bang Ob.top) (Mor.bang Ksuc))
        (Mor.pi1 Mor.suc Mor.suc ∘ Mor.pi2 (Mor.bang Ob.top) (Mor.bang Ksuc))
        (Proof.term _ _)) ≅
      (Mor.snd (X := Ob.top) (Y := Ob.nat) ∘ Mor.fib (Mor.bang Ob.top) (Mor.bang Ob.nat)
        (Mor.id ∘ Mor.pi1 (Mor.bang Ob.top) (Mor.bang Ksuc))
        (Mor.pi2 Mor.suc Mor.suc ∘ Mor.pi2 (Mor.bang Ob.top) (Mor.bang Ksuc))
        (Proof.term _ _)) :=
    Proof.fib2 (Mor.bang Ob.top) (Mor.bang Ob.nat) _ _ (Proof.term _ _) ⟫
    Proof.compCongL Protop.Examples.sucMono (Mor.pi2 (Mor.bang Ob.top) (Mor.bang Ksuc)) ⟫
    Proof.sym (Proof.fib2 (Mor.bang Ob.top) (Mor.bang Ob.nat) _ _ (Proof.term _ _))
  let hValid6 : Valid (Mor.im Mor.suc ∘ Mor.numeral 6) :=
    Proof.sym (Proof.ass (Mor.im Mor.suc) Mor.suc (Mor.numeral 5)) ⟫
    Proof.compCongL (Proof.imIntro Mor.suc) (Mor.numeral 5) ⟫
    Proof.ass Mor.true (Mor.bang Ob.nat) (Mor.numeral 5) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let ptImSuc : Ob.top ⟶ Comp (Mor.im Mor.suc) :=
    compLift (Mor.im Mor.suc) (Mor.numeral 6) hValid6
  let descendedSucViaVM : Ob.top ⟶ Ob.nat :=
    Mor.imDescParam Mor.suc (Mor.snd (X := Ob.top) (Y := Ob.nat)) hRespSuc ∘
      Mor.pair Mor.id ptImSuc
  checkNatCertified "descendedSucViaVM" descendedSucViaVM 5

  checkNatCertified "exponentialOmega" exponentialOmega 3

  -- Zero-VM certified transport checks on existing ω / imDescParam points
  checkNatZeroVmCertified "predViaOmega 41" (Protop.Examples.predViaOmega 41) 41
  checkNatZeroVmCertified "predViaChiAndOmega 41" (Protop.Examples.predViaChiAndOmega 41) 41
  checkNatZeroVmCertified "predViaChiRev 41" (Protop.Examples.predViaChiRev 41) 41
  checkNatZeroVmCertified "descendedZero" descendedZero 0
  checkNatZeroVmCertified "descendedSucViaVM" descendedSucViaVM 5

  -- Higher-order zero-VM witness readback regressions over E = ℕ^ℕ
  let E : Ob := Ob.nat ^ₜ Ob.nat
  let uSuc : Ob.top ⟶ E := Mor.curry (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))

  -- Wrapper mono gWrap = id ∘ id : E ⟶ E
  let gWrap : E ⟶ E := Mor.id ∘ Mor.id
  let gWrapMono : Mor.pi1 gWrap gWrap ≅ Mor.pi2 gWrap gWrap :=
    Proof.sym (Proof.leftId (Mor.pi1 gWrap gWrap)) ⟫
    Proof.cong (Proof.sym (Proof.leftId (Mor.id (X := E)))) (Proof.refl (Mor.pi1 gWrap gWrap)) ⟫
    Proof.pi1Pi2 gWrap gWrap ⟫
    Proof.cong (Proof.leftId (Mor.id (X := E))) (Proof.refl (Mor.pi2 gWrap gWrap)) ⟫
    Proof.leftId (Mor.pi2 gWrap gWrap)
  let pWrap : (Mor.chi gWrapMono ∘ (gWrap ∘ uSuc)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (Proof.ass (Mor.chi gWrapMono) gWrap uSuc) ⟫
    Proof.compCongL (Proof.chiComm gWrapMono) uSuc ⟫
    Proof.ass Mor.true (Mor.bang E) uSuc ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let hoWrapPt : Ob.top ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair (Mor.omegaOf gWrapMono (gWrap ∘ uSuc) pWrap) (Mor.numeral 41)
  if isCoreReadbackMor hoWrapPt.raw then
    fail "hoWrapPt unexpectedly classified as isCoreReadbackMor"
  checkNatZeroVmCertified "hoWrapMono (id ∘ id)" hoWrapPt 42

  -- Diagonal mono δ = pair id id : E ⟶ E ×ₜ E
  let δ : E ⟶ (E ×ₜ E) := Mor.pair Mor.id Mor.id
  let δMono : Mor.pi1 δ δ ≅ Mor.pi2 δ δ :=
    Proof.sym (Proof.leftId (Mor.pi1 δ δ)) ⟫
    Proof.cong (Proof.sym (Proof.pair1 (Mor.id (X := E)) (Mor.id (X := E)))) (Proof.refl (Mor.pi1 δ δ)) ⟫
    Proof.ass Mor.fst δ (Mor.pi1 δ δ) ⟫
    Proof.compCongR Mor.fst (Proof.pi1Pi2 δ δ) ⟫
    Proof.sym (Proof.ass Mor.fst δ (Mor.pi2 δ δ)) ⟫
    Proof.cong (Proof.pair1 (Mor.id (X := E)) (Mor.id (X := E))) (Proof.refl (Mor.pi2 δ δ)) ⟫
    Proof.leftId (Mor.pi2 δ δ)
  let pDiag : (Mor.chi δMono ∘ (δ ∘ uSuc)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (Proof.ass (Mor.chi δMono) δ uSuc) ⟫
    Proof.compCongL (Proof.chiComm δMono) uSuc ⟫
    Proof.ass Mor.true (Mor.bang E) uSuc ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let hoDiagPt : Ob.top ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair (Mor.omegaOf δMono (δ ∘ uSuc) pDiag) (Mor.numeral 41)
  if isCoreReadbackMor hoDiagPt.raw then
    fail "hoDiagPt unexpectedly classified as isCoreReadbackMor"
  checkNatZeroVmCertified "hoDiagMono (pair id id)" hoDiagPt 42

  -- `cong` across distinct provably-equal closures uSucAlt vs uSuc
  let uSucAlt : Ob.top ⟶ E :=
    Mor.curry (Mor.suc ∘ (Mor.id ∘ Mor.snd (X := Ob.top) (Y := Ob.nat)))
  let uSucAltEq : uSucAlt ≅ uSuc :=
    Proof.curryUnique (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat)) uSucAlt
      (p := Proof.curryEval (Mor.suc ∘ (Mor.id ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))) ⟫
        Proof.compCongR Mor.suc (Proof.leftId (Mor.snd (X := Ob.top) (Y := Ob.nat))))
  let pPair : Mor.pair uSucAlt uSuc ≅ (δ ∘ uSuc) :=
    Proof.pairCong uSucAltEq (Proof.refl uSuc) ⟫
    Proof.pairCong (Proof.sym (Proof.leftId uSuc)) (Proof.sym (Proof.leftId uSuc)) ⟫
    Proof.sym (Proof.pairComp (Mor.id (X := E)) (Mor.id (X := E)) uSuc)
  let pCongDiag : (Mor.chi δMono ∘ Mor.pair uSucAlt uSuc) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.compCongR (Mor.chi δMono) pPair ⟫ pDiag
  let hoCongPt : Ob.top ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair (Mor.omegaOf δMono (Mor.pair uSucAlt uSuc) pCongDiag) (Mor.numeral 41)
  if isCoreReadbackMor hoCongPt.raw then
    fail "hoCongPt unexpectedly classified as isCoreReadbackMor"
  checkNatZeroVmCertified "hoCongClosure (pair uSucAlt uSuc)" hoCongPt 42

  -- Distinct provably-equal closures in a truth loop (first-order & higher-order)
  let trueBody : (Ob.top ×ₜ Ob.nat) ⟶ Ob.omega := Mor.true ∘ Mor.bang (Ob.top ×ₜ Ob.nat)
  let trueBodyAlt : (Ob.top ×ₜ Ob.nat) ⟶ Ob.omega := Mor.true ∘ (Mor.id ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  let trueBodiesEq : trueBodyAlt ≅ trueBody :=
    Proof.compCongR Mor.true (Proof.leftId (Mor.bang (Ob.top ×ₜ Ob.nat)))
  let trueClosuresEq : Mor.curry trueBodyAlt ≅ Mor.curry trueBody :=
    Proof.curryUnique trueBody (Mor.curry trueBodyAlt) (p := Proof.curryEval trueBodyAlt ⟫ trueBodiesEq)
  let evalBody (f : (Ob.top ×ₜ Ob.nat) ⟶ Ob.omega) : Ob.top ⟶ Ob.omega :=
    Mor.eval ∘ Mor.pair (Mor.curry f ∘ Mor.id) Mor.zero
  let evalBodyTrue (f : (Ob.top ×ₜ Ob.nat) ⟶ Ob.omega) (pf : f ≅ trueBody) :
      evalBody f ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.betaExp f Mor.id Mor.zero ⟫
    Proof.compCongL pf (Mor.pair Mor.id Mor.zero) ⟫
    Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.pair Mor.id Mor.zero) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let evalClosuresEq : evalBody trueBody ≅ evalBody trueBodyAlt :=
    Proof.compCongR Mor.eval
      (Proof.pairCong (Proof.compCongL (Proof.sym trueClosuresEq) (Mor.id (X := Ob.top))) (Proof.refl Mor.zero))
  let truthLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (evalBodyTrue trueBody (Proof.refl trueBody)) ⟫
    evalClosuresEq ⟫
    evalBodyTrue trueBodyAlt trueBodiesEq
  if !(eqMor? (Mor.curry trueBody).raw (Mor.curry trueBodyAlt).raw).isNone then
    fail "DistinctClosureTransportProbe: closures unexpectedly syntactic equal"
  let predecessorWithLoop : Ob.top ⟶ Ob.nat :=
    Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42) (Protop.Examples.posProof 41 ⟫ truthLoop)
  if !predecessorWithLoop.isPure then
    fail "predecessorWithLoop unexpectedly impure"
  if isCoreReadbackMor predecessorWithLoop.raw then
    fail "predecessorWithLoop unexpectedly classified as isCoreReadbackMor"
  checkNatCertified "predecessorWithLoop (default)" predecessorWithLoop 41
  checkNatZeroVmCertified "predecessorWithLoop (vmFuel=0)" predecessorWithLoop 41

  let hoWrapWithLoopPt : Ob.top ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair (Mor.omegaOf gWrapMono (gWrap ∘ uSuc) (pWrap ⟫ truthLoop)) (Mor.numeral 41)
  if isCoreReadbackMor hoWrapWithLoopPt.raw then
    fail "hoWrapWithLoopPt unexpectedly classified as isCoreReadbackMor"
  checkNatZeroVmCertified "hoWrapWithLoop (vmFuel=0)" hoWrapWithLoopPt 42
  NestedLoopReadbackProbes.runChecks

  -- Higher-order `chiUnique` / `chiInvariant` on E = ℕ^ℕ with non-identity monos on both sides
  let gWrap' : E ⟶ E := gWrap ∘ Mor.id
  let gWrap'Eq : gWrap' ≅ gWrap := Proof.rightId gWrap
  let gWrap'Mono : Mor.pi1 gWrap' gWrap' ≅ Mor.pi2 gWrap' gWrap' :=
    Proof.monoCong (Proof.sym gWrap'Eq) gWrapMono
  let chiNonIdEq : Mor.chi gWrapMono ≅ Mor.chi gWrap'Mono :=
    Proof.chiInvariant gWrapMono gWrap'Mono (Proof.sym gWrap'Eq)
  let pWrap' : (Mor.chi gWrap'Mono ∘ (gWrap' ∘ uSuc)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym (Proof.ass (Mor.chi gWrap'Mono) gWrap' uSuc) ⟫
    Proof.compCongL (Proof.chiComm gWrap'Mono) uSuc ⟫
    Proof.ass Mor.true (Mor.bang E) uSuc ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let hoChiNonIdFwd : Ob.top ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair
      (Mor.omegaOf gWrapMono (gWrap' ∘ uSuc) (Proof.compCongL chiNonIdEq (gWrap' ∘ uSuc) ⟫ pWrap'))
      (Mor.numeral 41)
  let hoChiNonIdBwd : Ob.top ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair
      (Mor.omegaOf gWrap'Mono (gWrap ∘ uSuc) (Proof.compCongL (Proof.sym chiNonIdEq) (gWrap ∘ uSuc) ⟫ pWrap))
      (Mor.numeral 41)
  for (label, pt) in [("hoChiNonIdFwd", hoChiNonIdFwd), ("hoChiNonIdBwd", hoChiNonIdBwd)] do
    if isCoreReadbackMor pt.raw then
      fail s!"{label} unexpectedly classified as isCoreReadbackMor"
    match readbackNat pt defaultReadbackFuel 0 with
    | .error e =>
      fail s!"{label} (vmFuel=0): readback failed with {repr e}"
    | .ok res =>
      if res.val != 42 then
        fail s!"{label} (vmFuel=0): got {res.val}, expected 42"
      if rawProofNodeCount res.rawProof == 0 then
        fail s!"{label} (vmFuel=0): zero rawProofNodeCount"
      match rawProofToDag res.rawProof with
      | none => fail s!"{label} (vmFuel=0): rawProofToDag returned none"
      | some cert =>
        if (verifyDagCertEndpointsWf pt.wf (Mor.numeral 42).wf cert).isNone then
          fail s!"{label} (vmFuel=0): verifyDagCertEndpointsWf failed"
        if (certifyDagCert pt (Mor.numeral 42) cert).isNone then
          fail s!"{label} (vmFuel=0): certifyDagCert failed"
        if (verifyDagCertEndpointsWf pt.wf (Mor.numeral 43).wf cert).isSome then
          fail s!"{label} (vmFuel=0): verifyDagCertEndpointsWf accepted wrong RHS numeral 43"
        if (verifyDagCertEndpointsWf (Mor.numeral 42).wf (Mor.numeral 42).wf cert).isSome then
          fail s!"{label} (vmFuel=0): verifyDagCertEndpointsWf accepted wrong LHS numeral 42"

  -- Higher-order `imDescParam` on E = ℕ^ℕ over non-structural fiber point
  let Kδ := Ob.fib δ δ
  let fHo : (Ob.top ×ₜ E) ⟶ Ob.nat :=
    Mor.eval ∘ Mor.pair (Mor.snd (X := Ob.top) (Y := E)) (Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E))
  let m₁ : (Ob.top ×ₜ Kδ) ⟶ (Ob.top ×ₜ E) :=
    Mor.fib (Mor.bang Ob.top) (Mor.bang E)
      (Mor.id ∘ Mor.pi1 (Mor.bang Ob.top) (Mor.bang Kδ))
      (Mor.pi1 δ δ ∘ Mor.pi2 (Mor.bang Ob.top) (Mor.bang Kδ))
      (Proof.term _ _)
  let m₂ : (Ob.top ×ₜ Kδ) ⟶ (Ob.top ×ₜ E) :=
    Mor.fib (Mor.bang Ob.top) (Mor.bang E)
      (Mor.id ∘ Mor.pi1 (Mor.bang Ob.top) (Mor.bang Kδ))
      (Mor.pi2 δ δ ∘ Mor.pi2 (Mor.bang Ob.top) (Mor.bang Kδ))
      (Proof.term _ _)
  let sndEq : (Mor.snd (X := Ob.top) (Y := E) ∘ m₁) ≅ (Mor.snd (X := Ob.top) (Y := E) ∘ m₂) :=
    Proof.fib2 (Mor.bang Ob.top) (Mor.bang E) _ _ (Proof.term _ _) ⟫
    Proof.compCongL δMono (Mor.pi2 (Mor.bang Ob.top) (Mor.bang Kδ)) ⟫
    Proof.sym (Proof.fib2 (Mor.bang Ob.top) (Mor.bang E) _ _ (Proof.term _ _))
  let bangEq : ((Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E)) ∘ m₁) ≅
      ((Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E)) ∘ m₂) :=
    Proof.ass (Mor.numeral 41) (Mor.bang (Ob.top ×ₜ E)) m₁ ⟫
    Proof.compCongR (Mor.numeral 41) (Proof.term _ _) ⟫
    Proof.sym (Proof.ass (Mor.numeral 41) (Mor.bang (Ob.top ×ₜ E)) m₂)
  let hRespHo : (fHo ∘ m₁) ≅ (fHo ∘ m₂) :=
    Proof.ass Mor.eval (Mor.pair (Mor.snd (X := Ob.top) (Y := E)) (Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E))) m₁ ⟫
    Proof.compCongR Mor.eval (Proof.pairComp (Mor.snd (X := Ob.top) (Y := E)) (Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E)) m₁) ⟫
    Proof.compCongR Mor.eval (Proof.pairCong sndEq bangEq) ⟫
    Proof.sym (Proof.compCongR Mor.eval (Proof.pairComp (Mor.snd (X := Ob.top) (Y := E)) (Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E)) m₂)) ⟫
    Proof.sym (Proof.ass Mor.eval (Mor.pair (Mor.snd (X := Ob.top) (Y := E)) (Mor.numeral 41 ∘ Mor.bang (Ob.top ×ₜ E))) m₂)
  let hValidHo : Valid (Mor.im δ ∘ Mor.pair uSucAlt uSuc) :=
    Proof.compCongR (Mor.im δ) pPair ⟫
    Proof.sym (Proof.ass (Mor.im δ) δ uSuc) ⟫
    Proof.compCongL (Proof.imIntro δ) uSuc ⟫
    Proof.ass Mor.true (Mor.bang E) uSuc ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let ptImHo : Ob.top ⟶ Comp (Mor.im δ) := compLift (Mor.im δ) (Mor.pair uSucAlt uSuc) hValidHo
  let hoImDescPt : Ob.top ⟶ Ob.nat :=
    Mor.imDescParam δ fHo hRespHo ∘ Mor.pair Mor.id ptImHo
  if isCoreReadbackMor hoImDescPt.raw then
    fail "hoImDescPt unexpectedly classified as isCoreReadbackMor"
  checkNatZeroVmCertified "hoImDescParam (non-structural higher-order fiber)" hoImDescPt 42

  -- D. Executable `readbackNatPair` and `readbackProd`
  let pairPt₁ := Mor.pair (Protop.Examples.addPt 17 25) (Protop.Examples.predViaOmega 41)
  match readbackNatPair pairPt₁ with
  | .ok res =>
    if (res.fstVal, res.sndVal) != (42, 41) then
      fail s!"readbackNatPair₁ mismatch: {(res.fstVal, res.sndVal)}"
    if rawProofNodeCount res.rawProof == 0 then
      fail "readbackNatPair₁ zero nodes"
  | .error e =>
    fail s!"readbackNatPair₁ error: {repr e}"

  let pairPt₂ := Protop.divModSucc ∘ Mor.pair (Mor.numeral 42) (Mor.numeral 4)
  match readbackNatPair pairPt₂ with
  | .ok res =>
    if (res.fstVal, res.sndVal) != (8, 2) then
      fail s!"readbackNatPair₂ mismatch: {(res.fstVal, res.sndVal)}"
    if rawProofNodeCount res.rawProof == 0 then
      fail "readbackNatPair₂ zero nodes"
  | .error e =>
    fail s!"readbackNatPair₂ error: {repr e}"

  let rbCompNat (a : Ob.top ⟶ Ob.nat) : Except ReadbackError (CompReadback a) :=
    match readbackNat a with
    | .ok r => .ok r.toComp
    | .error e => .error e
  let prodPt := Mor.pair (Mor.numeral 7) (Protop.Examples.addPt 2 3)
  match readbackProd prodPt rbCompNat rbCompNat with
  | .ok res =>
    let _ : res.fst.isPure = true := res.hFstPure
    let _ : res.snd.isPure = true := res.hSndPure
    let _ : res.proof.isPure = true := res.hPure
    if (eqMor? res.fst.raw (Mor.numeral 7).raw).isNone ||
       (eqMor? res.snd.raw (Mor.numeral 5).raw).isNone then
      fail "readbackProd component mismatch"
    if !(res.fst.isPure && res.snd.isPure) then
      fail "readbackProd component purity check failed"
    if rawProofNodeCount res.rawProof == 0 then
      fail "readbackProd zero nodes"
  | .error e =>
    fail s!"readbackProd error: {repr e}"

  -- Higher-order ImageDescentBeta regression & doubling-fuel drivers
  ImageDescentBetaRegression.runCheck false
  ImageDescentBetaRegression.runCheck true

  match readbackNatAuto (Protop.Examples.predViaOmega 41) 1 20 with
  | .ok r =>
    if r.val != 41 then fail s!"readbackNatAuto pred mismatch: {r.val}"
    checkProofDagCertified "readbackNatAuto(predViaOmega 41)" (Protop.Examples.predViaOmega 41) (Mor.numeral 41) r.rawProof
  | .error e => fail s!"readbackNatAuto failed: {repr e}"
  match readbackNatAuto (Protop.Examples.addPt 17 25) 1 0 with
  | .error .outOfFuel => pure ()
  | .error e => fail s!"readbackNatAuto(maxRounds=0) should return .outOfFuel, got {repr e}"
  | .ok _ => fail "readbackNatAuto(maxRounds=0) unexpectedly succeeded"
  match readbackNatAuto tinyImpureNat 64 24 with
  | .error .impureTerm => pure ()
  | .error e => fail s!"readbackNatAuto(tinyImpureNat) should return .impureTerm, got {repr e}"
  | .ok _ => fail "readbackNatAuto(tinyImpureNat) unexpectedly succeeded"

  match readbackNatPairAuto pairPt₁ 1 20 with
  | .ok r => if (r.fstVal, r.sndVal) != (42, 41) then fail s!"readbackNatPairAuto mismatch: {(r.fstVal, r.sndVal)}"
  | .error e => fail s!"readbackNatPairAuto failed: {repr e}"
  match readbackNatPairAuto (Mor.pair tinyImpureNat (Mor.numeral 0)) 64 24 with
  | .error .impureTerm => pure ()
  | .error e => fail s!"readbackNatPairAuto(impure) should return .impureTerm, got {repr e}"
  | .ok _ => fail "readbackNatPairAuto(impure) unexpectedly succeeded"

  -- E. Executable `readbackNatCoprod` (both `.left` and `.right`)
  let copL : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := inl ∘ Protop.Examples.addPt 17 25
  let hCopL : copL.isPure = true := Mor.comp_isPure (inl_isPure rfl rfl) (addPt_isPure 17 25)
  match readbackNatCoprod copL hCopL with
  | .ok (.left n _ _ _ _) =>
    if n != 42 then fail s!"readbackNatCoprod left mismatch: got {n}, expected 42"
  | .ok (.right n _ _ _ _) =>
    fail s!"readbackNatCoprod left returned right {n}"
  | .error e =>
    fail s!"readbackNatCoprod left error: {repr e}"

  let copR : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := inr ∘ Protop.Examples.predViaOmega 41
  let hCopR : copR.isPure = true := Mor.comp_isPure (inr_isPure rfl rfl) (predViaOmega_isPure 41)
  match readbackNatCoprod copR hCopR with
  | .ok (.right n _ _ _ _) =>
    if n != 41 then fail s!"readbackNatCoprod right mismatch: got {n}, expected 41"
  | .ok (.left n _ _ _ _) =>
    fail s!"readbackNatCoprod right returned left {n}"
  | .error e =>
    fail s!"readbackNatCoprod right error: {repr e}"

  -- E. Coproduct readback reproducers (plus DAG certification)
  let directLeft : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := inl ∘ Mor.numeral 3
  let identityLeft : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := Mor.id ∘ directLeft
  let reassociatedLeft : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := (inl ∘ Mor.id) ∘ Mor.numeral 3
  let projectedLeft : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := Mor.fst ∘ Mor.pair directLeft (Mor.numeral 7)
  let omegaIdCoprod : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) := omegaId (Ob.nat +ₜ Ob.nat) ∘ directLeft
  let checkLeft3 (label : String) (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat)) (hp : pt.isPure = true) : IO Unit := do
    match readbackNatCoprod pt hp with
    | .ok (.left n rawPrf _ _ _) =>
      if n != 3 then
        fail s!"{label}: readbackNatCoprod got {n}, expected 3"
      checkProofDagCertified label pt (inl (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 3) rawPrf
    | .ok (.right n _ _ _ _) =>
      fail s!"{label}: readbackNatCoprod returned right {n}"
    | .error e =>
      fail s!"{label}: readbackNatCoprod error: {repr e}"
  let hCopOb : (Ob.nat +ₜ Ob.nat).isPure = true := coprodOb_isPure rfl rfl
  let hInl : (inl (X := Ob.nat) (Y := Ob.nat)).isPure = true := inl_isPure rfl rfl
  let hDirectLeft : directLeft.isPure = true := Mor.comp_isPure hInl (Mor.numeral_isPure 3)
  checkLeft3 "directLeft" directLeft hDirectLeft
  checkLeft3 "identityLeft" identityLeft (Mor.comp_isPure (Mor.id_isPure hCopOb) hDirectLeft)
  checkLeft3 "reassociatedLeft" reassociatedLeft
    (Mor.comp_isPure (Mor.comp_isPure hInl (Mor.id_isPure rfl)) (Mor.numeral_isPure 3))
  checkLeft3 "projectedLeft" projectedLeft
    (Mor.comp_isPure (Mor.fst_isPure hCopOb rfl) (Mor.pair_isPure hDirectLeft (Mor.numeral_isPure 7)))
  checkLeft3 "omegaIdCoprod" omegaIdCoprod
    (Mor.comp_isPure (omegaId_isPure hCopOb) hDirectLeft)

  -- F. Compact runtime rejection of impure `acNat` term
  match readbackNat tinyImpureNat with
  | .error .impureTerm => pure ()
  | .error e => fail s!"tinyImpureNat unexpected error: {repr e}"
  | .ok res => fail s!"tinyImpureNat unexpectedly succeeded with {res.val}"

  -- G. DAG-native `duplicatedEndo` scaling (O(n) DAG for 2^n-leaf morphisms) & negative tests
  let buildDuplicatedEndoMorph (n : Nat) (b0 : DagBuilder) : DagObId × DagMorId × DagBuilder :=
    let (natId, b1) := b0.obNat
    let (idNat, b2) := b1.morId natId
    let rec go : Nat → DagMorId → DagBuilder → DagMorId × DagBuilder
      | 0, f, b => (f, b)
      | k + 1, f, b =>
        let (f2, b') := b.morComp natId natId natId f f
        go k f2 b'
    let (fEnd, bEnd) := go n idNat b2
    (natId, fEnd, bEnd)
  let buildDuplicatedEndoIndepCert (n : Nat) : DagCert :=
    -- Prepend a dummy `Ob.top` so every node index shifts by +1 and `arrayPrefixEq` is `false`.
    let (_, bShift) := DagBuilder.empty.obTop
    let (natId, fEnd, bMor) := buildDuplicatedEndoMorph n bShift
    let (pRefl, bP1) := bMor.proofRefl natId natId fEnd
    let (pTrans, bP2) := bP1.proofTrans natId natId fEnd fEnd fEnd pRefl pRefl
    bP2.toDagCert pTrans
  for n in [8, 12, 16, 20, 40, 100] do
    let (natId, fEnd, epB) := buildDuplicatedEndoMorph n DagBuilder.empty
    let ep := epB.toEndpointSpec natId natId fEnd fEnd
    let (pRefl, bP1) := epB.proofRefl natId natId fEnd
    let (pTrans, bP2) := bP1.proofTrans natId natId fEnd fEnd fEnd pRefl pRefl
    let certPref := bP2.toDagCert pTrans
    let certIndep := buildDuplicatedEndoIndepCert n
    if !(arrayPrefixEq ep.entries certPref.entries) then
      fail s!"duplicatedEndo {n}: expected prefix fast path"
    if arrayPrefixEq ep.entries certIndep.entries then
      fail s!"duplicatedEndo {n}: expected non-prefix independent DAG"
    if (verifyDagCertPrefix ep certIndep).isSome then
      fail s!"duplicatedEndo {n}: prefix verifier should reject independent shifted DAG"
    match hEp : verifyEndpointDag ep with
    | none => fail s!"duplicatedEndo {n}: verifyEndpointDag failed"
    | some epSpec =>
      match verifyDagCertPrefixFor ep epSpec hEp certPref with
      | none => fail s!"duplicatedEndo {n}: verifyDagCertPrefixFor failed"
      | some vpPref =>
        let _ : vpPref.val.isPure = true := vpPref.property
        pure ()
      match verifyDagCertAgainstDagFor ep epSpec hEp certIndep with
      | none => fail s!"duplicatedEndo {n}: verifyDagCertAgainstDagFor failed"
      | some vpIndep =>
        let _ : vpIndep.val.isPure = true := vpIndep.property
        pure ()
    if n == 100 then
      IO.println s!"[PASS] duplicatedEndo 100 DAG verification (ep={ep.entries.size}, indep={certIndep.entries.size} entries)"
  -- Negative mismatch cases for DAG-native verifiers
  let (topIdBad, bNeg0) := DagBuilder.empty.obTop
  let (natIdBad, fEndBad, bNeg1) := buildDuplicatedEndoMorph 4 bNeg0
  let (idNatBad, bNeg2) := bNeg1.morId natIdBad
  let (pReflId, bNeg3) := bNeg2.proofRefl natIdBad natIdBad idNatBad
  let certIdOnly := bNeg3.toDagCert pReflId
  let epSwappedLhs := bNeg3.toEndpointSpec natIdBad natIdBad idNatBad fEndBad
  let epWrongCod := bNeg3.toEndpointSpec natIdBad topIdBad idNatBad idNatBad
  if (verifyDagCertPrefix epSwappedLhs certIdOnly).isSome then
    fail "negative DAG test: swapped lhs/rhs accepted by prefix verifier"
  if (verifyDagCertAgainstDag epSwappedLhs certIdOnly).isSome then
    fail "negative DAG test: swapped lhs/rhs accepted by independent verifier"
  if (verifyEndpointDag epWrongCod).isSome ||
     (verifyDagCertPrefix epWrongCod certIdOnly).isSome ||
     (verifyDagCertAgainstDag epWrongCod certIdOnly).isSome then
    fail "negative DAG test: wrong codomain accepted"
  -- Corrupted prefix entry vs original endpoint
  let (nat8, f8, epB8) := buildDuplicatedEndoMorph 8 DagBuilder.empty
  let ep8 := epB8.toEndpointSpec nat8 nat8 f8 f8
  let (p8, bP8) := epB8.proofRefl nat8 nat8 f8
  let cert8 := bP8.toDagCert p8
  let ep8CorruptPrefix : DagEndpointSpec :=
    { ep8 with entries := ep8.entries.set! 0 (.ob .top) }
  if (verifyDagCertPrefix ep8CorruptPrefix cert8).isSome then
    fail "negative DAG test: corrupted prefix entry accepted by prefix verifier"
  if (verifyDagCertAgainstDag ep8CorruptPrefix cert8).isSome then
    fail "negative DAG test: corrupted prefix entry accepted by independent verifier"
  -- Independent DAG with different morphism depth (`n = 8` vs `n = 9`)
  let cert9Indep := buildDuplicatedEndoIndepCert 9
  if (verifyDagCertAgainstDag ep8 cert9Indep).isSome then
    fail "negative DAG test: depth mismatch (8 vs 9) accepted"

  -- H. Proof-bearing pullback DAG scaling, duplicate-proof canonicalization,
  --    and empty-endpoint/bounds rejection
  let buildPullback (n : Nat) (shift : Bool) :
      DagEndpointSpec × DagCert × Nat × Nat × Nat × Nat :=
    let b0 := if shift then (DagBuilder.empty.obTop).2 else DagBuilder.empty
    let (natId, b1) := b0.obNat
    let (idNat, b2) := b1.morId natId
    let rec goPull : Nat → DagMorId → DagBuilder → DagMorId × DagBuilder
      | 0, f, b => (f, b)
      | k + 1, f, b =>
        let (f2, b') := b.morComp natId natId natId f f
        goPull k f2 b'
    let (fEnd, b3) := goPull n idNat b2
    let (fibOb, b4) := b3.obFib natId natId natId fEnd fEnd
    let (fCompId, b5) := b4.morComp natId natId natId fEnd idNat
    let (compat, b6) := b5.proofRefl natId natId fCompId
    let (lift, b7) := b6.morFib natId natId natId natId fEnd fEnd idNat idNat compat fibOb
    let ep := b7.toEndpointSpec natId fibOb lift lift
    let (root, b8) := b7.proofRefl natId fibOb lift
    (ep, b8.toDagCert root, idNat.idx, fEnd.idx, fibOb.idx, compat.idx)

  for n in [8, 12, 16, 20, 40, 100] do
    let (ep, prefixCert, _, _, _, _) := buildPullback n false
    let (_, independentCert, _, _, _, _) := buildPullback n true
    if !(arrayPrefixEq ep.entries prefixCert.entries) then
      fail s!"pullback {n}: expected prefix fast path"
    if arrayPrefixEq ep.entries independentCert.entries then
      fail s!"pullback {n}: independent cert unexpectedly shared prefix"
    if (verifyDagCertPrefix ep independentCert).isSome then
      fail s!"pullback {n}: prefix verifier should reject shifted independent DAG"
    match hEp : verifyEndpointDag ep with
    | none => fail s!"pullback {n}: verifyEndpointDag failed"
    | some epSpec =>
      match verifyDagCertPrefix ep prefixCert with
      | none => fail s!"pullback {n}: verifyDagCertPrefix failed"
      | some vpPref =>
        let _ : vpPref.proof.isPure = true := vpPref.hPure
        pure ()
      match verifyDagCertPrefixFor ep epSpec hEp prefixCert with
      | none => fail s!"pullback {n}: verifyDagCertPrefixFor failed"
      | some vpPrefFor =>
        let _ : vpPrefFor.val.isPure = true := vpPrefFor.property
        pure ()
      match verifyDagCertAgainstDag ep independentCert with
      | none => fail s!"pullback {n}: verifyDagCertAgainstDag failed"
      | some vpIndep =>
        let _ : vpIndep.proof.isPure = true := vpIndep.hPure
        pure ()
      match verifyDagCertAgainstDagFor ep epSpec hEp independentCert with
      | none => fail s!"pullback {n}: verifyDagCertAgainstDagFor failed"
      | some vpIndepFor =>
        let _ : vpIndepFor.val.isPure = true := vpIndepFor.property
        pure ()
    if n == 100 then
      IO.println s!"[PASS] proof-bearing pullback DAG depth 100 (ep={ep.entries.size}, indep={independentCert.entries.size} entries)"

  -- Duplicate proof nodes and unshared duplicate morphism+proof layout across independent DAGs
  for n in [2, 20] do
    let (ep, _, _, fEndIdx, fibObIdx, witnessId) := buildPullback n false
    let (_, independentCert, _, _, _, indepWitnessId) := buildPullback n true
    let witness := (ep.entries[witnessId]?).getD (.ob .top)
    let indepWitness := (independentCert.entries[indepWitnessId]?).getD (.ob .top)
    let epDup : DagEndpointSpec := { ep with entries := ep.entries.push witness }
    if (verifyEndpointDag epDup).isNone then
      fail s!"dup-proof n={n}: duplicate-proof endpoint invalid"
    if (verifyDagCertAgainstDag epDup independentCert).isNone then
      fail s!"dup-proof n={n}: duplicate-proof endpoint rejected against independent cert"
    let certDup : DagCert := { independentCert with entries := independentCert.entries.push indepWitness }
    if (verifyDagCertAgainstDag ep certDup).isNone then
      fail s!"dup-proof n={n}: independent cert with trailing duplicate proof rejected"
    let natIdx := ep.domId
    let baseSize := ep.entries.size
    let idCopyIdx := baseSize
    let fCompCopyIdx := baseSize + 1
    let compatCopyIdx := baseSize + 2
    let liftCopyIdx := baseSize + 3
    let epUnshared : DagEndpointSpec :=
      { entries :=
          (((ep.entries.push (.mor { domIdx := natIdx, codIdx := natIdx, op := .id natIdx }))
            |>.push (.mor { domIdx := natIdx, codIdx := natIdx, op := .comp natIdx natIdx natIdx fEndIdx idCopyIdx }))
            |>.push (.proof { domIdx := natIdx, codIdx := natIdx, lhsIdx := fCompCopyIdx, rhsIdx := fCompCopyIdx, rule := .refl fCompCopyIdx }))
            |>.push (.mor { domIdx := natIdx, codIdx := fibObIdx, op := .fib natIdx natIdx natIdx natIdx fEndIdx fEndIdx idCopyIdx idCopyIdx compatCopyIdx })
      , domId := natIdx
      , codId := fibObIdx
      , lhsId := liftCopyIdx
      , rhsId := liftCopyIdx }
    match hEpU : verifyEndpointDag epUnshared with
    | none => fail s!"dup-proof n={n}: unshared duplicate endpoint invalid"
    | some epSpecU =>
      if (verifyDagCertAgainstDagFor epUnshared epSpecU hEpU independentCert).isNone then
        fail s!"dup-proof n={n}: unshared duplicate morphism+proof endpoint rejected"

  -- Empty endpoint entries and malformed standalone DAG inputs must all be rejected
  let (ep2, prefixCert2, _, _, _, _) := buildPullback 2 false
  let epEmpty : DagEndpointSpec := { ep2 with entries := #[] }
  if (verifyEndpointDag epEmpty).isSome then
    fail "empty endpoint accepted by verifyEndpointDag"
  if (verifyDagCertPrefix epEmpty prefixCert2).isSome then
    fail "empty endpoint accepted by verifyDagCertPrefix"
  if (verifyDagCertAgainstDag epEmpty prefixCert2).isSome then
    fail "empty endpoint accepted by verifyDagCertAgainstDag"
  let badRoot : DagCert := { prefixCert2 with root := prefixCert2.entries.size }
  let badKind : DagEndpointSpec := { ep2 with domId := ep2.lhsId }
  let badForward : DagCert :=
    { prefixCert2 with entries := prefixCert2.entries.push (.ob (.exp prefixCert2.entries.size 0)) }
  if (verifyDagCert badRoot).isSome then
    fail "out-of-range root accepted"
  if (verifyEndpointDag badKind).isSome then
    fail "wrong-kind endpoint ID accepted"
  if (verifyDagCert badForward).isSome then
    fail "self-referential DAG entry accepted"

  IO.println "Track B2 readback, normal-form & proof-checker tests passed."
  : IO Unit)

-- ============================================================
-- Independent Doubling-Fuel Driver Checks
-- ============================================================

namespace FuelDriverRegression

open Protop.FreeTopos

private def thresholdRun (fuel : Nat) : Except ReadbackError Nat :=
  if fuel >= 5 then .ok fuel else .error .outOfFuel

private def stoppingErrorRun (fuel : Nat) : Except ReadbackError Nat :=
  if fuel < 4 then .error .outOfFuel
  else if fuel == 4 then .error (.unsupportedMorph "independent-driver-sentinel")
  else .ok 99

private def expectNat (label : String) (expected : Nat)
    (result : Except ReadbackError Nat) : IO Unit := do
  match result with
  | .error e => throw (IO.userError s!"{label}: unexpected error {repr e}")
  | .ok n =>
    if n != expected then
      throw (IO.userError s!"{label}: expected {expected}, got {n}")

private def expectFuelError {α : Type} (label : String)
    (result : Except ReadbackError α) : IO Unit := do
  match result with
  | .error .outOfFuel => pure ()
  | .error e => throw (IO.userError s!"{label}: expected outOfFuel, got {repr e}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def point : Ob.top ⟶ natPure.1 :=
  Mor.id ∘ (Mor.suc ∘ (Mor.suc ∘ Mor.numeral 3))

private def getPoint (label : String) (startFuel rounds : Nat) :
    IO (PointReadback natPure point) := do
  match readbackPointAuto natPure point startFuel rounds with
  | .error e => throw (IO.userError s!"{label}: unexpected error {repr e}")
  | .ok r => return r

private def checkPoint (label : String) (r : PointReadback natPure point) : IO Unit := do
  let n : Nat := r.rep
  if n != 5 then
    throw (IO.userError s!"{label}: expected literal 5, got {n}")
  if !(rawMorEq r.rep.decode.1.raw (Mor.numeral 5).raw) then
    throw (IO.userError s!"{label}: decoded syntax is not the returned numeral")
  if !(rawProofEq r.rawProof r.proof.raw) then
    throw (IO.userError s!"{label}: returned raw proof differs from typed proof")
  if !r.rawProof.isPure then
    throw (IO.userError s!"{label}: returned raw proof is impure")
  if (verifyPureProof Ob.top.raw Ob.nat.raw point.raw
      r.rep.decode.1.raw r.rawProof).isNone then
    throw (IO.userError s!"{label}: exact-endpoint certificate rejected")
  if (verifyPureProof Ob.top.raw Ob.nat.raw point.raw
      (Mor.numeral 6).raw r.rawProof).isSome then
    throw (IO.userError s!"{label}: wrong RHS accepted")
  if (verifyPureProof Ob.top.raw Ob.nat.raw (Mor.numeral 5).raw
      r.rep.decode.1.raw r.rawProof).isSome then
    throw (IO.userError s!"{label}: wrong LHS accepted")

private def checkSame (label : String)
    (a b : PointReadback natPure point) : IO Unit := do
  let na : Nat := a.rep
  let nb : Nat := b.rep
  if na != nb then
    throw (IO.userError s!"{label}: representative changed")
  if !(rawMorEq a.rep.decode.1.raw b.rep.decode.1.raw) then
    throw (IO.userError s!"{label}: decoded raw syntax changed")
  if !(rawProofEq a.rawProof b.rawProof) then
    throw (IO.userError s!"{label}: raw certificate changed")

def run : IO Unit := do
  if rawMorEq point.raw (Mor.numeral 5).raw then
    throw (IO.userError "probe setup: original input and negative LHS must differ syntactically")
  expectFuelError "generic zero rounds" (runDoublingFuel thresholdRun 0 0)
  expectFuelError "generic three rounds" (runDoublingFuel thresholdRun 0 3)
  expectNat "generic seed-zero success" 8 (runDoublingFuel thresholdRun 0 4)
  expectNat "generic round extension" 8 (runDoublingFuel thresholdRun 0 12)
  expectNat "generic seed-one agreement" 8 (runDoublingFuel thresholdRun 1 4)
  match runDoublingFuel stoppingErrorRun 0 12 with
  | .error (.unsupportedMorph msg) =>
    if msg != "independent-driver-sentinel" then
      throw (IO.userError s!"generic error payload changed: {msg}")
  | .error e => throw (IO.userError s!"generic wrong error: {repr e}")
  | .ok _ => throw (IO.userError "generic driver retried after non-fuel error")

  expectFuelError "point zero rounds" (readbackPointAuto natPure point 0 0)
  expectFuelError "point one round" (readbackPointAuto natPure point 0 1)
  let fromZero ← getPoint "point seed zero" 0 16
  let moreRounds ← getPoint "point extra rounds" 0 24
  let fromOne ← getPoint "point seed one" 1 16
  checkPoint "point seed zero" fromZero
  checkPoint "point extra rounds" moreRounds
  checkPoint "point seed one" fromOne
  checkSame "point exact round extension" fromZero moreRounds
  checkSame "point exact zero/one seed agreement" fromZero fromOne
  IO.println "FuelDriverRegression passed."

#eval run

end FuelDriverRegression

-- ============================================================
-- Shared-DAG Serializer & Certificate Checks
-- ============================================================

namespace DagSharingRegression

private def require (b : Bool) (msg : String) : IO Unit := do
  if !b then throw (IO.userError msg)

private def sharedRaw : Nat → RawProof
  | 0 => .refl .top .nat .zero
  | k + 1 =>
    let p := sharedRaw k
    .trans .top .nat .zero .zero .zero p p

@[noinline] private def separatelyBuiltRaw (n salt : Nat) : RawProof :=
  match n with
  | 0 => .refl .top .nat .zero
  | k + 1 =>
    .trans .top .nat .zero .zero .zero
      (separatelyBuiltRaw k (2 * salt + 1))
      (separatelyBuiltRaw k (2 * salt + 2))

private def obtain (label : String) (p : RawProof) : IO DagCert := do
  match rawProofToDag p with
  | none => throw (IO.userError s!"DagSharingRegression ({label}): serialization returned none")
  | some c => pure c

private def checkZeroCert (label : String) (c : DagCert) : IO Unit := do
  let zero : Ob.top ⟶ Ob.nat := Mor.zero
  let one : Ob.top ⟶ Ob.nat := Mor.numeral 1
  require ((certifyDagCert zero zero c).isSome)
    s!"DagSharingRegression ({label}): valid certificate rejected"
  require ((verifyDagCertEndpointsWf zero.wf one.wf c).isNone)
    s!"DagSharingRegression ({label}): wrong RHS accepted"
  require ((verifyDagCertEndpointsWf one.wf zero.wf c).isNone)
    s!"DagSharingRegression ({label}): wrong LHS accepted"
  let badRoot : DagCert := { c with root := c.entries.size }
  require ((verifyDagCertEndpointsWf zero.wf zero.wf badRoot).isNone)
    s!"DagSharingRegression ({label}): out-of-bounds root accepted"

private def impureProof : RawProof :=
  let idTN := Mor.id (X := Ob.top ×ₜ Ob.nat)
  let hSurj : Protop.Internal.Valid (Mor.im idTN) :=
    Proof.sym (Proof.rightId (Mor.im idTN)) ⟫ Proof.imIntro idTN
  let ac := Protop.AC.Proof.acNat idTN hSurj
  (Proof.sym ac ⟫ ac).raw

def run : IO Unit := do
  for depth in [0, 8, 40, 128] do
    let c ← obtain s!"shared depth {depth}" (sharedRaw depth)
    let stats := dagCertStats c
    require (stats.proofEntries == depth + 1)
      s!"DagSharingRegression: depth {depth} wrong unique proof count {stats.proofEntries}"
    require (stats.totalEntries == depth + 4)
      s!"DagSharingRegression: depth {depth} wrong total DAG count {stats.totalEntries}"
    checkZeroCert s!"shared depth {depth}" c

  let a ← obtain "shared layout" (sharedRaw 8)
  let b ← obtain "separately built layout" (separatelyBuiltRaw 8 0)
  require (a.entries == b.entries && a.root == b.root)
    "DagSharingRegression: serialization changed with allocation/construction shape"
  checkZeroCert "separately built layout" b

  let refl : RawProof := .refl .top .nat .zero
  let symm : RawProof := .sym .top .nat .zero .zero refl
  let distinct ← obtain "same-endpoint distinct derivations"
    (.trans .top .nat .zero .zero .zero refl symm)
  require ((dagCertStats distinct).proofEntries == 3)
    "DagSharingRegression: different derivations with same endpoints were conflated"
  checkZeroCert "same-endpoint distinct derivations" distinct
  require ((rawProofToDag impureProof).isNone)
    "DagSharingRegression: AC-bearing syntax accepted by pure serializer"
  IO.println "DagSharingRegression passed."

#eval run

end DagSharingRegression
