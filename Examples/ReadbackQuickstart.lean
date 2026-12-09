import Protop.Canonicity.DerivedReadbackBridge
import Protop.Examples

set_option relaxedAutoImplicit false

open Protop
open Protop.Canonicity
open Protop.Internal
open Protop.FreeTopos

/-!
# Quickstart: Executable Certified Point Readback

Run with (after building the project first so compiled `.olean` artifacts exist):
```bash
nix develop --command lake build
nix develop --command lake env lean --run Examples/ReadbackQuickstart.lean
```

Demonstrates zero-axiom certified readback (`readbackPointAuto` and `readbackCoprodAuto`)
across `ℕ`, exponentials (`ℕ^ℕ`), `Ω`, and tagged coproducts (`(ℕ^ℕ) +ₜ ℕ`), checking
emitted proofs independently via the hash-consed DAG verifier (`rawProofToDag` /
`certifyDagCert`, which handles shared internal-logic proof DAGs in `predViaOmega` and
tagged coproducts) and, for compact non-DAG terms (`ℕ^ℕ` and `Ω`), also via the structural
tree verifier (`verifyPureProof`).
-/

private def checkCert {X Y : Ob} (label : String)
    (lhs rhs : X ⟶ Y) (rawProof : RawProof) (typedProof : lhs ≅ rhs) : IO Nat := do
  if !rawProofEq rawProof typedProof.raw then
    throw (IO.userError s!"{label}: rawProof differs from typed proof")
  if !rawProof.isPure then
    throw (IO.userError s!"{label}: proof is not pure")
  if (verifyPureProof X.raw Y.raw lhs.raw rhs.raw rawProof).isNone then
    throw (IO.userError s!"{label}: verifyPureProof rejected certificate")
  match rawProofToDag rawProof with
  | none => throw (IO.userError s!"{label}: rawProofToDag failed")
  | some cert =>
    if (certifyDagCert lhs rhs cert).isNone then
      throw (IO.userError s!"{label}: certifyDagCert failed")
  return rawProofNodeCount rawProof

private def checkDagCertOnly {X Y : Ob} (label : String)
    (lhs rhs badRhs : X ⟶ Y) (rawProof : RawProof) : IO Nat := do
  if !fastPureProof false false rawProof then
    throw (IO.userError s!"{label}: proof is not pure")
  match rawProofToDag rawProof with
  | none => throw (IO.userError s!"{label}: rawProofToDag failed")
  | some cert =>
    if (certifyDagCert lhs rhs cert).isNone then
      throw (IO.userError s!"{label}: certifyDagCert failed")
    if (verifyDagCertEndpointsWf lhs.wf badRhs.wf cert).isSome then
      throw (IO.userError s!"{label}: DAG cert accepted wrong RHS")
    return cert.entries.size

def main : IO Unit := do
  -- 1. `ℕ`: `predViaOmega 41` (via `Ω` witness extraction)
  let ptNat : Ob.top ⟶ natPure.1 := Protop.Examples.predViaOmega 41
  match readbackPointAuto natPure ptNat 64 24 with
  | .error e => throw (IO.userError s!"ℕ quickstart failed: {repr e}")
  | .ok r =>
    let n : Nat := r.rep
    if n != 41 then
      throw (IO.userError s!"ℕ quickstart expected 41, got {n}")
    let dagEntries ← checkDagCertOnly "ℕ (predViaOmega 41)" ptNat r.rep.decode.1 (Mor.numeral 0) r.rawProof
    IO.println s!"1. readbackPointAuto ℕ (predViaOmega 41) = {n} (verified pure proof, {dagEntries} DAG entries)"

  -- 2. Exponential `ℕ^ℕ`: closed successor arrow `suc ∘ snd`
  let expNN := expPure natPure natPure
  let ptExp : Ob.top ⟶ expNN.1 :=
    Mor.id ∘ Mor.curry (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))
  match readbackPointAuto expNN ptExp 64 24 with
  | .error e => throw (IO.userError s!"ℕ^ℕ quickstart failed: {repr e}")
  | .ok r =>
    let expNodes ← checkCert "ℕ^ℕ (suc closure)" ptExp r.rep.decode.1 r.rawProof r.proof
    let decodedApp : Ob.top ⟶ Ob.nat := Mor.eval ∘ Mor.pair r.rep.decode.1 (Mor.numeral 41)
    match readbackNatAuto decodedApp 64 24 with
    | .error e => throw (IO.userError s!"ℕ^ℕ reapplication failed: {repr e}")
    | .ok appRes =>
      if appRes.val != 42 then
        throw (IO.userError s!"ℕ^ℕ reapplication expected 42, got {appRes.val}")
      let appNodes ← checkCert "ℕ^ℕ reapplied at 41" decodedApp (Mor.numeral appRes.val)
        appRes.rawProof appRes.proof
      IO.println s!"2. readbackPointAuto (ℕ^ℕ) verified ({expNodes} AST nodes); reapplied at 41 = {appRes.val} ({appNodes} AST nodes)"

  -- 3. Subobject classifier `Ω`: truth point `Mor.true`
  let ptOmega : Ob.top ⟶ omegaPure.1 := Mor.true
  match readbackPointAuto omegaPure ptOmega 64 24 with
  | .error e => throw (IO.userError s!"Ω quickstart failed: {repr e}")
  | .ok r =>
    let omNodes ← checkCert "Ω (true)" ptOmega r.rep.decode.1 r.rawProof r.proof
    IO.println s!"3. readbackPointAuto Ω (true) = subterminal truth fiber (verified pure proof, {omNodes} AST nodes)"

  -- 4. Derived tagged coproduct `(ℕ^ℕ) +ₜ ℕ`: `inr ∘ predViaOmega 41`
  let ptSum : Ob.top ⟶ (expNN.1 +ₜ natPure.1) :=
    inr (X := expNN.1) (Y := natPure.1) ∘ Protop.Examples.predViaOmega 41
  let badSum : Ob.top ⟶ (expNN.1 +ₜ natPure.1) :=
    inr (X := expNN.1) (Y := natPure.1) ∘ Mor.numeral 0
  match readbackCoprodAuto expNN natPure ptSum 64 24 with
  | .error e => throw (IO.userError s!"(ℕ^ℕ) +ₜ ℕ quickstart failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inl _ => throw (IO.userError "(ℕ^ℕ) +ₜ ℕ quickstart unexpectedly returned .inl")
    | .inr rv =>
      let n : Nat := rv
      if n != 41 then
        throw (IO.userError s!"(ℕ^ℕ) +ₜ ℕ quickstart expected 41, got {n}")
      let sumDagEntries ← checkDagCertOnly "(ℕ^ℕ) +ₜ ℕ (inr ∘ predViaOmega 41)"
        ptSum r.decode.1 badSum r.rawProof
      IO.println s!"4. readbackCoprodAuto ((ℕ^ℕ) +ₜ ℕ) = inr {n} (verified pure proof, {sumDagEntries} DAG entries)"

  IO.println "ReadbackQuickstart: ALL CHECKS PASSED."
