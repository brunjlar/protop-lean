import Protop.Syntax
import Protop.Combinators
import Protop.NatArith
import Protop.VM.Compile

set_option relaxedAutoImplicit false

namespace Protop.Examples

open Protop.VM

def defaultFuel : Nat := 1_000_000

-- 1. Arithmetic: add and mul

abbrev addCurried : Ob.nat ⟶ (Ob.nat ^ₜ Ob.nat) := Protop.addCurried

abbrev add : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Protop.add

def addPt (m n : Nat) : Ob.top ⟶ Ob.nat :=
  add ∘ Mor.pair (Mor.numeral m) (Mor.numeral n)

abbrev mulCurried : Ob.nat ⟶ (Ob.nat ^ₜ Ob.nat) := Protop.mulCurried

abbrev mul : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Protop.mul

def mulPt (m n : Nat) : Ob.top ⟶ Ob.nat :=
  mul ∘ Mor.pair (Mor.numeral m) (Mor.numeral n)

-- 2. Predecessor on positive numerals via the subobject classifier (ω)

abbrev stepPred : (Ob.nat ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) := Protop.stepPred

abbrev predPair : Ob.nat ⟶ (Ob.nat ×ₜ Ob.nat) := Protop.predPair

abbrev predRaw : Ob.nat ⟶ Ob.nat := Protop.predRaw

def idEqRec : Mor.id ≅ Mor.natRec Mor.zero Mor.suc :=
  let pz := Proof.leftId Mor.zero
  let ps := Proof.leftId Mor.suc ⟫ Proof.sym (Proof.rightId Mor.suc)
  Proof.recUnique Mor.zero Mor.suc Mor.id pz ps

def sndPredPairEqRec : (Mor.snd ∘ predPair) ≅ Mor.natRec Mor.zero Mor.suc :=
  let pz : ((Mor.snd ∘ predPair) ∘ Mor.zero) ≅ Mor.zero :=
    Proof.ass Mor.snd predPair Mor.zero ⟫
    Proof.cong (Proof.refl Mor.snd) (Proof.recZ (Mor.pair Mor.zero Mor.zero) stepPred) ⟫
    Proof.pair2 Mor.zero Mor.zero
  let ps : ((Mor.snd ∘ predPair) ∘ Mor.suc) ≅ (Mor.suc ∘ (Mor.snd ∘ predPair)) :=
    Proof.ass Mor.snd predPair Mor.suc ⟫
    Proof.cong (Proof.refl Mor.snd) (Proof.recS (Mor.pair Mor.zero Mor.zero) stepPred) ⟫
    Proof.sym (Proof.ass Mor.snd stepPred predPair) ⟫
    Proof.cong (Proof.pair2 Mor.snd (Mor.suc ∘ Mor.snd)) (Proof.refl predPair) ⟫
    Proof.ass Mor.suc Mor.snd predPair
  Proof.recUnique Mor.zero Mor.suc (Mor.snd ∘ predPair) pz ps

def sndPredPair : (Mor.snd ∘ predPair) ≅ Mor.id :=
  sndPredPairEqRec ⟫ Proof.sym idEqRec

def predRawSuc : (predRaw ∘ Mor.suc) ≅ Mor.id :=
  Proof.ass Mor.fst predPair Mor.suc ⟫
  Proof.cong (Proof.refl Mor.fst) (Proof.recS (Mor.pair Mor.zero Mor.zero) stepPred) ⟫
  Proof.sym (Proof.ass Mor.fst stepPred predPair) ⟫
  Proof.cong (Proof.pair1 Mor.snd (Mor.suc ∘ Mor.snd)) (Proof.refl predPair) ⟫
  sndPredPair

def sucMono : Mor.pi1 Mor.suc Mor.suc ≅ Mor.pi2 Mor.suc Mor.suc :=
  let p₁ := Mor.pi1 Mor.suc Mor.suc
  let p₂ := Mor.pi2 Mor.suc Mor.suc
  Proof.sym (Proof.leftId p₁) ⟫
  Proof.cong (Proof.sym predRawSuc) (Proof.refl p₁) ⟫
  Proof.ass predRaw Mor.suc p₁ ⟫
  Proof.cong (Proof.refl predRaw) (Proof.pi1Pi2 Mor.suc Mor.suc) ⟫
  Proof.sym (Proof.ass predRaw Mor.suc p₂) ⟫
  Proof.cong predRawSuc (Proof.refl p₂) ⟫
  Proof.leftId p₂

def isPos : Ob.nat ⟶ Ob.omega :=
  Mor.chi sucMono

def predPos : Ob.fib isPos Mor.true ⟶ Ob.nat :=
  Mor.omega sucMono

def posProof (n : Nat) :
    (isPos ∘ Mor.numeral (n + 1)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.sym (Proof.ass isPos Mor.suc (Mor.numeral n)) ⟫
  Proof.cong (Proof.chiComm sucMono) (Proof.refl (Mor.numeral n)) ⟫
  Proof.ass Mor.true (Mor.bang Ob.nat) (Mor.numeral n) ⟫
  Proof.cong (Proof.refl Mor.true) (Proof.term _ _)

def predViaOmega (n : Nat) : Ob.top ⟶ Ob.nat :=
  Mor.omegaOf sucMono (Mor.numeral (n + 1)) (posProof n)

-- 3. Χ-uniqueness proof executed end-to-end

def addOne : Ob.nat ⟶ Ob.nat :=
  add ∘ Mor.pair (Mor.numeral 1 ∘ Mor.bang Ob.nat) Mor.id

def addOneEqSuc : addOne ≅ Mor.suc :=
  let oneBang := Mor.numeral 1 ∘ Mor.bang Ob.nat
  let zeroBang := Mor.zero ∘ Mor.bang Ob.nat
  let zCurry := Mor.curry Mor.snd
  let sCurry := Mor.curry (Mor.suc ∘ Mor.eval)
  let stepRec : (addCurried ∘ oneBang) ≅ (sCurry ∘ (zCurry ∘ Mor.bang Ob.nat)) :=
    Proof.cong (Proof.refl addCurried) (Proof.ass Mor.suc Mor.zero (Mor.bang Ob.nat)) ⟫
    Proof.sym (Proof.ass addCurried Mor.suc zeroBang) ⟫
    Proof.cong (Proof.recS zCurry sCurry) (Proof.refl zeroBang) ⟫
    Proof.ass sCurry addCurried zeroBang ⟫
    Proof.cong (Proof.refl sCurry) (Proof.sym (Proof.ass addCurried Mor.zero (Mor.bang Ob.nat))) ⟫
    Proof.cong (Proof.refl sCurry) (Proof.cong (Proof.recZ zCurry sCurry) (Proof.refl (Mor.bang Ob.nat)))
  let pairExpand :
      (Mor.pair (addCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair oneBang Mor.id) ≅
        Mor.pair (sCurry ∘ (zCurry ∘ Mor.bang Ob.nat)) Mor.id :=
    Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair oneBang Mor.id) ⟫
    Proof.pairCong
      (Proof.ass addCurried Mor.fst (Mor.pair oneBang Mor.id) ⟫
        Proof.cong (Proof.refl addCurried) (Proof.pair1 oneBang Mor.id) ⟫
        stepRec)
      (Proof.pair2 oneBang Mor.id)
  Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair oneBang Mor.id) ⟫
  Proof.cong (Proof.refl Mor.eval) pairExpand ⟫
  Proof.betaExp (Mor.suc ∘ Mor.eval) (zCurry ∘ Mor.bang Ob.nat) Mor.id ⟫
  Proof.ass Mor.suc Mor.eval (Mor.pair (zCurry ∘ Mor.bang Ob.nat) Mor.id) ⟫
  Proof.cong (Proof.refl Mor.suc)
    (Proof.betaExp Mor.snd (Mor.bang Ob.nat) Mor.id ⟫
      Proof.pair2 (Mor.bang Ob.nat) Mor.id) ⟫
  Proof.rightId Mor.suc

def addOneMono : Mor.pi1 addOne addOne ≅ Mor.pi2 addOne addOne :=
  Proof.monoCong (Proof.sym addOneEqSuc) sucMono

def chiSucEqChiAddOne : Mor.chi sucMono ≅ Mor.chi addOneMono :=
  Proof.chiInvariant sucMono addOneMono (Proof.sym addOneEqSuc)

def posProofAddOne (n : Nat) :
    (Mor.chi addOneMono ∘ Mor.numeral (n + 1)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.cong (Proof.refl (Mor.chi addOneMono))
    (Proof.cong (Proof.sym addOneEqSuc) (Proof.refl (Mor.numeral n))) ⟫
  Proof.sym (Proof.ass (Mor.chi addOneMono) addOne (Mor.numeral n)) ⟫
  Proof.cong (Proof.chiComm addOneMono) (Proof.refl (Mor.numeral n)) ⟫
  Proof.ass Mor.true (Mor.bang Ob.nat) (Mor.numeral n) ⟫
  Proof.cong (Proof.refl Mor.true) (Proof.term _ _)

def posProofViaChi (n : Nat) :
    (isPos ∘ Mor.numeral (n + 1)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.cong chiSucEqChiAddOne (Proof.refl (Mor.numeral (n + 1))) ⟫
  posProofAddOne n

def predViaChiAndOmega (n : Nat) : Ob.top ⟶ Ob.nat :=
  Mor.omegaOf sucMono (Mor.numeral (n + 1)) (posProofViaChi n)

def posProofViaChiRev (n : Nat) :
    (Mor.chi addOneMono ∘ Mor.numeral (n + 1)) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.cong (Proof.sym chiSucEqChiAddOne) (Proof.refl (Mor.numeral (n + 1))) ⟫
  posProof n

def predViaChiRev (n : Nat) : Ob.top ⟶ Ob.nat :=
  Mor.omegaOf addOneMono (Mor.numeral (n + 1)) (posProofViaChiRev n)

-- 4. Static closedness and kernel-checked evaluation theorems

theorem add_isClosed : (compileMor add).isClosed = true :=
  compileMor_isClosed _

theorem mul_isClosed : (compileMor mul).isClosed = true :=
  compileMor_isClosed _

theorem predPos_isClosed : (compileMor predPos).isClosed = true :=
  compileMor_isClosed _

theorem sucMono_isClosed : (compileProof sucMono).isClosed = true :=
  compileProof_isClosed _

theorem chiSucEqChiAddOne_isClosed : (compileProof chiSucEqChiAddOne).isClosed = true :=
  compileProof_isClosed _

theorem predViaOmega_41_isClosed : (compileMor (predViaOmega 41)).isClosed = true :=
  compileMor_isClosed _

theorem predViaChi_41_isClosed : (compileMor (predViaChiAndOmega 41)).isClosed = true :=
  compileMor_isClosed _

theorem predViaChiRev_41_isClosed : (compileMor (predViaChiRev 41)).isClosed = true :=
  compileMor_isClosed _

section
set_option maxRecDepth 65536

theorem eval_add_0_0 : evalNat defaultFuel (addPt 0 0) = .ok 0 := by
  rfl

theorem eval_add_17_25 : evalNat defaultFuel (addPt 17 25) = .ok 42 := by
  rfl

theorem eval_mul_6_7 : evalNat defaultFuel (mulPt 6 7) = .ok 42 := by
  rfl

theorem eval_pred_omega_0 : evalNat defaultFuel (predViaOmega 0) = .ok 0 := by
  rfl

theorem eval_pred_omega : evalNat defaultFuel (predViaOmega 41) = .ok 41 := by
  rfl

theorem eval_pred_chi : evalNat defaultFuel (predViaChiAndOmega 41) = .ok 41 := by
  rfl

theorem eval_pred_chi_rev : evalNat defaultFuel (predViaChiRev 41) = .ok 41 := by
  rfl

end

end Protop.Examples
