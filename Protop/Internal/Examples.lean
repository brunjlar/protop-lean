import Protop.Examples
import Protop.Internal.Core
import Protop.Internal.Logic
import Protop.Internal.DSL
import Protop.Internal.Colimits
import Protop.Eff.Soundness

set_option relaxedAutoImplicit false

namespace Protop.Internal.Examples

open Protop
open Protop.VM
open Protop.Examples
open Protop.Internal
open Protop.Internal.DSL

-- ============================================================
-- 1. DSL + Comprehension Subobject + Definite Description (ω)
-- ============================================================

def isPosDSL : Pred Ob.nat :=
  mb[ n : Ob.nat ⊢ ∃ k : Ob.nat, n = $(Mor.suc)(k) ]

def posNat : Ob :=
  mb_sub{ n : Ob.nat | ∃ k : Ob.nat, n = $(Mor.suc)(k) }

def predRelDSL : Pred (posNat ×ₜ Ob.nat) :=
  mb[ p : posNat, k : Ob.nat ⊢ $(compInc isPosDSL)(p) = $(Mor.suc)(k) ]

def predRelEx : Valid (existsₜ predRelDSL) := Protop.Proof.delay fun () =>
  let body : Pred (Ob.nat ×ₜ Ob.nat) := Mor.fst =ₜ (Mor.suc ∘ Mor.snd)
  let m := compInc isPosDSL ×ₘ Mor.id (X := Ob.nat)
  let subEq : (body ∘ m) ≅ predRelDSL :=
    eqSubstMap m Mor.fst (Mor.suc ∘ Mor.snd) ⟫
    eqCongTerm
      (Protop.Internal.Proof.fstProdMap (compInc isPosDSL) Mor.id)
      (Protop.Proof.ass Mor.suc Mor.snd m ⟫
       Protop.Internal.Proof.compCongR Mor.suc
         (Protop.Internal.Proof.sndProdMap (compInc isPosDSL) Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  validCong
    (existsSubst (compInc isPosDSL) body ⟫ existsCong subEq)
    (compIncValid isPosDSL)

def predRelUniq :
    ((predRelDSL ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (predRelDSL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) := Protop.Proof.delay fun () =>
  let Δ := (posNat ×ₜ Ob.nat) ×ₜ Ob.nat
  let pArg : Δ ⟶ posNat := Mor.fst ∘ Mor.fst
  let k₁ : Δ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let k₂ : Δ ⟶ Ob.nat := Mor.snd
  let p₁ : Δ ⟶ (posNat ×ₜ Ob.nat) := Mor.pair pArg k₁
  let p₂ : Δ ⟶ (posNat ×ₜ Ob.nat) := Mor.pair pArg k₂
  let eq1 : (predRelDSL ∘ p₁) ≅ ((compInc isPosDSL ∘ pArg) =ₜ (Mor.suc ∘ k₁)) :=
    eqSubstMap p₁ (compInc isPosDSL ∘ Mor.fst) (Mor.suc ∘ Mor.snd) ⟫
    eqCongTerm
      (Protop.Proof.ass (compInc isPosDSL) Mor.fst p₁ ⟫
       Protop.Internal.Proof.compCongR (compInc isPosDSL) (Protop.Proof.pair1 pArg k₁))
      (Protop.Proof.ass Mor.suc Mor.snd p₁ ⟫
       Protop.Internal.Proof.compCongR Mor.suc (Protop.Proof.pair2 pArg k₁))
  let eq2 : (predRelDSL ∘ p₂) ≅ ((compInc isPosDSL ∘ pArg) =ₜ (Mor.suc ∘ k₂)) :=
    eqSubstMap p₂ (compInc isPosDSL ∘ Mor.fst) (Mor.suc ∘ Mor.snd) ⟫
    eqCongTerm
      (Protop.Proof.ass (compInc isPosDSL) Mor.fst p₂ ⟫
       Protop.Internal.Proof.compCongR (compInc isPosDSL) (Protop.Proof.pair1 pArg k₂))
      (Protop.Proof.ass Mor.suc Mor.snd p₂ ⟫
       Protop.Internal.Proof.compCongR Mor.suc (Protop.Proof.pair2 pArg k₂))
  let h1 : _ ⊢ₜ ((compInc isPosDSL ∘ pArg) =ₜ (Mor.suc ∘ k₁)) :=
    entailsCong (Protop.Proof.refl _) eq1 (andElim1 _ _)
  let h2 : _ ⊢ₜ ((compInc isPosDSL ∘ pArg) =ₜ (Mor.suc ∘ k₂)) :=
    entailsCong (Protop.Proof.refl _) eq2 (andElim2 _ _)
  eqCancelMono sucMono (eqTrans (eqSymm h1) h2)

def predDSL : posNat ⟶ Ob.nat := Mor.delay fun () =>
  the predRelDSL predRelEx predRelUniq

private def posLiftValid (n : Nat) : Valid (isPosDSL ∘ Mor.numeral (n + 1)) :=
  let body : Pred (Ob.nat ×ₜ Ob.nat) := Mor.fst =ₜ (Mor.suc ∘ Mor.snd)
  let σ : Ob.top ⟶ Ob.nat := Mor.numeral (n + 1)
  let m : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair σ (Mor.numeral n)
  let hFst : (Mor.fst ∘ m) ≅ σ := Protop.Proof.pair1 σ (Mor.numeral n)
  let hSnd : (Mor.suc ∘ (Mor.snd ∘ m)) ≅ σ :=
    Protop.Internal.Proof.compCongR Mor.suc (Protop.Proof.pair2 σ (Mor.numeral n))
  let subEq : (body ∘ m) ≅ (σ =ₜ σ) :=
    eqSubstMap m Mor.fst (Mor.suc ∘ Mor.snd) ⟫
    eqCongTerm hFst (Protop.Proof.ass Mor.suc Mor.snd m ⟫ hSnd)
  existsIntroValidAt σ (Mor.numeral n) (validCong (Protop.Proof.sym subEq) (eqRefl σ))

def posLift (n : Nat) : Ob.top ⟶ posNat :=
  compLift isPosDSL (Mor.numeral (n + 1)) (posLiftValid n)

def predDSLPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  predDSL ∘ posLift n

def predDSLPtEq (n : Nat) : predDSLPt n ≅ Mor.numeral n :=
  let hSpec := validSubst (posLift n) (theSpec predRelDSL predRelEx predRelUniq)
  let hPair : Valid ((compInc isPosDSL ∘ posLift n) =ₜ (Mor.suc ∘ predDSLPt n)) :=
    validCong
      (Protop.Proof.ass predRelDSL (Mor.pair Mor.id predDSL) (posLift n) ⟫
       Protop.Internal.Proof.compCongR predRelDSL
         (Protop.Proof.pairComp Mor.id predDSL (posLift n) ⟫
          Protop.Proof.pairCong (Protop.Proof.leftId (posLift n)) (Protop.Proof.refl (predDSLPt n))) ⟫
       eqSubstMap (Mor.pair (posLift n) (predDSLPt n)) (compInc isPosDSL ∘ Mor.fst) (Mor.suc ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass (compInc isPosDSL) Mor.fst (Mor.pair (posLift n) (predDSLPt n)) ⟫
          Protop.Internal.Proof.compCongR (compInc isPosDSL) (Protop.Proof.pair1 _ _))
         (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair (posLift n) (predDSLPt n)) ⟫
          Protop.Internal.Proof.compCongR Mor.suc (Protop.Proof.pair2 _ _)))
      hSpec
  let hSuc : (Mor.suc ∘ predDSLPt n) ≅ (Mor.suc ∘ Mor.numeral n) :=
    Protop.Proof.sym (proofOfEq hPair) ⟫
    compLiftComm isPosDSL (Mor.numeral (n + 1)) (posLiftValid n)
  Protop.Proof.toMonic sucMono hSuc

-- ============================================================
-- 2. Arithmetic equational proofs + Binary Coproducts + Bool
-- ============================================================

def addPtNumeralEq : (m n : Nat) → addPt m n ≅ Mor.numeral (m + n)
  | 0, n =>
    let zCurry := Mor.curry (Mor.snd (X := Ob.top) (Y := Ob.nat))
    let pZero : (addCurried ∘ Mor.zero) ≅ zCurry :=
      Protop.Proof.recZ zCurry (Mor.curry (Mor.suc ∘ Mor.eval))
    let pFst : ((addCurried ∘ Mor.fst) ∘ Mor.pair Mor.zero (Mor.numeral n)) ≅ zCurry :=
      Protop.Proof.ass addCurried Mor.fst (Mor.pair Mor.zero (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR addCurried (Protop.Proof.pair1 Mor.zero (Mor.numeral n)) ⟫
      pZero
    let pPair : (Mor.pair (addCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair Mor.zero (Mor.numeral n)) ≅
        Mor.pair (Mor.curry Mor.snd ∘ Mor.id) (Mor.numeral n) :=
      Protop.Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair Mor.zero (Mor.numeral n)) ⟫
      Protop.Proof.pairCong (pFst ⟫ Protop.Proof.sym (Protop.Proof.rightId zCurry))
        (Protop.Proof.pair2 Mor.zero (Mor.numeral n))
    let hRes : addPt 0 n ≅ Mor.numeral n :=
      Protop.Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair Mor.zero (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR Mor.eval pPair ⟫
      Protop.Proof.betaExp Mor.snd Mor.id (Mor.numeral n) ⟫
      Protop.Proof.pair2 Mor.id (Mor.numeral n)
    (congrArg (fun k => addPt 0 n ≅ Mor.numeral k) (Nat.zero_add n)).mpr hRes
  | m + 1, n =>
    let zCurry := Mor.curry (Mor.snd (X := Ob.top) (Y := Ob.nat))
    let sCurry := Mor.curry (Mor.suc ∘ Mor.eval)
    let pSuc : (addCurried ∘ Mor.numeral (m + 1)) ≅ (sCurry ∘ (addCurried ∘ Mor.numeral m)) :=
      Protop.Proof.sym (Protop.Proof.ass addCurried Mor.suc (Mor.numeral m)) ⟫
      Protop.Internal.Proof.compCongL (Protop.Proof.recS zCurry sCurry) (Mor.numeral m) ⟫
      Protop.Proof.ass sCurry addCurried (Mor.numeral m)
    let pFst : ((addCurried ∘ Mor.fst) ∘ Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ≅
        (sCurry ∘ (addCurried ∘ Mor.numeral m)) :=
      Protop.Proof.ass addCurried Mor.fst (Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR addCurried (Protop.Proof.pair1 (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      pSuc
    let pPair : (Mor.pair (addCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ≅
        Mor.pair (sCurry ∘ (addCurried ∘ Mor.numeral m)) (Mor.numeral n) :=
      Protop.Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      Protop.Proof.pairCong pFst (Protop.Proof.pair2 (Mor.numeral (m + 1)) (Mor.numeral n))
    let pEvalInner : (Mor.pair (addCurried ∘ Mor.numeral m) (Mor.numeral n)) ≅
        (Mor.pair (addCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair (Mor.numeral m) (Mor.numeral n)) :=
      Protop.Proof.pairCong
        (Protop.Internal.Proof.compCongR addCurried (Protop.Proof.sym (Protop.Proof.pair1 (Mor.numeral m) (Mor.numeral n))) ⟫
         Protop.Proof.sym (Protop.Proof.ass addCurried Mor.fst (Mor.pair (Mor.numeral m) (Mor.numeral n))))
        (Protop.Proof.sym (Protop.Proof.pair2 (Mor.numeral m) (Mor.numeral n))) ⟫
      Protop.Proof.sym (Protop.Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair (Mor.numeral m) (Mor.numeral n)))
    let hRes : addPt (m + 1) n ≅ (Mor.suc ∘ Mor.numeral (m + n)) :=
      Protop.Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR Mor.eval pPair ⟫
      Protop.Proof.betaExp (Mor.suc ∘ Mor.eval) (addCurried ∘ Mor.numeral m) (Mor.numeral n) ⟫
      Protop.Proof.ass Mor.suc Mor.eval (Mor.pair (addCurried ∘ Mor.numeral m) (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR Mor.suc
        (Protop.Internal.Proof.compCongR Mor.eval pEvalInner ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair (Mor.numeral m) (Mor.numeral n))) ⟫
         addPtNumeralEq m n)
    (congrArg (fun k => addPt (m + 1) n ≅ Mor.numeral k) (Nat.succ_add m n)).mpr hRes

def mulPtNumeralEq : (m n : Nat) → mulPt m n ≅ Mor.numeral (m * n)
  | 0, n =>
    let zCurry := Mor.curry (Mor.zero ∘ (Mor.fst : (Ob.top ×ₜ Ob.nat) ⟶ Ob.top))
    let sCurry := Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd)
    let pFst : ((mulCurried ∘ Mor.fst) ∘ Mor.pair Mor.zero (Mor.numeral n)) ≅ (zCurry ∘ Mor.id) :=
      Protop.Proof.ass mulCurried Mor.fst (Mor.pair Mor.zero (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR mulCurried (Protop.Proof.pair1 Mor.zero (Mor.numeral n)) ⟫
      Protop.Proof.recZ zCurry sCurry ⟫
      Protop.Proof.sym (Protop.Proof.rightId zCurry)
    let pPair : (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair Mor.zero (Mor.numeral n)) ≅
        Mor.pair (zCurry ∘ Mor.id) (Mor.numeral n) :=
      Protop.Proof.pairComp (mulCurried ∘ Mor.fst) Mor.snd (Mor.pair Mor.zero (Mor.numeral n)) ⟫
      Protop.Proof.pairCong pFst (Protop.Proof.pair2 Mor.zero (Mor.numeral n))
    let hRes : mulPt 0 n ≅ Mor.zero :=
      Protop.Proof.ass Mor.eval (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd) (Mor.pair Mor.zero (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR Mor.eval pPair ⟫
      Protop.Proof.betaExp (Mor.zero ∘ (Mor.fst : (Ob.top ×ₜ Ob.nat) ⟶ Ob.top)) Mor.id (Mor.numeral n) ⟫
      Protop.Proof.ass Mor.zero Mor.fst (Mor.pair Mor.id (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR Mor.zero (Protop.Proof.term _ _) ⟫
      Protop.Proof.rightId Mor.zero
    (congrArg (fun k => mulPt 0 n ≅ Mor.numeral k) (Nat.zero_mul n)).mpr hRes
  | m + 1, n =>
    let zCurry := Mor.curry (Mor.zero ∘ (Mor.fst : (Ob.top ×ₜ Ob.nat) ⟶ Ob.top))
    let sCurry := Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd)
    let pSuc : (mulCurried ∘ Mor.numeral (m + 1)) ≅ (sCurry ∘ (mulCurried ∘ Mor.numeral m)) :=
      Protop.Proof.sym (Protop.Proof.ass mulCurried Mor.suc (Mor.numeral m)) ⟫
      Protop.Internal.Proof.compCongL (Protop.Proof.recS zCurry sCurry) (Mor.numeral m) ⟫
      Protop.Proof.ass sCurry mulCurried (Mor.numeral m)
    let pFst : ((mulCurried ∘ Mor.fst) ∘ Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ≅
        (sCurry ∘ (mulCurried ∘ Mor.numeral m)) :=
      Protop.Proof.ass mulCurried Mor.fst (Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR mulCurried (Protop.Proof.pair1 (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      pSuc
    let pPair : (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ≅
        Mor.pair (sCurry ∘ (mulCurried ∘ Mor.numeral m)) (Mor.numeral n) :=
      Protop.Proof.pairComp (mulCurried ∘ Mor.fst) Mor.snd (Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      Protop.Proof.pairCong pFst (Protop.Proof.pair2 (Mor.numeral (m + 1)) (Mor.numeral n))
    let pEvalInner : (Mor.pair (mulCurried ∘ Mor.numeral m) (Mor.numeral n)) ≅
        (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair (Mor.numeral m) (Mor.numeral n)) :=
      Protop.Proof.pairCong
        (Protop.Internal.Proof.compCongR mulCurried (Protop.Proof.sym (Protop.Proof.pair1 (Mor.numeral m) (Mor.numeral n))) ⟫
         Protop.Proof.sym (Protop.Proof.ass mulCurried Mor.fst (Mor.pair (Mor.numeral m) (Mor.numeral n))))
        (Protop.Proof.sym (Protop.Proof.pair2 (Mor.numeral m) (Mor.numeral n))) ⟫
      Protop.Proof.sym (Protop.Proof.pairComp (mulCurried ∘ Mor.fst) Mor.snd (Mor.pair (Mor.numeral m) (Mor.numeral n)))
    let pAddPair : (Mor.pair Mor.eval Mor.snd ∘ Mor.pair (mulCurried ∘ Mor.numeral m) (Mor.numeral n)) ≅
        Mor.pair (Mor.numeral (m * n)) (Mor.numeral n) :=
      Protop.Proof.pairComp Mor.eval Mor.snd (Mor.pair (mulCurried ∘ Mor.numeral m) (Mor.numeral n)) ⟫
      Protop.Proof.pairCong
        (Protop.Internal.Proof.compCongR Mor.eval pEvalInner ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.eval (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd) (Mor.pair (Mor.numeral m) (Mor.numeral n))) ⟫
         mulPtNumeralEq m n)
        (Protop.Proof.pair2 (mulCurried ∘ Mor.numeral m) (Mor.numeral n))
    let hRes : mulPt (m + 1) n ≅ Mor.numeral (m * n + n) :=
      Protop.Proof.ass Mor.eval (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd) (Mor.pair (Mor.numeral (m + 1)) (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR Mor.eval pPair ⟫
      Protop.Proof.betaExp (add ∘ Mor.pair Mor.eval Mor.snd) (mulCurried ∘ Mor.numeral m) (Mor.numeral n) ⟫
      Protop.Proof.ass add (Mor.pair Mor.eval Mor.snd) (Mor.pair (mulCurried ∘ Mor.numeral m) (Mor.numeral n)) ⟫
      Protop.Internal.Proof.compCongR add pAddPair ⟫
      addPtNumeralEq (m * n) n
    (congrArg (fun k => mulPt (m + 1) n ≅ Mor.numeral k) (Nat.succ_mul m n)).mpr hRes

def addTen : Ob.nat ⟶ Ob.nat :=
  add ∘ Mor.pair (Mor.numeral 10 ∘ Mor.bang Ob.nat) Mor.id

def doubleNat : Ob.nat ⟶ Ob.nat :=
  mul ∘ Mor.pair (Mor.numeral 2 ∘ Mor.bang Ob.nat) Mor.id

def sumDispatch : (Ob.nat +ₜ Ob.nat) ⟶ Ob.nat := Mor.delay fun () =>
  copair addTen doubleNat

def sumLeftPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  sumDispatch ∘ inl ∘ Mor.numeral n

def sumLeftPtEq (n : Nat) : sumLeftPt n ≅ Mor.numeral (10 + n) :=
  let hCop : sumLeftPt n ≅ (addTen ∘ Mor.numeral n) :=
    Protop.Proof.sym (Protop.Proof.ass sumDispatch inl (Mor.numeral n)) ⟫
    Protop.Internal.Proof.compCongL (copair1 addTen doubleNat) (Mor.numeral n)
  let hAdd : (addTen ∘ Mor.numeral n) ≅ addPt 10 n :=
    Protop.Proof.ass add (Mor.pair (Mor.numeral 10 ∘ Mor.bang Ob.nat) Mor.id) (Mor.numeral n) ⟫
    Protop.Internal.Proof.compCongR add
      (Protop.Proof.pairComp (Mor.numeral 10 ∘ Mor.bang Ob.nat) Mor.id (Mor.numeral n) ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass (Mor.numeral 10) (Mor.bang Ob.nat) (Mor.numeral n) ⟫
          Protop.Internal.Proof.compCongR (Mor.numeral 10) (Protop.Proof.term _ _) ⟫
          Protop.Proof.rightId (Mor.numeral 10))
         (Protop.Proof.leftId (Mor.numeral n)))
  hCop ⟫ hAdd ⟫ addPtNumeralEq 10 n

def sumRightPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  sumDispatch ∘ inr ∘ Mor.numeral n

def sumRightPtEq (n : Nat) : sumRightPt n ≅ Mor.numeral (2 * n) :=
  let hCop : sumRightPt n ≅ (doubleNat ∘ Mor.numeral n) :=
    Protop.Proof.sym (Protop.Proof.ass sumDispatch inr (Mor.numeral n)) ⟫
    Protop.Internal.Proof.compCongL (copair2 addTen doubleNat) (Mor.numeral n)
  let hMul : (doubleNat ∘ Mor.numeral n) ≅ mulPt 2 n :=
    Protop.Proof.ass mul (Mor.pair (Mor.numeral 2 ∘ Mor.bang Ob.nat) Mor.id) (Mor.numeral n) ⟫
    Protop.Internal.Proof.compCongR mul
      (Protop.Proof.pairComp (Mor.numeral 2 ∘ Mor.bang Ob.nat) Mor.id (Mor.numeral n) ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass (Mor.numeral 2) (Mor.bang Ob.nat) (Mor.numeral n) ⟫
          Protop.Internal.Proof.compCongR (Mor.numeral 2) (Protop.Proof.term _ _) ⟫
          Protop.Proof.rightId (Mor.numeral 2))
         (Protop.Proof.leftId (Mor.numeral n)))
  hCop ⟫ hMul ⟫ mulPtNumeralEq 2 n

def boolTruePt : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  bcond (Mor.numeral 42) (Mor.numeral 7) ∘ btrue

def boolTruePtEq : boolTruePt ≅ Mor.numeral 42 := Protop.Proof.delay fun () =>
  copair1 (Mor.numeral 42) (Mor.numeral 7)

def boolFalsePt : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  bcond (Mor.numeral 42) (Mor.numeral 7) ∘ bfalse

def boolFalsePtEq : boolFalsePt ≅ Mor.numeral 7 := Protop.Proof.delay fun () =>
  copair2 (Mor.numeral 42) (Mor.numeral 7)

-- ============================================================
-- 3. Predecessor arithmetic + Quotient (X / ~) + Coequalizer + Pushout
-- ============================================================

def predRawZeroEqZero : (predRaw ∘ Mor.zero) ≅ Mor.zero := Protop.Proof.delay fun () =>
  Protop.Proof.ass Mor.fst predPair Mor.zero ⟫
  Protop.Internal.Proof.compCongR Mor.fst (Protop.Proof.recZ (Mor.pair Mor.zero Mor.zero) stepPred) ⟫
  Protop.Proof.pair1 Mor.zero Mor.zero

def predRawNumeralEq : (n : Nat) → (predRaw ∘ Mor.numeral n) ≅ Mor.numeral (Nat.pred n)
  | 0 => predRawZeroEqZero
  | k + 1 =>
    Protop.Proof.sym (Protop.Proof.ass predRaw Mor.suc (Mor.numeral k)) ⟫
    Protop.Internal.Proof.compCongL predRawSuc (Mor.numeral k) ⟫
    Protop.Proof.leftId (Mor.numeral k)

def predRawZeroEqOne : (predRaw ∘ Mor.zero) ≅ (predRaw ∘ Mor.numeral 1) := Protop.Proof.delay fun () =>
  predRawZeroEqZero ⟫ Protop.Proof.sym (predRawNumeralEq 1)

def predKernelRel : Pred (Ob.nat ×ₜ Ob.nat) :=
  mb[ a : Ob.nat, b : Ob.nat ⊢ $(predRaw)(a) = $(predRaw)(b) ]

def predKernelEquiv : EquivRel Ob.nat where
  rel := predKernelRel
  refl := Protop.Proof.delay fun () =>
    validCong
      (Protop.Proof.sym
        (eqSubstMap (diag Ob.nat) (predRaw ∘ Mor.fst) (predRaw ∘ Mor.snd) ⟫
         eqCongTerm
           (Protop.Proof.ass predRaw Mor.fst (diag Ob.nat) ⟫
            Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair1 Mor.id Mor.id))
           (Protop.Proof.ass predRaw Mor.snd (diag Ob.nat) ⟫
            Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair2 Mor.id Mor.id))))
      (eqRefl (predRaw ∘ Mor.id))
  symm := Protop.Proof.delay fun () =>
    let σ := swap (X := Ob.nat) (Y := Ob.nat)
    let hSym := eqSymm (entailsRefl predKernelRel)
    entailsCong (Protop.Proof.refl predKernelRel)
      (Protop.Proof.sym
        (eqSubstMap σ (predRaw ∘ Mor.fst) (predRaw ∘ Mor.snd) ⟫
         eqCongTerm
           (Protop.Proof.ass predRaw Mor.fst σ ⟫ Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair1 Mor.snd Mor.fst))
           (Protop.Proof.ass predRaw Mor.snd σ ⟫ Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair2 Mor.snd Mor.fst))))
      hSym
  trans := Protop.Proof.delay fun () =>
    let Δ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
    let x : Δ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
    let y : Δ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let z : Δ ⟶ Ob.nat := Mor.snd
    let pullEq (a b : Δ ⟶ Ob.nat) :
        (predKernelRel ∘ Mor.pair a b) ≅ ((predRaw ∘ a) =ₜ (predRaw ∘ b)) :=
      eqSubstMap (Mor.pair a b) (predRaw ∘ Mor.fst) (predRaw ∘ Mor.snd) ⟫
      eqCongTerm
        (Protop.Proof.ass predRaw Mor.fst (Mor.pair a b) ⟫ Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair1 a b))
        (Protop.Proof.ass predRaw Mor.snd (Mor.pair a b) ⟫ Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair2 a b))
    let h1 : _ ⊢ₜ ((predRaw ∘ x) =ₜ (predRaw ∘ y)) :=
      entailsCong (Protop.Proof.refl _) (pullEq x y) (andElim1 _ _)
    let h2 : _ ⊢ₜ ((predRaw ∘ y) =ₜ (predRaw ∘ z)) :=
      entailsCong (Protop.Proof.refl _) (pullEq y z) (andElim2 _ _)
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (pullEq x z)) (eqTrans h1 h2)

def quotPred : quotOb predKernelEquiv ⟶ Ob.nat := Mor.delay fun () =>
  quotLift predKernelEquiv predRaw (entailsRefl predKernelRel)

def quotPredPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  quotPred ∘ quotProj predKernelEquiv ∘ Mor.numeral n

def quotPredPtEq (n : Nat) : quotPredPt n ≅ Mor.numeral (Nat.pred n) :=
  Protop.Proof.sym (Protop.Proof.ass quotPred (quotProj predKernelEquiv) (Mor.numeral n)) ⟫
  Protop.Internal.Proof.compCongL (quotBeta predKernelEquiv predRaw (entailsRefl predKernelRel)) (Mor.numeral n) ⟫
  predRawNumeralEq n

def quotZeroEqOne :
    (quotProj predKernelEquiv ∘ Mor.numeral 0) ≅ (quotProj predKernelEquiv ∘ Mor.numeral 1) := Protop.Proof.delay fun () =>
  let σ := Mor.pair (Mor.numeral 0) (Mor.numeral 1)
  let hRel : Valid (predKernelRel ∘ σ) :=
    validCong
      (Protop.Proof.sym
        (eqSubstMap σ (predRaw ∘ Mor.fst) (predRaw ∘ Mor.snd) ⟫
         eqCongTerm
           (Protop.Proof.ass predRaw Mor.fst σ ⟫ Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair1 _ _))
           (Protop.Proof.ass predRaw Mor.snd σ ⟫ Protop.Internal.Proof.compCongR predRaw (Protop.Proof.pair2 _ _))))
      (eqOfProof predRawZeroEqOne)
  let hProj := validOfEntails hRel (entailsSubst σ (quotSound predKernelEquiv))
  proofOfEq
    (validCong
      (eqSubstMap σ (quotProj predKernelEquiv ∘ Mor.fst) (quotProj predKernelEquiv ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass (quotProj predKernelEquiv) Mor.fst σ ⟫
          Protop.Internal.Proof.compCongR (quotProj predKernelEquiv) (Protop.Proof.pair1 _ _))
         (Protop.Proof.ass (quotProj predKernelEquiv) Mor.snd σ ⟫
          Protop.Internal.Proof.compCongR (quotProj predKernelEquiv) (Protop.Proof.pair2 _ _)))
      hProj)

def predCoeq : coeqOb Mor.zero (Mor.numeral 1) ⟶ Ob.nat := Mor.delay fun () =>
  coeqLift Mor.zero (Mor.numeral 1) predRaw predRawZeroEqOne

def predCoeqPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  predCoeq ∘ coeqProj Mor.zero (Mor.numeral 1) ∘ Mor.numeral n

def predCoeqPtEq (n : Nat) : predCoeqPt n ≅ Mor.numeral (Nat.pred n) :=
  Protop.Proof.sym (Protop.Proof.ass predCoeq (coeqProj Mor.zero (Mor.numeral 1)) (Mor.numeral n)) ⟫
  Protop.Internal.Proof.compCongL (coeqBeta Mor.zero (Mor.numeral 1) predRaw predRawZeroEqOne) (Mor.numeral n) ⟫
  predRawNumeralEq n

def wedgeCompat : (Mor.id (X := Ob.nat) ∘ Mor.zero) ≅ (predRaw ∘ Mor.zero) := Protop.Proof.delay fun () =>
  Protop.Proof.leftId Mor.zero ⟫ Protop.Proof.sym predRawZeroEqZero

def wedgeLift : pushoutOb Mor.zero Mor.zero ⟶ Ob.nat := Mor.delay fun () =>
  pushoutLift Mor.zero Mor.zero Mor.id predRaw wedgeCompat

def wedgeLeftPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  wedgeLift ∘ pushoutInl Mor.zero Mor.zero ∘ Mor.numeral n

def wedgeLeftPtEq (n : Nat) : wedgeLeftPt n ≅ Mor.numeral n :=
  Protop.Proof.sym (Protop.Proof.ass wedgeLift (pushoutInl Mor.zero Mor.zero) (Mor.numeral n)) ⟫
  Protop.Internal.Proof.compCongL (pushoutBeta1 Mor.zero Mor.zero Mor.id predRaw wedgeCompat) (Mor.numeral n) ⟫
  Protop.Proof.leftId (Mor.numeral n)

def wedgeRightPt (n : Nat) : Ob.top ⟶ Ob.nat :=
  wedgeLift ∘ pushoutInr Mor.zero Mor.zero ∘ Mor.numeral n

def wedgeRightPtEq (n : Nat) : wedgeRightPt n ≅ Mor.numeral (Nat.pred n) :=
  Protop.Proof.sym (Protop.Proof.ass wedgeLift (pushoutInr Mor.zero Mor.zero) (Mor.numeral n)) ⟫
  Protop.Internal.Proof.compCongL (pushoutBeta2 Mor.zero Mor.zero Mor.id predRaw wedgeCompat) (Mor.numeral n) ⟫
  predRawNumeralEq n

-- ============================================================
-- 4. Static closedness checks (O(1) structural invariant)
-- ============================================================

theorem predDSL_isClosed : (compileMor predDSL).isClosed = true :=
  compileMor_isClosed _

theorem predDSLPt_41_isClosed : (compileMor (predDSLPt 41)).isClosed = true :=
  compileMor_isClosed _

theorem sumDispatch_isClosed : (compileMor sumDispatch).isClosed = true :=
  compileMor_isClosed _

theorem boolTruePt_isClosed : (compileMor boolTruePt).isClosed = true :=
  compileMor_isClosed _

theorem boolFalsePt_isClosed : (compileMor boolFalsePt).isClosed = true :=
  compileMor_isClosed _

theorem absurd_nat_isClosed : (compileMor (absurd Ob.nat)).isClosed = true :=
  compileMor_isClosed _

theorem emptyInitial_zero_isClosed :
    (compileProof (emptyInitial (Mor.zero ∘ Mor.bang emptyOb))).isClosed = true :=
  compileProof_isClosed _

theorem quotPred_isClosed : (compileMor quotPred).isClosed = true :=
  compileMor_isClosed _

theorem quotZeroEqOne_isClosed : (compileProof quotZeroEqOne).isClosed = true :=
  compileProof_isClosed _

theorem predCoeq_isClosed : (compileMor predCoeq).isClosed = true :=
  compileMor_isClosed _

theorem wedgeLift_isClosed : (compileMor wedgeLift).isClosed = true :=
  compileMor_isClosed _

-- ============================================================
-- 5. Adequacy and Eff soundness corollaries
-- ============================================================

theorem adequacy_of_proof_numeral {pt : Ob.top ⟶ Ob.nat} {n : Nat}
    (p : pt ≅ Mor.numeral n) :
    (∃ fuel, evalNat fuel pt = .ok n) ∧
      ∀ m fuel', evalNat fuel' pt = .ok m → m = n := by
  rcases Protop.Eff.adequacy_nat pt with ⟨fuel, hfuel⟩
  have hsem : Protop.Eff.semMor pt.raw .top .nat () =
      Protop.Eff.semMor (Mor.numeral n).raw .top .nat () :=
    Protop.Eff.proof_sound_nat p (x₁ := ()) (x₂ := ()) (e := .unit)
      (by change Protop.Eff.semOb .top () () .unit; simp)
  simp only [Protop.Eff.semMor_numeral] at hsem
  rw [hsem] at hfuel
  refine ⟨⟨fuel, hfuel⟩, fun m fuel' hfuel' => ?_⟩
  exact Protop.Eff.eval_eq_of_proof (Protop.Proof.refl pt) hfuel' hfuel

theorem adequacy_predDSLPt (n : Nat) :
    (∃ fuel, evalNat fuel (predDSLPt n) = .ok n) ∧
      ∀ m fuel', evalNat fuel' (predDSLPt n) = .ok m → m = n :=
  adequacy_of_proof_numeral (predDSLPtEq n)

theorem adequacy_boolTruePt :
    (∃ fuel, evalNat fuel boolTruePt = .ok 42) ∧
      ∀ m fuel', evalNat fuel' boolTruePt = .ok m → m = 42 :=
  adequacy_of_proof_numeral boolTruePtEq

theorem adequacy_boolFalsePt :
    (∃ fuel, evalNat fuel boolFalsePt = .ok 7) ∧
      ∀ m fuel', evalNat fuel' boolFalsePt = .ok m → m = 7 :=
  adequacy_of_proof_numeral boolFalsePtEq

theorem adequacy_sumLeftPt (n : Nat) :
    (∃ fuel, evalNat fuel (sumLeftPt n) = .ok (10 + n)) ∧
      ∀ m fuel', evalNat fuel' (sumLeftPt n) = .ok m → m = 10 + n :=
  adequacy_of_proof_numeral (sumLeftPtEq n)

theorem adequacy_sumRightPt (n : Nat) :
    (∃ fuel, evalNat fuel (sumRightPt n) = .ok (2 * n)) ∧
      ∀ m fuel', evalNat fuel' (sumRightPt n) = .ok m → m = 2 * n :=
  adequacy_of_proof_numeral (sumRightPtEq n)

theorem adequacy_quotPredPt (n : Nat) :
    (∃ fuel, evalNat fuel (quotPredPt n) = .ok (Nat.pred n)) ∧
      ∀ m fuel', evalNat fuel' (quotPredPt n) = .ok m → m = Nat.pred n :=
  adequacy_of_proof_numeral (quotPredPtEq n)

theorem adequacy_predCoeqPt (n : Nat) :
    (∃ fuel, evalNat fuel (predCoeqPt n) = .ok (Nat.pred n)) ∧
      ∀ m fuel', evalNat fuel' (predCoeqPt n) = .ok m → m = Nat.pred n :=
  adequacy_of_proof_numeral (predCoeqPtEq n)

theorem adequacy_wedgeLeftPt (n : Nat) :
    (∃ fuel, evalNat fuel (wedgeLeftPt n) = .ok n) ∧
      ∀ m fuel', evalNat fuel' (wedgeLeftPt n) = .ok m → m = n :=
  adequacy_of_proof_numeral (wedgeLeftPtEq n)

theorem adequacy_wedgeRightPt (n : Nat) :
    (∃ fuel, evalNat fuel (wedgeRightPt n) = .ok (Nat.pred n)) ∧
      ∀ m fuel', evalNat fuel' (wedgeRightPt n) = .ok m → m = Nat.pred n :=
  adequacy_of_proof_numeral (wedgeRightPtEq n)

end Protop.Internal.Examples
