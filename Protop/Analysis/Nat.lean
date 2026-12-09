import Protop.NatArith
import Protop.Purity
import Protop.Internal.Core
import Protop.Internal.Logic
import Protop.Internal.DSL
import Protop.Internal.Colimits

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop Protop.Internal Protop.Internal.DSL

-- ============================================================
-- 1. Context-polymorphic natural number wrappers & substitutions
-- ============================================================

def natZeroT {Γ : Ob} : Γ ⟶ Ob.nat :=
  Mor.zero ∘ Mor.bang Γ

def natSucT {Γ : Ob} (a : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  Mor.suc ∘ a

def natNumT {Γ : Ob} (n : Nat) : Γ ⟶ Ob.nat :=
  Mor.numeral n ∘ Mor.bang Γ

def natAddT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  add ∘ Mor.pair a b

def natMulT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  mul ∘ Mor.pair a b

def natPredT {Γ : Ob} (a : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  predRaw ∘ a

def natMonusT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  monus ∘ Mor.pair a b

def natCondT {Γ : Ob} (c t e : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  condNat ∘ Mor.pair c (Mor.pair t e)

def natEqBoolT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  eqBoolNat ∘ Mor.pair a b

def natDivT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natDiv ∘ Mor.pair a b

def natModT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natMod ∘ Mor.pair a b

def natDivModSuccT {Γ : Ob} (a d' : Γ ⟶ Ob.nat) : Γ ⟶ (Ob.nat ×ₜ Ob.nat) :=
  divModSucc ∘ Mor.pair a d'

def natSqrtT {Γ : Ob} (a : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  isqrt ∘ a

def natPow2T {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  pow2 ∘ n

scoped infixl:65 " +ₙ " => natAddT
scoped infixl:70 " *ₙ " => natMulT
scoped infixl:65 " -ₙ " => natMonusT

theorem natZeroT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (natZeroT (Γ := Γ)).isPure = Bool.true := by prove_pure

theorem natSucT_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (natSucT a).isPure = Bool.true := by prove_pure

theorem natNumT_isPure {Γ : Ob} (n : Nat) (hΓ : Γ.isPure = Bool.true) :
    (natNumT (Γ := Γ) n).isPure = Bool.true := by prove_pure

theorem natAddT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a +ₙ b).isPure = Bool.true := by prove_pure

theorem natMulT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a *ₙ b).isPure = Bool.true := by prove_pure

theorem natPredT_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (natPredT a).isPure = Bool.true := by prove_pure

theorem natMonusT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a -ₙ b).isPure = Bool.true := by prove_pure

theorem natCondT_isPure {Γ : Ob} {c t e : Γ ⟶ Ob.nat}
    (hc : c.isPure = Bool.true) (ht : t.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (natCondT c t e).isPure = Bool.true := by prove_pure

theorem natEqBoolT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natEqBoolT a b).isPure = Bool.true := by prove_pure

theorem natDivT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natDivT a b).isPure = Bool.true := by prove_pure

theorem natModT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natModT a b).isPure = Bool.true := by prove_pure

theorem natDivModSuccT_isPure {Γ : Ob} {a d' : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (natDivModSuccT a d').isPure = Bool.true := by prove_pure

theorem natSqrtT_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (natSqrtT a).isPure = Bool.true := by prove_pure

theorem natPow2T_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (natPow2T n).isPure = Bool.true := by prove_pure

def binComp {Δ Γ A B C : Ob} (op : (A ×ₜ B) ⟶ C) (σ : Δ ⟶ Γ) (a : Γ ⟶ A) (b : Γ ⟶ B) :
    ((op ∘ Mor.pair a b) ∘ σ) ≅ (op ∘ Mor.pair (a ∘ σ) (b ∘ σ)) :=
  Protop.Proof.ass op (Mor.pair a b) σ ⟫ Proof.compCongR op (Protop.Proof.pairComp a b σ)

def binCong {Γ A B C : Ob} (op : (A ×ₜ B) ⟶ C) {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B}
    (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (op ∘ Mor.pair a₁ b₁) ≅ (op ∘ Mor.pair a₂ b₂) :=
  Proof.compCongR op (Protop.Proof.pairCong ha hb)

theorem binComp_isPure {Δ Γ A B C : Ob} {op : (A ×ₜ B) ⟶ C} {σ : Δ ⟶ Γ}
    {a : Γ ⟶ A} {b : Γ ⟶ B}
    (hop : op.isPure = Bool.true) (hσ : σ.isPure = Bool.true)
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (binComp op σ a b).isPure = Bool.true := by prove_pure

theorem binCong_isPure {Γ A B C : Ob} {op : (A ×ₜ B) ⟶ C}
    {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B}
    (hop : op.isPure = Bool.true) (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂)
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (binCong op ha hb).isPure = Bool.true := by prove_pure

def eqPairIntro {Γ A B : Ob} {θ : Pred Γ}
    {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (hb : θ ⊢ₜ (b₁ =ₜ b₂)) :
    θ ⊢ₜ (Mor.pair a₁ b₁ =ₜ Mor.pair a₂ b₂) :=
  let i := compInc θ
  let p : (Mor.pair a₁ b₁ ∘ i) ≅ (Mor.pair a₂ b₂ ∘ i) :=
    Protop.Proof.pairComp a₁ b₁ i ⟫
    Protop.Proof.pairCong (eqElim ha) (eqElim hb) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp a₂ b₂ i)
  validCong
    (Protop.Proof.sym (eqSubstMap i (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)))
    (eqOfProof p)

def eqBinCong {Γ A B C : Ob} {θ : Pred Γ} (op : (A ×ₜ B) ⟶ C)
    {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (hb : θ ⊢ₜ (b₁ =ₜ b₂)) :
    θ ⊢ₜ ((op ∘ Mor.pair a₁ b₁) =ₜ (op ∘ Mor.pair a₂ b₂)) :=
  eqCong op (eqPairIntro ha hb)

def validOfTt {Γ : Ob} {φ : Pred Γ} (h : (tt (Γ := Γ)) ⊢ₜ φ) : Valid φ :=
  let sec := compLift (tt (Γ := Γ)) Mor.id (Protop.Proof.rightId (tt (Γ := Γ)))
  let comm : (compInc (tt (Γ := Γ)) ∘ sec) ≅ Mor.id :=
    compLiftComm (tt (Γ := Γ)) Mor.id (Protop.Proof.rightId (tt (Γ := Γ)))
  Protop.Proof.sym (Protop.Proof.rightId φ) ⟫
  Proof.compCongR φ (Protop.Proof.sym comm) ⟫
  Protop.Proof.sym (Protop.Proof.ass φ (compInc (tt (Γ := Γ))) sec) ⟫
  Proof.compCongL h sec ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp (tt (Γ := Γ)))) sec ⟫
  Proof.compCongR Mor.true (Proof.bangComp sec)

def proofOfTtEq {Γ X : Ob} {t u : Γ ⟶ X}
    (h : (tt (Γ := Γ)) ⊢ₜ (t =ₜ u)) : t ≅ u :=
  proofOfEq (validOfTt h)

theorem eqPairIntro_isPure {Γ A B : Ob} {θ : Pred Γ}
    {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B}
    {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {hb : θ ⊢ₜ (b₁ =ₜ b₂)}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (eqPairIntro ha hb).isPure = Bool.true := by prove_pure

theorem eqBinCong_isPure {Γ A B C : Ob} {θ : Pred Γ} {op : (A ×ₜ B) ⟶ C}
    {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B}
    {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {hb : θ ⊢ₜ (b₁ =ₜ b₂)}
    (hop : op.isPure = Bool.true)
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (eqBinCong op ha hb).isPure = Bool.true := by prove_pure

theorem validOfTt_isPure {Γ : Ob} {φ : Pred Γ} {h : (tt (Γ := Γ)) ⊢ₜ φ}
    (hh : h.isPure = Bool.true) :
    (validOfTt h).isPure = Bool.true := by prove_pure

theorem proofOfTtEq_isPure {Γ X : Ob} {t u : Γ ⟶ X} {h : (tt (Γ := Γ)) ⊢ₜ (t =ₜ u)}
    (hh : h.isPure = Bool.true) :
    (proofOfTtEq h).isPure = Bool.true := by prove_pure

-- Note: clean substitution helpers on predicates for Nat terms
def natZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) :
    (natZeroT (Γ := Γ) ∘ σ) ≅ natZeroT :=
  Protop.Proof.ass Mor.zero (Mor.bang Γ) σ ⟫
  Proof.compCongR Mor.zero (Proof.bangComp σ)

def natNumSubst {Δ Γ : Ob} (n : Nat) (σ : Δ ⟶ Γ) :
    (natNumT (Γ := Γ) n ∘ σ) ≅ natNumT n :=
  Protop.Proof.ass (Mor.numeral n) (Mor.bang Γ) σ ⟫
  Proof.compCongR (Mor.numeral n) (Proof.bangComp σ)

theorem natZeroSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (natZeroSubst σ).isPure = Bool.true := by prove_pure

theorem natNumSubst_isPure {Δ Γ : Ob} (n : Nat) {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (natNumSubst n σ).isPure = Bool.true := by prove_pure

-- ============================================================
-- 2. NNO Induction and Case Split
-- ============================================================

def natIndClosed {P : Pred Ob.nat}
    (h0 : Valid (P ∘ Mor.zero))
    (hS : P ⊢ₜ (P ∘ Mor.suc)) : Valid P :=
  let i := compInc P
  let z : Ob.top ⟶ Comp P := compLift P Mor.zero h0
  let hs' : Valid (P ∘ (Mor.suc ∘ i)) :=
    Protop.Proof.sym (Protop.Proof.ass P Mor.suc i) ⟫ hS
  let s : Comp P ⟶ Comp P := compLift P (Mor.suc ∘ i) hs'
  let sec : Ob.nat ⟶ Comp P := Mor.natRec z s
  let f : Ob.nat ⟶ Ob.nat := i ∘ sec
  let hZ : (f ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.ass i sec Mor.zero ⟫
    Proof.compCongR i (Protop.Proof.recZ z s) ⟫
    compLiftComm P Mor.zero h0
  let hSucc : (f ∘ Mor.suc) ≅ (Mor.suc ∘ f) :=
    Protop.Proof.ass i sec Mor.suc ⟫
    Proof.compCongR i (Protop.Proof.recS z s) ⟫
    Protop.Proof.sym (Protop.Proof.ass i s sec) ⟫
    Proof.compCongL (compLiftComm P (Mor.suc ∘ i) hs') sec ⟫
    Protop.Proof.ass Mor.suc i sec
  let hIdZ : (Mor.id (X := Ob.nat) ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.leftId Mor.zero
  let hIdS : (Mor.id (X := Ob.nat) ∘ Mor.suc) ≅ (Mor.suc ∘ Mor.id) :=
    Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)
  let eqId : f ≅ Mor.id :=
    Protop.Proof.recUnique Mor.zero Mor.suc f hZ hSucc ⟫
    Protop.Proof.sym (Protop.Proof.recUnique Mor.zero Mor.suc Mor.id hIdZ hIdS)
  Protop.Proof.sym (Protop.Proof.rightId P) ⟫
  Proof.compCongR P (Protop.Proof.sym eqId) ⟫
  Protop.Proof.sym (Protop.Proof.ass P i sec) ⟫
  Proof.compCongL (compIncValid P) sec ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp P)) sec ⟫
  Proof.compCongR Mor.true (Proof.bangComp sec)

theorem natIndClosed_isPure {P : Pred Ob.nat}
    {h0 : Valid (P ∘ Mor.zero)} {hS : P ⊢ₜ (P ∘ Mor.suc)}
    (hh0 : h0.isPure = Bool.true) (hhS : hS.isPure = Bool.true) :
    (natIndClosed h0 hS).isPure = Bool.true := by prove_pure

def natIndValid {Γ : Ob} {φ : Pred (Γ ×ₜ Ob.nat)}
    (hz : Valid (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))))
    (hs : φ ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))) : Valid φ :=
  let P : Pred Ob.nat := forallₜ (Γ := Ob.nat) (X := Γ) (φ ∘ swap)
  let eqZero :
      ((φ ∘ swap) ∘ (Mor.zero ×ₘ Mor.id (X := Γ))) ≅
        ((φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) ∘ Mor.snd) :=
    Protop.Proof.ass φ swap (Mor.zero ×ₘ Mor.id) ⟫
    Proof.compCongR φ
      (Proof.swapPair (Mor.zero ∘ Mor.fst) (Mor.id ∘ Mor.snd) ⟫
       Protop.Proof.pairCong
         (Protop.Proof.refl (Mor.id ∘ Mor.snd))
         (Proof.compCongR Mor.zero
            (Protop.Proof.term (Mor.fst : (Ob.top ×ₜ Γ) ⟶ Ob.top) (Mor.bang (Ob.top ×ₜ Γ)) ⟫
             Protop.Proof.sym (Proof.bangComp Mor.snd)) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.zero (Mor.bang Γ) Mor.snd)) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp Mor.id natZeroT Mor.snd)) ⟫
    Protop.Proof.sym (Protop.Proof.ass φ (Mor.pair Mor.id natZeroT) Mor.snd)
  let h0 : Valid (P ∘ Mor.zero) :=
    validCong (Protop.Proof.sym (forallSubst Mor.zero (φ ∘ swap)))
      (forallIntroValid (validCong (Protop.Proof.sym eqZero) (validSubst Mor.snd hz)))
  let i := compInc P
  let π₁ : (Comp P ×ₜ Γ) ⟶ Comp P := Mor.fst
  let π₂ : (Comp P ×ₜ Γ) ⟶ Γ := Mor.snd
  let m : (Comp P ×ₜ Γ) ⟶ (Γ ×ₜ Ob.nat) := Mor.pair π₂ (i ∘ π₁)
  let hSub : Valid (P ∘ i) := compIncValid P
  let hSub1 : Valid (P ∘ (i ∘ π₁)) :=
    validCong (Protop.Proof.ass P i π₁) (validSubst π₁ hSub)
  let hInst : Valid (((φ ∘ swap) ∘ ((i ∘ π₁) ×ₘ Mor.id)) ∘ Mor.pair Mor.id π₂) :=
    forallElimValid (validCong (forallSubst (i ∘ π₁) (φ ∘ swap)) hSub1) π₂
  let mEq : (swap ∘ (((i ∘ π₁) ×ₘ Mor.id (X := Γ)) ∘ Mor.pair Mor.id π₂)) ≅ m :=
    Proof.compCongR swap
      (Proof.prodMapPair (i ∘ π₁) Mor.id Mor.id π₂ ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId (i ∘ π₁)) (Protop.Proof.leftId π₂)) ⟫
    Proof.swapPair (i ∘ π₁) π₂
  let hm : Valid (φ ∘ m) :=
    validCong
      (Protop.Proof.ass (φ ∘ swap) ((i ∘ π₁) ×ₘ Mor.id) (Mor.pair Mor.id π₂) ⟫
       Protop.Proof.ass φ swap (((i ∘ π₁) ×ₘ Mor.id) ∘ Mor.pair Mor.id π₂) ⟫
       Proof.compCongR φ mEq)
      hInst
  let lft := compLift φ m hm
  let hStep : Valid ((φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) ∘ m) :=
    Proof.compCongR (φ ∘ (Mor.id ×ₘ Mor.suc)) (Protop.Proof.sym (compLiftComm φ m hm)) ⟫
    Protop.Proof.sym (Protop.Proof.ass (φ ∘ (Mor.id ×ₘ Mor.suc)) (compInc φ) lft) ⟫
    Proof.compCongL hs lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Comp φ)) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  let mSucEq : ((φ ∘ swap) ∘ ((Mor.suc ∘ i) ×ₘ Mor.id)) ≅ ((φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) ∘ m) :=
    Protop.Proof.ass φ swap ((Mor.suc ∘ i) ×ₘ Mor.id) ⟫
    Proof.compCongR φ
      (Proof.swapPair ((Mor.suc ∘ i) ∘ π₁) (Mor.id ∘ π₂) ⟫
       Protop.Proof.pairCong (Protop.Proof.leftId π₂) (Protop.Proof.ass Mor.suc i π₁) ⟫
       Protop.Proof.sym
         (Proof.prodMapPair Mor.id Mor.suc π₂ (i ∘ π₁) ⟫
          Protop.Proof.pairCong (Protop.Proof.leftId π₂) (Protop.Proof.refl _))) ⟫
    Protop.Proof.sym (Protop.Proof.ass φ (Mor.id ×ₘ Mor.suc) m)
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    validCong
      (Protop.Proof.sym (forallSubst (Mor.suc ∘ i) (φ ∘ swap)) ⟫
       Protop.Proof.sym (Protop.Proof.ass P Mor.suc i))
      (forallIntroValid (validCong (Protop.Proof.sym mSucEq) hStep))
  let hAll : Valid P := natIndClosed h0 hS
  let hFinal : Valid (((φ ∘ swap) ∘ (Mor.snd ×ₘ Mor.id)) ∘ Mor.pair Mor.id (Mor.fst : (Γ ×ₜ Ob.nat) ⟶ Γ)) :=
    forallElimValid
      (validCong (forallSubst (Mor.snd : (Γ ×ₜ Ob.nat) ⟶ Ob.nat) (φ ∘ swap)) (validSubst Mor.snd hAll))
      Mor.fst
  let eqFinal : (((φ ∘ swap) ∘ (Mor.snd ×ₘ Mor.id)) ∘ Mor.pair Mor.id (Mor.fst : (Γ ×ₜ Ob.nat) ⟶ Γ)) ≅ φ :=
    Protop.Proof.ass (φ ∘ swap) (Mor.snd ×ₘ Mor.id) (Mor.pair Mor.id Mor.fst) ⟫
    Protop.Proof.ass φ swap ((Mor.snd ×ₘ Mor.id) ∘ Mor.pair Mor.id Mor.fst) ⟫
    Proof.compCongR φ
      (Proof.compCongR swap
         (Proof.prodMapPair Mor.snd Mor.id Mor.id Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.rightId Mor.snd) (Protop.Proof.leftId Mor.fst)) ⟫
       Proof.swapPair Mor.snd Mor.fst ⟫
       Proof.pairEta) ⟫
    Protop.Proof.rightId φ
  validCong eqFinal hFinal

theorem natIndValid_isPure {Γ : Ob} {φ : Pred (Γ ×ₜ Ob.nat)}
    {hz : Valid (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ)))}
    {hs : φ ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))}
    (hhz : hz.isPure = Bool.true) (hhs : hs.isPure = Bool.true) :
    (natIndValid hz hs).isPure = Bool.true := by prove_pure

def natInd {Γ : Ob} {θ : Pred Γ} (φ : Pred (Γ ×ₜ Ob.nat))
    (hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))))
    (hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))) :
    (θ ∘ Mor.fst) ⊢ₜ φ :=
  let ψ : Pred (Γ ×ₜ Ob.nat) := (θ ∘ Mor.fst) ⇒ₜ φ
  let zeroPairEq : ((θ ∘ Mor.fst) ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) ≅ θ :=
    Protop.Proof.ass θ Mor.fst (Mor.pair Mor.id natZeroT) ⟫
    Proof.compCongR θ (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId θ
  let hZero : Valid (ψ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
    validCong
      (Protop.Proof.sym (impSubst (Mor.pair Mor.id natZeroT) (θ ∘ Mor.fst) φ ⟫
       impCong zeroPairEq (Protop.Proof.refl (φ ∘ Mor.pair Mor.id natZeroT))))
      (impIntroValid hz)
  let m := Mor.id (X := Γ) ×ₘ Mor.suc
  let hΘSub : ((θ ∘ Mor.fst) ∘ m) ≅ (θ ∘ Mor.fst) :=
    Protop.Proof.ass θ Mor.fst m ⟫
    Proof.compCongR θ (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
  let hStepBody : (ψ ∧ₜ (θ ∘ Mor.fst)) ⊢ₜ (φ ∘ m) :=
    let hφ : (ψ ∧ₜ (θ ∘ Mor.fst)) ⊢ₜ ((θ ∘ Mor.fst) ∧ₜ φ) :=
      andIntro (andElim2 _ _)
        (entailsTrans (andSymm ψ (θ ∘ Mor.fst)) (impElimMod (θ ∘ Mor.fst) φ))
    entailsTrans hφ hs
  let hStepImp : ψ ⊢ₜ ((θ ∘ Mor.fst) ⇒ₜ (φ ∘ m)) := impIntro hStepBody
  let hStep : ψ ⊢ₜ (ψ ∘ m) :=
    entailsCong (Protop.Proof.refl ψ)
      (Protop.Proof.sym (impSubst m (θ ∘ Mor.fst) φ ⟫ impCong hΘSub (Protop.Proof.refl (φ ∘ m))))
      hStepImp
  entailsOfImpValid (natIndValid hZero hStep)

theorem natInd_isPure {Γ : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ Ob.nat)}
    {hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ)))}
    {hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))}
    (hhz : hz.isPure = Bool.true) (hhs : hs.isPure = Bool.true) :
    (natInd φ hz hs).isPure = Bool.true := by prove_pure

def natIndAt {Γ : Ob} {θ : Pred Γ} (φ : Pred (Γ ×ₜ Ob.nat))
    (hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))))
    (hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)))
    (t : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (φ ∘ Mor.pair Mor.id t) :=
  let hAll := natInd φ hz hs
  let sub : ((θ ∘ Mor.fst) ∘ Mor.pair Mor.id t) ≅ θ :=
    Protop.Proof.ass θ Mor.fst (Mor.pair Mor.id t) ⟫
    Proof.compCongR θ (Protop.Proof.pair1 Mor.id t) ⟫
    Protop.Proof.rightId θ
  entailsCong sub (Protop.Proof.refl (φ ∘ Mor.pair Mor.id t))
    (entailsSubst (Mor.pair Mor.id t) hAll)

theorem natIndAt_isPure {Γ : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ Ob.nat)}
    {hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ)))}
    {hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))}
    {t : Γ ⟶ Ob.nat}
    (hhz : hz.isPure = Bool.true) (hhs : hs.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (natIndAt φ hz hs t).isPure = Bool.true := by prove_pure

-- Closed case-split lemma over `Ob.nat`: `∀ n : ℕ, n = 0 ∨ ∃ k : ℕ, n = suc k`
def natZeroOrSucInd :
    Valid ((Mor.id =ₜ natZeroT) ∨ₜ existsₜ (Mor.fst =ₜ natSucT Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let φ : Pred (Ob.top ×ₜ Ob.nat) :=
    (Mor.snd =ₜ natZeroT) ∨ₜ existsₜ ((Mor.snd ∘ Mor.fst) =ₜ natSucT Mor.snd)
  let body0 : Pred ((Ob.top ×ₜ Ob.nat) ×ₜ Ob.nat) :=
    (Mor.snd ∘ Mor.fst) =ₜ natSucT Mor.snd
  let hz : Valid (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Ob.top))) :=
    validCong
      (Protop.Proof.sym (orSubst (Mor.pair Mor.id natZeroT) (Mor.snd =ₜ natZeroT) (existsₜ body0)))
      (orIntro1Valid (ψ := existsₜ body0 ∘ Mor.pair Mor.id natZeroT)
        (validCong
          (Protop.Proof.sym
            (eqSubstMap (Mor.pair Mor.id natZeroT) Mor.snd natZeroT ⟫
             eqCongTerm (Protop.Proof.pair2 Mor.id natZeroT)
               (Protop.Proof.ass Mor.zero (Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.pair Mor.id natZeroT) ⟫
                Proof.compCongR Mor.zero (Proof.bangComp (Mor.pair Mor.id natZeroT)))))
          (eqRefl (natZeroT (Γ := Ob.top)))))
  let hS : φ ⊢ₜ (φ ∘ (Mor.id (X := Ob.top) ×ₘ Mor.suc)) :=
    let stepEq : (existsₜ body0 ∘ (Mor.id (X := Ob.top) ×ₘ Mor.suc)) ≅
        existsₜ (body0 ∘ ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id)) :=
      existsSubst (Mor.id ×ₘ Mor.suc) body0
    let witEq : ((body0 ∘ ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) ≅
        ((natSucT Mor.snd) =ₜ (natSucT Mor.snd)) :=
      Protop.Proof.ass body0 ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
      Proof.compCongR body0
        (Proof.prodMapPair (Mor.id ×ₘ Mor.suc) Mor.id Mor.id Mor.snd ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId (Mor.id ×ₘ Mor.suc)) (Protop.Proof.leftId Mor.snd)) ⟫
      eqSubstMap (Mor.pair (Mor.id ×ₘ Mor.suc) Mor.snd) (Mor.snd ∘ Mor.fst) (natSucT Mor.snd) ⟫
      eqCongTerm
        (Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.id ×ₘ Mor.suc) Mor.snd) ⟫
         Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.id ×ₘ Mor.suc) Mor.snd) ⟫
         Proof.sndProdMap Mor.id Mor.suc)
        (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair (Mor.id ×ₘ Mor.suc) Mor.snd) ⟫
         Proof.compCongR Mor.suc (Protop.Proof.pair2 (Mor.id ×ₘ Mor.suc) Mor.snd))
    let hExValid : Valid (existsₜ (body0 ∘ ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id))) :=
      existsIntroValid (Mor.snd : (Ob.top ×ₜ Ob.nat) ⟶ Ob.nat)
        (validCong (Protop.Proof.sym witEq) (eqRefl (natSucT Mor.snd)))
    let hSValid : Valid (existsₜ body0 ∘ (Mor.id ×ₘ Mor.suc)) :=
      validCong (Protop.Proof.sym stepEq) hExValid
    entailsOfValid φ
      (validCong
        (Protop.Proof.sym (orSubst (Mor.id ×ₘ Mor.suc) (Mor.snd =ₜ natZeroT) (existsₜ body0)))
        (orIntro2Valid (φ := (Mor.snd =ₜ natZeroT) ∘ (Mor.id ×ₘ Mor.suc)) hSValid))
  let hAll := natIndValid hz hS
  let m : Ob.nat ⟶ (Ob.top ×ₜ Ob.nat) := Mor.pair (Mor.bang Ob.nat) Mor.id
  let hSub := validSubst m hAll
  let eqOut : (φ ∘ m) ≅ ((Mor.id =ₜ natZeroT) ∨ₜ existsₜ (Mor.fst =ₜ natSucT Mor.snd)) :=
    orSubst m (Mor.snd =ₜ natZeroT) (existsₜ body0) ⟫
    orCong
      (eqSubstMap m Mor.snd natZeroT ⟫
       eqCongTerm (Protop.Proof.pair2 (Mor.bang Ob.nat) Mor.id)
         (Protop.Proof.ass Mor.zero (Mor.bang (Ob.top ×ₜ Ob.nat)) m ⟫
          Proof.compCongR Mor.zero (Proof.bangComp m)))
      (existsSubst m body0 ⟫
       existsCong
         (eqSubstMap (m ×ₘ Mor.id) (Mor.snd ∘ Mor.fst) (natSucT Mor.snd) ⟫
          eqCongTerm
            (Protop.Proof.ass Mor.snd Mor.fst (m ×ₘ Mor.id) ⟫
             Proof.compCongR Mor.snd (Proof.fstProdMap m Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass Mor.snd m Mor.fst) ⟫
             Proof.compCongL (Protop.Proof.pair2 (Mor.bang Ob.nat) Mor.id) Mor.fst ⟫
             Protop.Proof.leftId Mor.fst)
            (Protop.Proof.ass Mor.suc Mor.snd (m ×ₘ Mor.id) ⟫
             Proof.compCongR Mor.suc (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
  validCong eqOut hSub)
  (by
    dsimp only [natIndValid]
    exact validCong_extEq_of_h _ _ (validSubst_extEq _ _ (validCong_extEq_of_h _ _ (forallElimValid_extEq _ _))))

theorem natZeroOrSucInd_isPure : natZeroOrSucInd.isPure = Bool.true := by prove_pure

def natCaseAtInd {Γ : Ob} {θ ψ : Pred Γ} (t : Γ ⟶ Ob.nat)
    (h0 : (θ ∧ₜ (t =ₜ natZeroT)) ⊢ₜ ψ)
    (hS : ((θ ∘ Mor.fst) ∧ₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  let hDisj : θ ⊢ₜ ((t =ₜ natZeroT) ∨ₜ existsₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) :=
    let pSub := entailsOfValid θ (validSubst t natZeroOrSucInd)
    let body0 : Pred (Ob.nat ×ₜ Ob.nat) := Mor.fst =ₜ natSucT Mor.snd
    let eqD : (((Mor.id =ₜ natZeroT) ∨ₜ existsₜ body0) ∘ t) ≅
        ((t =ₜ natZeroT) ∨ₜ existsₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) :=
      orSubst t (Mor.id =ₜ natZeroT) (existsₜ body0) ⟫
      orCong
        (eqSubstMap t Mor.id natZeroT ⟫
         eqCongTerm (Protop.Proof.leftId t)
           (Protop.Proof.ass Mor.zero (Mor.bang Ob.nat) t ⟫ Proof.compCongR Mor.zero (Proof.bangComp t)))
        (existsSubst t body0 ⟫
         existsCong
           (eqSubstMap (t ×ₘ Mor.id) Mor.fst (natSucT Mor.snd) ⟫
            eqCongTerm (Proof.fstProdMap t Mor.id)
              (Protop.Proof.ass Mor.suc Mor.snd (t ×ₘ Mor.id) ⟫
               Proof.compCongR Mor.suc (Proof.sndProdMap t Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
    entailsCong (Protop.Proof.refl θ) eqD pSub
  orElimCtx hDisj h0 (existsElim hS)

theorem natCaseAtInd_isPure {Γ : Ob} {θ ψ : Pred Γ} {t : Γ ⟶ Ob.nat}
    {h0 : (θ ∧ₜ (t =ₜ natZeroT)) ⊢ₜ ψ}
    {hS : ((θ ∘ Mor.fst) ∧ₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)}
    (hh0 : h0.isPure = Bool.true) (hhS : hS.isPure = Bool.true) :
    (natCaseAtInd t h0 hS).isPure = Bool.true := by prove_pure

-- ============================================================
-- 3. One-step reduction isomorphisms for Protop/NatArith ops
-- ============================================================

def addZeroL_cong {Γ : Ob} (b : Γ ⟶ Ob.nat) :
    (natZeroT +ₙ b) ≅ b :=
  Protop.Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair natZeroT b) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair natZeroT b) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass addCurried Mor.fst (Mor.pair natZeroT b) ⟫
        Proof.compCongR addCurried (Protop.Proof.pair1 natZeroT b) ⟫
        Protop.Proof.sym (Protop.Proof.ass addCurried Mor.zero (Mor.bang Γ)) ⟫
        Proof.compCongL (Protop.Proof.recZ (Mor.curry Mor.snd) (Mor.curry (Mor.suc ∘ Mor.eval))) (Mor.bang Γ))
       (Protop.Proof.pair2 natZeroT b)) ⟫
  Protop.Proof.betaExp Mor.snd (Mor.bang Γ) b ⟫
  Protop.Proof.pair2 (Mor.bang Γ) b

def addSucL_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (natSucT a +ₙ b) ≅ natSucT (a +ₙ b) :=
  Protop.Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair (natSucT a) b) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair (natSucT a) b) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass addCurried Mor.fst (Mor.pair (natSucT a) b) ⟫
        Proof.compCongR addCurried (Protop.Proof.pair1 (natSucT a) b) ⟫
        Protop.Proof.sym (Protop.Proof.ass addCurried Mor.suc a) ⟫
        Proof.compCongL (Protop.Proof.recS (Mor.curry Mor.snd) (Mor.curry (Mor.suc ∘ Mor.eval))) a ⟫
        Protop.Proof.ass (Mor.curry (Mor.suc ∘ Mor.eval)) addCurried a)
       (Protop.Proof.pair2 (natSucT a) b)) ⟫
  Protop.Proof.betaExp (Mor.suc ∘ Mor.eval) (addCurried ∘ a) b ⟫
  Protop.Proof.ass Mor.suc Mor.eval (Mor.pair (addCurried ∘ a) b) ⟫
  Proof.compCongR Mor.suc
    (Proof.compCongR Mor.eval
       (Protop.Proof.pairCong
          (Proof.compCongR addCurried (Protop.Proof.sym (Protop.Proof.pair1 a b)) ⟫
           Protop.Proof.sym (Protop.Proof.ass addCurried Mor.fst (Mor.pair a b)))
          (Protop.Proof.sym (Protop.Proof.pair2 a b)) ⟫
        Protop.Proof.sym (Protop.Proof.pairComp (addCurried ∘ Mor.fst) Mor.snd (Mor.pair a b))) ⟫
     Protop.Proof.sym (Protop.Proof.ass Mor.eval (Mor.pair (addCurried ∘ Mor.fst) Mor.snd) (Mor.pair a b)))

def mulZeroL_cong {Γ : Ob} (b : Γ ⟶ Ob.nat) :
    (natZeroT *ₙ b) ≅ natZeroT :=
  Protop.Proof.ass Mor.eval (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd) (Mor.pair natZeroT b) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (mulCurried ∘ Mor.fst) Mor.snd (Mor.pair natZeroT b) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass mulCurried Mor.fst (Mor.pair natZeroT b) ⟫
        Proof.compCongR mulCurried (Protop.Proof.pair1 natZeroT b) ⟫
        Protop.Proof.sym (Protop.Proof.ass mulCurried Mor.zero (Mor.bang Γ)) ⟫
        Proof.compCongL
          (Protop.Proof.recZ (Mor.curry (Mor.zero ∘ Mor.fst))
            (Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd)))
          (Mor.bang Γ))
       (Protop.Proof.pair2 natZeroT b)) ⟫
  Protop.Proof.betaExp (Mor.zero ∘ Mor.fst) (Mor.bang Γ) b ⟫
  Protop.Proof.ass Mor.zero Mor.fst (Mor.pair (Mor.bang Γ) b) ⟫
  Proof.compCongR Mor.zero (Protop.Proof.pair1 (Mor.bang Γ) b)

def mulSucL_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (natSucT a *ₙ b) ≅ ((a *ₙ b) +ₙ b) :=
  let zMul := Mor.curry (Mor.zero ∘ Mor.fst)
  let sMul := Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd)
  let pairA : Mor.pair (mulCurried ∘ a) b ≅ (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair a b) :=
    Protop.Proof.pairCong
      (Proof.compCongR mulCurried (Protop.Proof.sym (Protop.Proof.pair1 a b)) ⟫
       Protop.Proof.sym (Protop.Proof.ass mulCurried Mor.fst (Mor.pair a b)))
      (Protop.Proof.sym (Protop.Proof.pair2 a b)) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp (mulCurried ∘ Mor.fst) Mor.snd (Mor.pair a b))
  Protop.Proof.ass Mor.eval (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd) (Mor.pair (natSucT a) b) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (mulCurried ∘ Mor.fst) Mor.snd (Mor.pair (natSucT a) b) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass mulCurried Mor.fst (Mor.pair (natSucT a) b) ⟫
        Proof.compCongR mulCurried (Protop.Proof.pair1 (natSucT a) b) ⟫
        Protop.Proof.sym (Protop.Proof.ass mulCurried Mor.suc a) ⟫
        Proof.compCongL (Protop.Proof.recS zMul sMul) a ⟫
        Protop.Proof.ass sMul mulCurried a)
       (Protop.Proof.pair2 (natSucT a) b)) ⟫
  Protop.Proof.betaExp (add ∘ Mor.pair Mor.eval Mor.snd) (mulCurried ∘ a) b ⟫
  Protop.Proof.ass add (Mor.pair Mor.eval Mor.snd) (Mor.pair (mulCurried ∘ a) b) ⟫
  Proof.compCongR add
    (Protop.Proof.pairComp Mor.eval Mor.snd (Mor.pair (mulCurried ∘ a) b) ⟫
     Protop.Proof.pairCong
       (Proof.compCongR Mor.eval pairA ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.eval (Mor.pair (mulCurried ∘ Mor.fst) Mor.snd) (Mor.pair a b)))
       (Protop.Proof.pair2 (mulCurried ∘ a) b))

def predZero_cong {Γ : Ob} :
    natPredT (natZeroT (Γ := Γ)) ≅ natZeroT :=
  Protop.Proof.ass Mor.fst predPair (Mor.zero ∘ Mor.bang Γ) ⟫
  Proof.compCongR Mor.fst
    (Protop.Proof.sym (Protop.Proof.ass predPair Mor.zero (Mor.bang Γ)) ⟫
     Proof.compCongL (Protop.Proof.recZ (Mor.pair Mor.zero Mor.zero) stepPred) (Mor.bang Γ)) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair Mor.zero Mor.zero) (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair1 Mor.zero Mor.zero) (Mor.bang Γ)

private def sndPredPairEq : (Mor.snd ∘ predPair) ≅ Mor.id :=
  let f := Mor.snd ∘ predPair
  let hz : (f ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.ass Mor.snd predPair Mor.zero ⟫
    Proof.compCongR Mor.snd (Protop.Proof.recZ (Mor.pair Mor.zero Mor.zero) stepPred) ⟫
    Protop.Proof.pair2 Mor.zero Mor.zero
  let hs : (f ∘ Mor.suc) ≅ (Mor.suc ∘ f) :=
    Protop.Proof.ass Mor.snd predPair Mor.suc ⟫
    Proof.compCongR Mor.snd (Protop.Proof.recS (Mor.pair Mor.zero Mor.zero) stepPred) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd stepPred predPair) ⟫
    Proof.compCongL (Protop.Proof.pair2 Mor.snd (Mor.suc ∘ Mor.snd)) predPair ⟫
    Protop.Proof.ass Mor.suc Mor.snd predPair
  let hIdZ : (Mor.id (X := Ob.nat) ∘ Mor.zero) ≅ Mor.zero := Protop.Proof.leftId Mor.zero
  let hIdS : (Mor.id (X := Ob.nat) ∘ Mor.suc) ≅ (Mor.suc ∘ Mor.id) :=
    Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)
  Protop.Proof.recUnique Mor.zero Mor.suc f hz hs ⟫
  Protop.Proof.sym (Protop.Proof.recUnique Mor.zero Mor.suc Mor.id hIdZ hIdS)

def predSuc_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    natPredT (natSucT a) ≅ a :=
  Protop.Proof.ass Mor.fst predPair (Mor.suc ∘ a) ⟫
  Proof.compCongR Mor.fst
    (Protop.Proof.sym (Protop.Proof.ass predPair Mor.suc a) ⟫
     Proof.compCongL (Protop.Proof.recS (Mor.pair Mor.zero Mor.zero) stepPred) a ⟫
     Protop.Proof.ass stepPred predPair a) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.fst stepPred (predPair ∘ a)) ⟫
  Proof.compCongL (Protop.Proof.pair1 Mor.snd (Mor.suc ∘ Mor.snd)) (predPair ∘ a) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd predPair a) ⟫
  Proof.compCongL sndPredPairEq a ⟫
  Protop.Proof.leftId a

def monusZeroR_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (a -ₙ natZeroT) ≅ a :=
  Protop.Proof.ass monusRev (Mor.pair Mor.snd Mor.fst) (Mor.pair a natZeroT) ⟫
  Proof.compCongR monusRev (Proof.swapPair a natZeroT) ⟫
  Protop.Proof.ass Mor.eval (Mor.pair (monusRevCurried ∘ Mor.fst) Mor.snd) (Mor.pair natZeroT a) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (monusRevCurried ∘ Mor.fst) Mor.snd (Mor.pair natZeroT a) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass monusRevCurried Mor.fst (Mor.pair natZeroT a) ⟫
        Proof.compCongR monusRevCurried (Protop.Proof.pair1 natZeroT a) ⟫
        Protop.Proof.sym (Protop.Proof.ass monusRevCurried Mor.zero (Mor.bang Γ)) ⟫
        Proof.compCongL (Protop.Proof.recZ (Mor.curry Mor.snd) (Mor.curry (predRaw ∘ Mor.eval))) (Mor.bang Γ))
       (Protop.Proof.pair2 natZeroT a)) ⟫
  Protop.Proof.betaExp Mor.snd (Mor.bang Γ) a ⟫
  Protop.Proof.pair2 (Mor.bang Γ) a

def monusSucR_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (a -ₙ natSucT b) ≅ natPredT (a -ₙ b) :=
  let zMon := Mor.curry Mor.snd
  let sMon := Mor.curry (predRaw ∘ Mor.eval)
  let pairBA : Mor.pair (monusRevCurried ∘ b) a ≅
      (Mor.pair (monusRevCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair b a) :=
    Protop.Proof.pairCong
      (Proof.compCongR monusRevCurried (Protop.Proof.sym (Protop.Proof.pair1 b a)) ⟫
       Protop.Proof.sym (Protop.Proof.ass monusRevCurried Mor.fst (Mor.pair b a)))
      (Protop.Proof.sym (Protop.Proof.pair2 b a)) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp (monusRevCurried ∘ Mor.fst) Mor.snd (Mor.pair b a))
  Protop.Proof.ass monusRev (Mor.pair Mor.snd Mor.fst) (Mor.pair a (natSucT b)) ⟫
  Proof.compCongR monusRev (Proof.swapPair a (natSucT b)) ⟫
  Protop.Proof.ass Mor.eval (Mor.pair (monusRevCurried ∘ Mor.fst) Mor.snd) (Mor.pair (natSucT b) a) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (monusRevCurried ∘ Mor.fst) Mor.snd (Mor.pair (natSucT b) a) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass monusRevCurried Mor.fst (Mor.pair (natSucT b) a) ⟫
        Proof.compCongR monusRevCurried (Protop.Proof.pair1 (natSucT b) a) ⟫
        Protop.Proof.sym (Protop.Proof.ass monusRevCurried Mor.suc b) ⟫
        Proof.compCongL (Protop.Proof.recS zMon sMon) b ⟫
        Protop.Proof.ass sMon monusRevCurried b)
       (Protop.Proof.pair2 (natSucT b) a)) ⟫
  Protop.Proof.betaExp (predRaw ∘ Mor.eval) (monusRevCurried ∘ b) a ⟫
  Protop.Proof.ass predRaw Mor.eval (Mor.pair (monusRevCurried ∘ b) a) ⟫
  Proof.compCongR predRaw
    (Proof.compCongR Mor.eval pairBA ⟫
     Protop.Proof.sym (Protop.Proof.ass Mor.eval (Mor.pair (monusRevCurried ∘ Mor.fst) Mor.snd) (Mor.pair b a)) ⟫
     Proof.compCongR monusRev (Protop.Proof.sym (Proof.swapPair a b)) ⟫
     Protop.Proof.sym (Protop.Proof.ass monusRev (Mor.pair Mor.snd Mor.fst) (Mor.pair a b)))

def condNatZero_cong {Γ : Ob} (t e : Γ ⟶ Ob.nat) :
    natCondT natZeroT t e ≅ t :=
  let zCond := Mor.curry (Mor.fst ∘ Mor.snd)
  let sCond := Mor.curry (Mor.snd ∘ Mor.snd)
  Protop.Proof.ass Mor.eval (Mor.pair (condNatCurried ∘ Mor.fst) Mor.snd) (Mor.pair natZeroT (Mor.pair t e)) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (condNatCurried ∘ Mor.fst) Mor.snd (Mor.pair natZeroT (Mor.pair t e)) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass condNatCurried Mor.fst (Mor.pair natZeroT (Mor.pair t e)) ⟫
        Proof.compCongR condNatCurried (Protop.Proof.pair1 natZeroT (Mor.pair t e)) ⟫
        Protop.Proof.sym (Protop.Proof.ass condNatCurried Mor.zero (Mor.bang Γ)) ⟫
        Proof.compCongL (Protop.Proof.recZ zCond sCond) (Mor.bang Γ))
       (Protop.Proof.pair2 natZeroT (Mor.pair t e))) ⟫
  Protop.Proof.betaExp (Mor.fst ∘ Mor.snd) (Mor.bang Γ) (Mor.pair t e) ⟫
  Protop.Proof.ass Mor.fst Mor.snd (Mor.pair (Mor.bang Γ) (Mor.pair t e)) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair2 (Mor.bang Γ) (Mor.pair t e)) ⟫
  Protop.Proof.pair1 t e

def condNatSuc_cong {Γ : Ob} (c t e : Γ ⟶ Ob.nat) :
    natCondT (natSucT c) t e ≅ e :=
  let zCond := Mor.curry (Mor.fst ∘ Mor.snd)
  let sCond := Mor.curry (Mor.snd ∘ Mor.snd)
  Protop.Proof.ass Mor.eval (Mor.pair (condNatCurried ∘ Mor.fst) Mor.snd) (Mor.pair (natSucT c) (Mor.pair t e)) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (condNatCurried ∘ Mor.fst) Mor.snd (Mor.pair (natSucT c) (Mor.pair t e)) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass condNatCurried Mor.fst (Mor.pair (natSucT c) (Mor.pair t e)) ⟫
        Proof.compCongR condNatCurried (Protop.Proof.pair1 (natSucT c) (Mor.pair t e)) ⟫
        Protop.Proof.sym (Protop.Proof.ass condNatCurried Mor.suc c) ⟫
        Proof.compCongL (Protop.Proof.recS zCond sCond) c ⟫
        Protop.Proof.ass sCond condNatCurried c)
       (Protop.Proof.pair2 (natSucT c) (Mor.pair t e))) ⟫
  Protop.Proof.betaExp (Mor.snd ∘ Mor.snd) (condNatCurried ∘ c) (Mor.pair t e) ⟫
  Protop.Proof.ass Mor.snd Mor.snd (Mor.pair (condNatCurried ∘ c) (Mor.pair t e)) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair2 (condNatCurried ∘ c) (Mor.pair t e)) ⟫
  Protop.Proof.pair2 t e

def pow2Zero_cong {Γ : Ob} :
    natPow2T (natZeroT (Γ := Γ)) ≅ natNumT 1 :=
  Protop.Proof.sym (Protop.Proof.ass pow2 Mor.zero (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.recZ (Mor.numeral 1) (add ∘ Mor.pair Mor.id Mor.id)) (Mor.bang Γ)

def pow2Suc_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    natPow2T (natSucT n) ≅ (natPow2T n +ₙ natPow2T n) :=
  Protop.Proof.sym (Protop.Proof.ass pow2 Mor.suc n) ⟫
  Proof.compCongL (Protop.Proof.recS (Mor.numeral 1) (add ∘ Mor.pair Mor.id Mor.id)) n ⟫
  Protop.Proof.ass (add ∘ Mor.pair Mor.id Mor.id) pow2 n ⟫
  Protop.Proof.ass add (Mor.pair Mor.id Mor.id) (pow2 ∘ n) ⟫
  Proof.compCongR add
    (Protop.Proof.pairComp Mor.id Mor.id (pow2 ∘ n) ⟫
     Protop.Proof.pairCong (Protop.Proof.leftId (pow2 ∘ n)) (Protop.Proof.leftId (pow2 ∘ n)))

theorem addZeroL_cong_isPure {Γ : Ob} {b : Γ ⟶ Ob.nat} (hb : b.isPure = Bool.true) :
    (addZeroL_cong b).isPure = Bool.true := by prove_pure

theorem addSucL_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (addSucL_cong a b).isPure = Bool.true := by prove_pure

theorem mulZeroL_cong_isPure {Γ : Ob} {b : Γ ⟶ Ob.nat} (hb : b.isPure = Bool.true) :
    (mulZeroL_cong b).isPure = Bool.true := by prove_pure

theorem mulSucL_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (mulSucL_cong a b).isPure = Bool.true := by prove_pure

theorem predZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (predZero_cong (Γ := Γ)).isPure = Bool.true := by prove_pure

private theorem sndPredPairEq_isPure : sndPredPairEq.isPure = Bool.true := by prove_pure

theorem predSuc_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (predSuc_cong a).isPure = Bool.true :=
  have _ := sndPredPairEq_isPure
  by prove_pure

theorem monusZeroR_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (monusZeroR_cong a).isPure = Bool.true := by prove_pure

theorem monusSucR_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (monusSucR_cong a b).isPure = Bool.true := by prove_pure

theorem condNatZero_cong_isPure {Γ : Ob} {t e : Γ ⟶ Ob.nat}
    (ht : t.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (condNatZero_cong t e).isPure = Bool.true := by prove_pure

theorem condNatSuc_cong_isPure {Γ : Ob} {c t e : Γ ⟶ Ob.nat}
    (hc : c.isPure = Bool.true) (ht : t.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (condNatSuc_cong c t e).isPure = Bool.true := by prove_pure

theorem pow2Zero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (pow2Zero_cong (Γ := Γ)).isPure = Bool.true := by prove_pure

theorem pow2Suc_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (pow2Suc_cong n).isPure = Bool.true := by prove_pure

-- ============================================================
-- 4. Peano Semiring & Monus Laws
-- ============================================================

private def natProj3_1 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    ((Mor.fst ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) c) ≅ a :=
  Protop.Proof.ass Mor.fst Mor.fst (Mor.pair (Mor.pair a b) c) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair1 (Mor.pair a b) c) ⟫
  Protop.Proof.pair1 a b

private def natProj3_2 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    ((Mor.snd ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) c) ≅ b :=
  Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.pair a b) c) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.pair a b) c) ⟫
  Protop.Proof.pair2 a b

private def natProj3_3 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    (Mor.snd ∘ Mor.pair (Mor.pair a b) c) ≅ c :=
  Protop.Proof.pair2 (Mor.pair a b) c

private theorem natProj3_1_isPure {Γ A B C : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (natProj3_1 a b c).isPure = Bool.true := by prove_pure

private theorem natProj3_2_isPure {Γ A B C : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (natProj3_2 a b c).isPure = Bool.true := by prove_pure

private theorem natProj3_3_isPure {Γ A B C : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (natProj3_3 a b c).isPure = Bool.true := by prove_pure

private def natProj4_1 {Γ A B C D : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) (d : Γ ⟶ D) :
    ((Mor.fst ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) (Mor.pair c d)) ≅ a :=
  Protop.Proof.ass Mor.fst Mor.fst (Mor.pair (Mor.pair a b) (Mor.pair c d)) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair1 (Mor.pair a b) (Mor.pair c d)) ⟫
  Protop.Proof.pair1 a b

private def natProj4_2 {Γ A B C D : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) (d : Γ ⟶ D) :
    ((Mor.snd ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) (Mor.pair c d)) ≅ b :=
  Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.pair a b) (Mor.pair c d)) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.pair a b) (Mor.pair c d)) ⟫
  Protop.Proof.pair2 a b

private def natProj4_3 {Γ A B C D : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) (d : Γ ⟶ D) :
    ((Mor.fst ∘ Mor.snd) ∘ Mor.pair (Mor.pair a b) (Mor.pair c d)) ≅ c :=
  Protop.Proof.ass Mor.fst Mor.snd (Mor.pair (Mor.pair a b) (Mor.pair c d)) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair2 (Mor.pair a b) (Mor.pair c d)) ⟫
  Protop.Proof.pair1 c d

private def natProj4_4 {Γ A B C D : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) (d : Γ ⟶ D) :
    ((Mor.snd ∘ Mor.snd) ∘ Mor.pair (Mor.pair a b) (Mor.pair c d)) ≅ d :=
  Protop.Proof.ass Mor.snd Mor.snd (Mor.pair (Mor.pair a b) (Mor.pair c d)) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair2 (Mor.pair a b) (Mor.pair c d)) ⟫
  Protop.Proof.pair2 c d

private theorem natProj4_1_isPure {Γ A B C D : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C} {d : Γ ⟶ D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (natProj4_1 a b c d).isPure = Bool.true := by prove_pure

private theorem natProj4_2_isPure {Γ A B C D : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C} {d : Γ ⟶ D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (natProj4_2 a b c d).isPure = Bool.true := by prove_pure

private theorem natProj4_3_isPure {Γ A B C D : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C} {d : Γ ⟶ D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (natProj4_3 a b c d).isPure = Bool.true := by prove_pure

private theorem natProj4_4_isPure {Γ A B C D : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C} {d : Γ ⟶ D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (natProj4_4 a b c d).isPure = Bool.true := by prove_pure

private def addZeroRUniv :
    (Mor.id (X := Ob.nat) +ₙ natZeroT) ≅ Mor.id := Protop.Proof.delay fun () =>
  let φ : Pred (Ob.nat ×ₜ Ob.nat) := (Mor.snd +ₙ natZeroT) =ₜ Mor.snd
  let hz : (tt (Γ := Ob.nat)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let eq : (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Ob.nat))) ≅ (natZeroT =ₜ natZeroT) :=
      eqSubstMap (Mor.pair Mor.id natZeroT) (Mor.snd +ₙ natZeroT) Mor.snd ⟫
      eqCongTerm
        (binComp add (Mor.pair Mor.id natZeroT) Mor.snd natZeroT ⟫
         binCong add (Protop.Proof.pair2 Mor.id natZeroT) (natZeroSubst (Mor.pair Mor.id natZeroT)) ⟫
         addZeroL_cong natZeroT)
        (Protop.Proof.pair2 Mor.id natZeroT)
    entailsOfValid (tt (Γ := Ob.nat)) (validCong (Protop.Proof.sym eq) (eqRefl natZeroT))
  let hs : (((tt (Γ := Ob.nat)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Ob.nat) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Ob.nat) ×ₘ Mor.suc
    let hSuccCong : ((Mor.snd +ₙ natZeroT) ∘ m) ≅ natSucT (Mor.snd +ₙ natZeroT) :=
      binComp add m Mor.snd natZeroT ⟫
      binCong add (Proof.sndProdMap Mor.id Mor.suc) (natZeroSubst m) ⟫
      addSucL_cong Mor.snd natZeroT
    let hSndEq : (Mor.snd ∘ m) ≅ natSucT Mor.snd :=
      Proof.sndProdMap Mor.id Mor.suc
    let hGoalEq : (φ ∘ m) ≅ (natSucT (Mor.snd +ₙ natZeroT) =ₜ natSucT Mor.snd) :=
      eqSubstMap m (Mor.snd +ₙ natZeroT) Mor.snd ⟫ eqCongTerm hSuccCong hSndEq
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym hGoalEq)
      (eqCong Mor.suc (andElim2 (tt (Γ := Ob.nat) ∘ Mor.fst) φ))
  let hSub : (φ ∘ Mor.pair Mor.id Mor.id) ≅ ((Mor.id (X := Ob.nat) +ₙ natZeroT) =ₜ Mor.id) :=
    eqSubstMap (Mor.pair Mor.id Mor.id) (Mor.snd +ₙ natZeroT) Mor.snd ⟫
    eqCongTerm
      (binComp add (Mor.pair Mor.id Mor.id) Mor.snd natZeroT ⟫
       binCong add (Protop.Proof.pair2 Mor.id Mor.id) (natZeroSubst (Mor.pair Mor.id Mor.id)))
      (Protop.Proof.pair2 Mor.id Mor.id)
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Ob.nat))) hSub (natIndAt φ hz hs Mor.id))

private theorem addZeroRUniv_isPure : addZeroRUniv.isPure = Bool.true := by
  have _ := add_isPure
  prove_pure

def addZeroR_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (a +ₙ natZeroT) ≅ a :=
  Protop.Proof.sym (binComp add a Mor.id natZeroT ⟫ binCong add (Protop.Proof.leftId a) (natZeroSubst a)) ⟫
  Proof.compCongL addZeroRUniv a ⟫
  Protop.Proof.leftId a

def addZeroR {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a +ₙ natZeroT) =ₜ a) :=
  entailsOfValid θ (eqOfProof (addZeroR_cong a))

private def addSucRUniv :
    (Mor.fst (X := Ob.nat) (Y := Ob.nat) +ₙ natSucT Mor.snd) ≅
    natSucT (Mor.fst (X := Ob.nat) (Y := Ob.nat) +ₙ Mor.snd) := Protop.Proof.delay fun () =>
  let Γ := Ob.nat ×ₜ Ob.nat
  let b : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred ctx := (Mor.snd +ₙ natSucT b') =ₜ natSucT (Mor.snd +ₙ b')
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let eq : (φ ∘ p0) ≅ (natSucT b =ₜ natSucT b) :=
      eqSubstMap p0 (Mor.snd +ₙ natSucT b') (natSucT (Mor.snd +ₙ b')) ⟫
      eqCongTerm
        (binComp add p0 Mor.snd (natSucT b') ⟫
         binCong add (Protop.Proof.pair2 Mor.id natZeroT)
           (Protop.Proof.ass Mor.suc b' p0 ⟫
            Proof.compCongR Mor.suc
              (Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
               Protop.Proof.rightId b)) ⟫
         addZeroL_cong (natSucT b))
        (Protop.Proof.ass Mor.suc (Mor.snd +ₙ b') p0 ⟫
         Proof.compCongR Mor.suc
           (binComp add p0 Mor.snd b' ⟫
            binCong add (Protop.Proof.pair2 Mor.id natZeroT)
              (Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
               Protop.Proof.rightId b) ⟫
            addZeroL_cong b))
    entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym eq) (eqRefl (natSucT b)))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : ((Mor.snd +ₙ natSucT b') ∘ m) ≅ natSucT (Mor.snd +ₙ natSucT b') :=
      binComp add m Mor.snd (natSucT b') ⟫
      binCong add (Proof.sndProdMap Mor.id Mor.suc)
        (Protop.Proof.ass Mor.suc b' m ⟫ Proof.compCongR Mor.suc hb') ⟫
      addSucL_cong Mor.snd (natSucT b')
    let rhsEq : (natSucT (Mor.snd +ₙ b') ∘ m) ≅ natSucT (natSucT (Mor.snd +ₙ b')) :=
      Protop.Proof.ass Mor.suc (Mor.snd +ₙ b') m ⟫
      Proof.compCongR Mor.suc
        (binComp add m Mor.snd b' ⟫
         binCong add (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
         addSucL_cong Mor.snd b')
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq))
      (eqCong Mor.suc (andElim2 ((tt (Γ := Γ)) ∘ Mor.fst) φ))
  let hSub : (φ ∘ Mor.pair Mor.id Mor.fst) ≅ ((Mor.fst +ₙ natSucT b) =ₜ natSucT (Mor.fst +ₙ b)) :=
    let pA := Mor.pair Mor.id (Mor.fst : Γ ⟶ Ob.nat)
    let hbA : (b' ∘ pA) ≅ b :=
      Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id Mor.fst) ⟫
      Protop.Proof.rightId b
    eqSubstMap pA (Mor.snd +ₙ natSucT b') (natSucT (Mor.snd +ₙ b')) ⟫
    eqCongTerm
      (binComp add pA Mor.snd (natSucT b') ⟫
       binCong add (Protop.Proof.pair2 Mor.id Mor.fst) (Protop.Proof.ass Mor.suc b' pA ⟫ Proof.compCongR Mor.suc hbA))
      (Protop.Proof.ass Mor.suc (Mor.snd +ₙ b') pA ⟫
       Proof.compCongR Mor.suc (binComp add pA Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id Mor.fst) hbA))
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs Mor.fst))

private theorem addSucRUniv_isPure : addSucRUniv.isPure = Bool.true := by
  have _ := add_isPure
  prove_pure

def addSucR_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (a +ₙ natSucT b) ≅ natSucT (a +ₙ b) :=
  let m := Mor.pair a b
  let lhsEq : ((Mor.fst +ₙ natSucT Mor.snd) ∘ m) ≅ (a +ₙ natSucT b) :=
    binComp add m Mor.fst (natSucT Mor.snd) ⟫
    binCong add (Protop.Proof.pair1 a b) (Protop.Proof.ass Mor.suc Mor.snd m ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 a b))
  let rhsEq : (natSucT (Mor.fst +ₙ Mor.snd) ∘ m) ≅ natSucT (a +ₙ b) :=
    Protop.Proof.ass Mor.suc (Mor.fst +ₙ Mor.snd) m ⟫
    Proof.compCongR Mor.suc (binComp add m Mor.fst Mor.snd ⟫ binCong add (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  Protop.Proof.sym lhsEq ⟫ Proof.compCongL addSucRUniv m ⟫ rhsEq

def addSucR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a +ₙ natSucT b) =ₜ natSucT (a +ₙ b)) :=
  entailsOfValid θ (eqOfProof (addSucR_cong a b))

private def addCommUniv : (add ∘ swap) ≅ add := Protop.Proof.delay fun () =>
  let Γ := Ob.nat ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred ctx := (Mor.snd +ₙ b') =ₜ (b' +ₙ Mor.snd)
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hSub0 : (φ ∘ p0) ≅ (b =ₜ (b +ₙ natZeroT)) :=
      eqSubstMap p0 (Mor.snd +ₙ b') (b' +ₙ Mor.snd) ⟫
      eqCongTerm
        (binComp add p0 Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ addZeroL_cong b)
        (binComp add p0 b' Mor.snd ⟫ binCong add hb0 (Protop.Proof.pair2 Mor.id natZeroT))
    entailsCong (Protop.Proof.refl (tt (Γ := Γ))) (Protop.Proof.sym hSub0) (eqSymm (addZeroR (tt (Γ := Γ)) b))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : ((Mor.snd +ₙ b') ∘ m) ≅ natSucT (Mor.snd +ₙ b') :=
      binComp add m Mor.snd b' ⟫
      binCong add (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
      addSucL_cong Mor.snd b'
    let rhsEq : ((b' +ₙ Mor.snd) ∘ m) ≅ (b' +ₙ natSucT Mor.snd) :=
      binComp add m b' Mor.snd ⟫
      binCong add hb' (Proof.sndProdMap Mor.id Mor.suc)
    let step1 : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (natSucT (Mor.snd +ₙ b') =ₜ natSucT (b' +ₙ Mor.snd)) :=
      eqCong Mor.suc (andElim2 _ φ)
    let step2 : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (natSucT (b' +ₙ Mor.snd) =ₜ (b' +ₙ natSucT Mor.snd)) :=
      eqSymm (addSucR (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) b' Mor.snd)
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq))
      (eqTrans step1 step2)
  let hSub : (φ ∘ Mor.pair Mor.id a) ≅ ((a +ₙ b) =ₜ (b +ₙ a)) :=
    let pA := Mor.pair Mor.id a
    let hbA : (b' ∘ pA) ≅ b :=
      Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
      Protop.Proof.rightId b
    eqSubstMap pA (Mor.snd +ₙ b') (b' +ₙ Mor.snd) ⟫
    eqCongTerm
      (binComp add pA Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id a) hbA)
      (binComp add pA b' Mor.snd ⟫ binCong add hbA (Protop.Proof.pair2 Mor.id a))
  let hComm : (a +ₙ b) ≅ (b +ₙ a) :=
    proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs a))
  Protop.Proof.sym hComm ⟫ Proof.compCongR add Proof.pairEta ⟫ Protop.Proof.rightId add

private theorem addCommUniv_isPure : addCommUniv.isPure = Bool.true := by
  have _ := add_isPure
  have _ := addZeroRUniv_isPure
  have _ := addSucRUniv_isPure
  prove_pure

def addComm_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (a +ₙ b) ≅ (b +ₙ a) :=
  Proof.compCongR add (Protop.Proof.sym (Proof.swapPair b a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass add swap (Mor.pair b a)) ⟫
  Proof.compCongL addCommUniv (Mor.pair b a)

def addComm {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a +ₙ b) =ₜ (b +ₙ a)) :=
  entailsOfValid θ (eqOfProof (addComm_cong a b))

private def addAssocUniv :
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
      (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) +ₙ
     Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) ≅
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
      ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
       Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let c' : ctx ⟶ Ob.nat := c ∘ Mor.fst
  let φ : Pred ctx := ((Mor.snd +ₙ b') +ₙ c') =ₜ (Mor.snd +ₙ (b' +ₙ c'))
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hc0 : (c' ∘ p0) ≅ c :=
      Protop.Proof.ass c Mor.fst p0 ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId c
    let hSub0 : (φ ∘ p0) ≅ ((b +ₙ c) =ₜ (b +ₙ c)) :=
      eqSubstMap p0 _ _ ⟫
      eqCongTerm
        (binComp add p0 (Mor.snd +ₙ b') c' ⟫
         binCong add (binComp add p0 Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫
                       addZeroL_cong b) hc0)
        (binComp add p0 Mor.snd (b' +ₙ c') ⟫
         binCong add (Protop.Proof.pair2 Mor.id natZeroT) (binComp add p0 b' c' ⟫ binCong add hb0 hc0) ⟫
         addZeroL_cong (b +ₙ c))
    entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym hSub0) (eqRefl (b +ₙ c)))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hc' : (c' ∘ m) ≅ c' :=
      Protop.Proof.ass c Mor.fst m ⟫
      Proof.compCongR c (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : (((Mor.snd +ₙ b') +ₙ c') ∘ m) ≅ natSucT ((Mor.snd +ₙ b') +ₙ c') :=
      binComp add m (Mor.snd +ₙ b') c' ⟫
      binCong add (binComp add m Mor.snd b' ⟫ binCong add (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
                    addSucL_cong Mor.snd b') hc' ⟫
      addSucL_cong (Mor.snd +ₙ b') c'
    let rhsEq : ((Mor.snd +ₙ (b' +ₙ c')) ∘ m) ≅ natSucT (Mor.snd +ₙ (b' +ₙ c')) :=
      binComp add m Mor.snd (b' +ₙ c') ⟫
      binCong add (Proof.sndProdMap Mor.id Mor.suc)
        (binComp add m b' c' ⟫ binCong add hb' hc') ⟫
      addSucL_cong Mor.snd (b' +ₙ c')
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq))
      (eqCong Mor.suc (andElim2 _ φ))
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hcA : (c' ∘ pA) ≅ c :=
    Protop.Proof.ass c Mor.fst pA ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId c
  let hSub : (φ ∘ pA) ≅ (((a +ₙ b) +ₙ c) =ₜ (a +ₙ (b +ₙ c))) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp add pA (Mor.snd +ₙ b') c' ⟫
       binCong add (binComp add pA Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id a) hbA) hcA)
      (binComp add pA Mor.snd (b' +ₙ c') ⟫
       binCong add (Protop.Proof.pair2 Mor.id a) (binComp add pA b' c' ⟫ binCong add hbA hcA))
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs a))

private theorem addAssocUniv_isPure : addAssocUniv.isPure = Bool.true := by
  have _ := add_isPure
  prove_pure

def addAssoc_cong {Γ : Ob} (a b c : Γ ⟶ Ob.nat) :
    ((a +ₙ b) +ₙ c) ≅ (a +ₙ (b +ₙ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) +ₙ Mor.snd) ∘ m) ≅ ((a +ₙ b) +ₙ c) :=
    binComp add m ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) Mor.snd ⟫
    binCong add
      (binComp add m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
       binCong add (natProj3_1 a b c) (natProj3_2 a b c))
      (natProj3_3 a b c)
  let p2 : (((Mor.fst ∘ Mor.fst) +ₙ ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)) ∘ m) ≅ (a +ₙ (b +ₙ c)) :=
    binComp add m (Mor.fst ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd) ⟫
    binCong add (natProj3_1 a b c)
      (binComp add m (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       binCong add (natProj3_2 a b c) (natProj3_3 a b c))
  Protop.Proof.sym p1 ⟫ Proof.compCongL addAssocUniv m ⟫ p2

def addAssoc {Γ : Ob} (θ : Pred Γ) (a b c : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (((a +ₙ b) +ₙ c) =ₜ (a +ₙ (b +ₙ c))) :=
  entailsOfValid θ (eqOfProof (addAssoc_cong a b c))

private def addCancelLUniv :
    Valid ((((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
              (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) =ₜ
            ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
              Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) ⇒ₜ
           ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) =ₜ
             Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let c' : ctx ⟶ Ob.nat := c ∘ Mor.fst
  let φ : Pred ctx := ((Mor.snd +ₙ b') =ₜ (Mor.snd +ₙ c')) ⇒ₜ (b' =ₜ c')
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hc0 : (c' ∘ p0) ≅ c :=
      Protop.Proof.ass c Mor.fst p0 ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId c
    let hSub0 : (φ ∘ p0) ≅ ((b =ₜ c) ⇒ₜ (b =ₜ c)) :=
      impSubst p0 _ _ ⟫
      impCong
        (eqSubstMap p0 _ _ ⟫
         eqCongTerm
           (binComp add p0 Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ addZeroL_cong b)
           (binComp add p0 Mor.snd c' ⟫ binCong add (Protop.Proof.pair2 Mor.id natZeroT) hc0 ⟫ addZeroL_cong c))
        (eqSubstMap p0 b' c' ⟫ eqCongTerm hb0 hc0)
    entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym hSub0) (impRefl (b =ₜ c)))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hc' : (c' ∘ m) ≅ c' :=
      Protop.Proof.ass c Mor.fst m ⟫
      Proof.compCongR c (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hSub : (φ ∘ m) ≅ ((natSucT (Mor.snd +ₙ b') =ₜ natSucT (Mor.snd +ₙ c')) ⇒ₜ (b' =ₜ c')) :=
      impSubst m _ _ ⟫
      impCong
        (eqSubstMap m _ _ ⟫
         eqCongTerm
           (binComp add m Mor.snd b' ⟫ binCong add (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
            addSucL_cong Mor.snd b')
           (binComp add m Mor.snd c' ⟫ binCong add (Proof.sndProdMap Mor.id Mor.suc) hc' ⟫
            addSucL_cong Mor.snd c'))
        (eqSubstMap m b' c' ⟫ eqCongTerm hb' hc')
    let ant := ((((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ∧ₜ (natSucT (Mor.snd +ₙ b') =ₜ natSucT (Mor.snd +ₙ c')))
    let hEqPre : ant ⊢ₜ ((Mor.snd +ₙ b') =ₜ (Mor.snd +ₙ c')) :=
      entailsCong (Protop.Proof.refl ant)
        (eqCongTerm (predSuc_cong (Mor.snd +ₙ b')) (predSuc_cong (Mor.snd +ₙ c')))
        (eqCong predRaw (andElim2 _ _))
    let hBody : ant ⊢ₜ (b' =ₜ c') :=
      impElim (entailsTrans (andElim1 _ _) (andElim2 _ φ)) hEqPre
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym hSub) (impIntro hBody)
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hcA : (c' ∘ pA) ≅ c :=
    Protop.Proof.ass c Mor.fst pA ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId c
  let hSubA : (φ ∘ pA) ≅ (((a +ₙ b) =ₜ (a +ₙ c)) ⇒ₜ (b =ₜ c)) :=
    impSubst pA _ _ ⟫
    impCong
      (eqSubstMap pA _ _ ⟫
       eqCongTerm
         (binComp add pA Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id a) hbA)
         (binComp add pA Mor.snd c' ⟫ binCong add (Protop.Proof.pair2 Mor.id a) hcA))
      (eqSubstMap pA b' c' ⟫ eqCongTerm hbA hcA)
  validOfTt (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSubA (natIndAt φ hz hs a))

private theorem addCancelLUniv_isPure : addCancelLUniv.isPure = Bool.true := by
  have _ := add_isPure
  have _ := predRaw_isPure
  prove_pure

def addCancelL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a +ₙ b) =ₜ (a +ₙ c))) : θ ⊢ₜ (b =ₜ c) :=
  let m := Mor.pair (Mor.pair a b) c
  let hSub :
      (((((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) =ₜ ((Mor.fst ∘ Mor.fst) +ₙ Mor.snd)) ⇒ₜ
        ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) ∘ m) ≅
      (((a +ₙ b) =ₜ (a +ₙ c)) ⇒ₜ (b =ₜ c)) :=
    impSubst m _ _ ⟫
    impCong
      (eqSubstMap m _ _ ⟫
       eqCongTerm
         (binComp add m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (natProj3_1 a b c) (natProj3_2 a b c))
         (binComp add m (Mor.fst ∘ Mor.fst) Mor.snd ⟫
          binCong add (natProj3_1 a b c) (natProj3_3 a b c)))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       eqCongTerm (natProj3_2 a b c) (natProj3_3 a b c))
  let hImp : θ ⊢ₜ (((a +ₙ b) =ₜ (a +ₙ c)) ⇒ₜ (b =ₜ c)) :=
    entailsOfValid θ (validCong hSub (validSubst m addCancelLUniv))
  impElim hImp h

def addCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a +ₙ c) =ₜ (b +ₙ c))) : θ ⊢ₜ (a =ₜ b) :=
  addCancelL (a := c)
    (eqTrans (addComm θ c a) (eqTrans h (addComm θ b c)))

private def mulZeroRUniv :
    (Mor.id (X := Ob.nat) *ₙ natZeroT) ≅ natZeroT := Protop.Proof.delay fun () =>
  let Γ := Ob.nat
  let φ : Pred (Γ ×ₜ Ob.nat) := (Mor.snd *ₙ natZeroT) =ₜ natZeroT
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let eq : (φ ∘ p0) ≅ (natZeroT =ₜ natZeroT) :=
      eqSubstMap p0 _ _ ⟫
      eqCongTerm
        (binComp mul p0 Mor.snd natZeroT ⟫
         binCong mul (Protop.Proof.pair2 Mor.id natZeroT) (natZeroSubst p0) ⟫
         mulZeroL_cong natZeroT)
        (natZeroSubst p0)
    entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym eq) (eqRefl natZeroT))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let lhsEq : ((Mor.snd *ₙ natZeroT) ∘ m) ≅ ((Mor.snd *ₙ natZeroT) +ₙ natZeroT) :=
      binComp mul m Mor.snd natZeroT ⟫
      binCong mul (Proof.sndProdMap Mor.id Mor.suc) (natZeroSubst m) ⟫
      mulSucL_cong Mor.snd natZeroT
    let hBody :=
      eqTrans (addZeroR (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) (Mor.snd *ₙ natZeroT)) (andElim2 _ φ)
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq (natZeroSubst m)))
      hBody
  let pA := Mor.pair Mor.id (Mor.id (X := Γ))
  let hSub : (φ ∘ pA) ≅ ((Mor.id *ₙ natZeroT) =ₜ natZeroT) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp mul pA Mor.snd natZeroT ⟫ binCong mul (Protop.Proof.pair2 Mor.id Mor.id) (natZeroSubst pA))
      (natZeroSubst pA)
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs Mor.id))

private theorem mulZeroRUniv_isPure : mulZeroRUniv.isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := addZeroRUniv_isPure
  prove_pure

def mulZeroR_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (a *ₙ natZeroT) ≅ natZeroT :=
  Protop.Proof.sym (binComp mul a Mor.id natZeroT ⟫ binCong mul (Protop.Proof.leftId a) (natZeroSubst a)) ⟫
  Proof.compCongL mulZeroRUniv a ⟫
  natZeroSubst a

def mulZeroR {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a *ₙ natZeroT) =ₜ natZeroT) :=
  entailsOfValid θ (eqOfProof (mulZeroR_cong a))

private def mulSucRUniv :
    (Mor.fst (X := Ob.nat) (Y := Ob.nat) *ₙ natSucT Mor.snd) ≅
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) *ₙ Mor.snd) +ₙ Mor.fst) := Protop.Proof.delay fun () =>
  let Γ := Ob.nat ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred ctx := (Mor.snd *ₙ natSucT b') =ₜ ((Mor.snd *ₙ b') +ₙ Mor.snd)
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hL : ((Mor.snd *ₙ natSucT b') ∘ p0) ≅ natZeroT :=
      binComp mul p0 Mor.snd (natSucT b') ⟫
      binCong mul (Protop.Proof.pair2 Mor.id natZeroT) (Protop.Proof.ass Mor.suc b' p0 ⟫ Proof.compCongR Mor.suc hb0) ⟫
      mulZeroL_cong (natSucT b)
    let hR : (((Mor.snd *ₙ b') +ₙ Mor.snd) ∘ p0) ≅ natZeroT :=
      binComp add p0 (Mor.snd *ₙ b') Mor.snd ⟫
      binCong add (binComp mul p0 Mor.snd b' ⟫ binCong mul (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ mulZeroL_cong b)
        (Protop.Proof.pair2 Mor.id natZeroT) ⟫
      addZeroL_cong natZeroT
    entailsOfValid (tt (Γ := Γ))
      (validCong (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL hR)) (eqRefl natZeroT))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : ((Mor.snd *ₙ natSucT b') ∘ m) ≅ ((Mor.snd *ₙ natSucT b') +ₙ natSucT b') :=
      binComp mul m Mor.snd (natSucT b') ⟫
      binCong mul (Proof.sndProdMap Mor.id Mor.suc)
        (Protop.Proof.ass Mor.suc b' m ⟫ Proof.compCongR Mor.suc hb') ⟫
      mulSucL_cong Mor.snd (natSucT b')
    let rhsEq : (((Mor.snd *ₙ b') +ₙ Mor.snd) ∘ m) ≅ (((Mor.snd *ₙ b') +ₙ b') +ₙ natSucT Mor.snd) :=
      binComp add m (Mor.snd *ₙ b') Mor.snd ⟫
      binCong add
        (binComp mul m Mor.snd b' ⟫
         binCong mul (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
         mulSucL_cong Mor.snd b')
        (Proof.sndProdMap Mor.id Mor.suc)
    let C := ((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ
    let ih := andElim2 ((tt (Γ := Γ)) ∘ Mor.fst) φ
    let s1 : C ⊢ₜ (((Mor.snd *ₙ natSucT b') +ₙ natSucT b') =ₜ (((Mor.snd *ₙ b') +ₙ Mor.snd) +ₙ natSucT b')) :=
      eqBinCong add ih (eqReflEntails C (natSucT b'))
    let s2 : C ⊢ₜ ((((Mor.snd *ₙ b') +ₙ Mor.snd) +ₙ natSucT b') =ₜ natSucT (((Mor.snd *ₙ b') +ₙ Mor.snd) +ₙ b')) :=
      addSucR C ((Mor.snd *ₙ b') +ₙ Mor.snd) b'
    let s3 : C ⊢ₜ ((((Mor.snd *ₙ b') +ₙ Mor.snd) +ₙ b') =ₜ (((Mor.snd *ₙ b') +ₙ b') +ₙ Mor.snd)) :=
      eqTrans (addAssoc C (Mor.snd *ₙ b') Mor.snd b')
        (eqTrans (eqBinCong add (eqReflEntails C (Mor.snd *ₙ b')) (addComm C Mor.snd b'))
          (eqSymm (addAssoc C (Mor.snd *ₙ b') b' Mor.snd)))
    let s4 : C ⊢ₜ (natSucT (((Mor.snd *ₙ b') +ₙ b') +ₙ Mor.snd) =ₜ (((Mor.snd *ₙ b') +ₙ b') +ₙ natSucT Mor.snd)) :=
      eqSymm (addSucR C ((Mor.snd *ₙ b') +ₙ b') Mor.snd)
    let step := eqTrans s1 (eqTrans s2 (eqTrans (eqCong Mor.suc s3) s4))
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq)) step
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hSub : (φ ∘ pA) ≅ ((a *ₙ natSucT b) =ₜ ((a *ₙ b) +ₙ a)) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp mul pA Mor.snd (natSucT b') ⟫
       binCong mul (Protop.Proof.pair2 Mor.id a) (Protop.Proof.ass Mor.suc b' pA ⟫ Proof.compCongR Mor.suc hbA))
      (binComp add pA (Mor.snd *ₙ b') Mor.snd ⟫
       binCong add (binComp mul pA Mor.snd b' ⟫ binCong mul (Protop.Proof.pair2 Mor.id a) hbA)
         (Protop.Proof.pair2 Mor.id a))
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs a))

private theorem mulSucRUniv_isPure : mulSucRUniv.isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := addSucRUniv_isPure
  have _ := addAssocUniv_isPure
  have _ := addCommUniv_isPure
  prove_pure

def mulSucR_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (a *ₙ natSucT b) ≅ ((a *ₙ b) +ₙ a) :=
  let m := Mor.pair a b
  let lhsEq : ((Mor.fst *ₙ natSucT Mor.snd) ∘ m) ≅ (a *ₙ natSucT b) :=
    binComp mul m Mor.fst (natSucT Mor.snd) ⟫
    binCong mul (Protop.Proof.pair1 a b) (Protop.Proof.ass Mor.suc Mor.snd m ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 a b))
  let rhsEq : (((Mor.fst *ₙ Mor.snd) +ₙ Mor.fst) ∘ m) ≅ ((a *ₙ b) +ₙ a) :=
    binComp add m (Mor.fst *ₙ Mor.snd) Mor.fst ⟫
    binCong add
      (binComp mul m Mor.fst Mor.snd ⟫ binCong mul (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
      (Protop.Proof.pair1 a b)
  Protop.Proof.sym lhsEq ⟫ Proof.compCongL mulSucRUniv m ⟫ rhsEq

def mulSucR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a *ₙ natSucT b) =ₜ ((a *ₙ b) +ₙ a)) :=
  entailsOfValid θ (eqOfProof (mulSucR_cong a b))

private def mulCommUniv : (mul ∘ swap) ≅ mul := Protop.Proof.delay fun () =>
  let Γ := Ob.nat ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred ctx := (Mor.snd *ₙ b') =ₜ (b' *ₙ Mor.snd)
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hSub0 : (φ ∘ p0) ≅ (natZeroT =ₜ (b *ₙ natZeroT)) :=
      eqSubstMap p0 _ _ ⟫
      eqCongTerm
        (binComp mul p0 Mor.snd b' ⟫ binCong mul (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ mulZeroL_cong b)
        (binComp mul p0 b' Mor.snd ⟫ binCong mul hb0 (Protop.Proof.pair2 Mor.id natZeroT))
    entailsCong (Protop.Proof.refl (tt (Γ := Γ))) (Protop.Proof.sym hSub0) (eqSymm (mulZeroR (tt (Γ := Γ)) b))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : ((Mor.snd *ₙ b') ∘ m) ≅ ((Mor.snd *ₙ b') +ₙ b') :=
      binComp mul m Mor.snd b' ⟫
      binCong mul (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
      mulSucL_cong Mor.snd b'
    let rhsEq : ((b' *ₙ Mor.snd) ∘ m) ≅ (b' *ₙ natSucT Mor.snd) :=
      binComp mul m b' Mor.snd ⟫
      binCong mul hb' (Proof.sndProdMap Mor.id Mor.suc)
    let C := ((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ
    let s1 : C ⊢ₜ (((Mor.snd *ₙ b') +ₙ b') =ₜ ((b' *ₙ Mor.snd) +ₙ b')) :=
      eqBinCong add (andElim2 _ φ) (eqReflEntails C b')
    let s2 : C ⊢ₜ (((b' *ₙ Mor.snd) +ₙ b') =ₜ (b' *ₙ natSucT Mor.snd)) :=
      eqSymm (mulSucR C b' Mor.snd)
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq))
      (eqTrans s1 s2)
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hSub : (φ ∘ pA) ≅ ((a *ₙ b) =ₜ (b *ₙ a)) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp mul pA Mor.snd b' ⟫ binCong mul (Protop.Proof.pair2 Mor.id a) hbA)
      (binComp mul pA b' Mor.snd ⟫ binCong mul hbA (Protop.Proof.pair2 Mor.id a))
  let hComm : (a *ₙ b) ≅ (b *ₙ a) :=
    proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs a))
  Protop.Proof.sym hComm ⟫ Proof.compCongR mul Proof.pairEta ⟫ Protop.Proof.rightId mul

private theorem mulCommUniv_isPure : mulCommUniv.isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := mulZeroRUniv_isPure
  have _ := mulSucRUniv_isPure
  prove_pure

def mulComm_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (a *ₙ b) ≅ (b *ₙ a) :=
  Proof.compCongR mul (Protop.Proof.sym (Proof.swapPair b a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass mul swap (Mor.pair b a)) ⟫
  Proof.compCongL mulCommUniv (Mor.pair b a)

def mulComm {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a *ₙ b) =ₜ (b *ₙ a)) :=
  entailsOfValid θ (eqOfProof (mulComm_cong a b))

private def mulDistribRUniv :
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
      (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) *ₙ
     Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) ≅
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
      Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
     ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
      Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let c' : ctx ⟶ Ob.nat := c ∘ Mor.fst
  let φ : Pred ctx := ((Mor.snd +ₙ b') *ₙ c') =ₜ ((Mor.snd *ₙ c') +ₙ (b' *ₙ c'))
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hc0 : (c' ∘ p0) ≅ c :=
      Protop.Proof.ass c Mor.fst p0 ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId c
    let hL : (((Mor.snd +ₙ b') *ₙ c') ∘ p0) ≅ (b *ₙ c) :=
      binComp mul p0 (Mor.snd +ₙ b') c' ⟫
      binCong mul (binComp add p0 Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ addZeroL_cong b) hc0
    let hR : (((Mor.snd *ₙ c') +ₙ (b' *ₙ c')) ∘ p0) ≅ (natZeroT +ₙ (b *ₙ c)) :=
      binComp add p0 (Mor.snd *ₙ c') (b' *ₙ c') ⟫
      binCong add
        (binComp mul p0 Mor.snd c' ⟫ binCong mul (Protop.Proof.pair2 Mor.id natZeroT) hc0 ⟫ mulZeroL_cong c)
        (binComp mul p0 b' c' ⟫ binCong mul hb0 hc0)
    entailsCong (Protop.Proof.refl (tt (Γ := Γ)))
      (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL (hR ⟫ addZeroL_cong (b *ₙ c))))
      (eqReflEntails (tt (Γ := Γ)) (b *ₙ c))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hc' : (c' ∘ m) ≅ c' :=
      Protop.Proof.ass c Mor.fst m ⟫
      Proof.compCongR c (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : (((Mor.snd +ₙ b') *ₙ c') ∘ m) ≅ (((Mor.snd +ₙ b') *ₙ c') +ₙ c') :=
      binComp mul m (Mor.snd +ₙ b') c' ⟫
      binCong mul (binComp add m Mor.snd b' ⟫ binCong add (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
                    addSucL_cong Mor.snd b') hc' ⟫
      mulSucL_cong (Mor.snd +ₙ b') c'
    let rhsEq : (((Mor.snd *ₙ c') +ₙ (b' *ₙ c')) ∘ m) ≅ (((Mor.snd *ₙ c') +ₙ c') +ₙ (b' *ₙ c')) :=
      binComp add m (Mor.snd *ₙ c') (b' *ₙ c') ⟫
      binCong add
        (binComp mul m Mor.snd c' ⟫ binCong mul (Proof.sndProdMap Mor.id Mor.suc) hc' ⟫
         mulSucL_cong Mor.snd c')
        (binComp mul m b' c' ⟫ binCong mul hb' hc')
    let C := ((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ
    let s1 : C ⊢ₜ ((((Mor.snd +ₙ b') *ₙ c') +ₙ c') =ₜ (((Mor.snd *ₙ c') +ₙ (b' *ₙ c')) +ₙ c')) :=
      eqBinCong add (andElim2 _ φ) (eqReflEntails C c')
    let s2 : C ⊢ₜ ((((Mor.snd *ₙ c') +ₙ (b' *ₙ c')) +ₙ c') =ₜ (((Mor.snd *ₙ c') +ₙ c') +ₙ (b' *ₙ c'))) :=
      eqTrans (addAssoc C (Mor.snd *ₙ c') (b' *ₙ c') c')
        (eqTrans (eqBinCong add (eqReflEntails C (Mor.snd *ₙ c')) (addComm C (b' *ₙ c') c'))
          (eqSymm (addAssoc C (Mor.snd *ₙ c') c' (b' *ₙ c'))))
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq))
      (eqTrans s1 s2)
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hcA : (c' ∘ pA) ≅ c :=
    Protop.Proof.ass c Mor.fst pA ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId c
  let hSub : (φ ∘ pA) ≅ (((a +ₙ b) *ₙ c) =ₜ ((a *ₙ c) +ₙ (b *ₙ c))) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp mul pA (Mor.snd +ₙ b') c' ⟫ binCong mul (binComp add pA Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id a) hbA) hcA)
      (binComp add pA (Mor.snd *ₙ c') (b' *ₙ c') ⟫
       binCong add (binComp mul pA Mor.snd c' ⟫ binCong mul (Protop.Proof.pair2 Mor.id a) hcA)
         (binComp mul pA b' c' ⟫ binCong mul hbA hcA))
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs a))

private theorem mulDistribRUniv_isPure : mulDistribRUniv.isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := addAssocUniv_isPure
  have _ := addCommUniv_isPure
  prove_pure

def mulDistribR_cong {Γ : Ob} (a b c : Γ ⟶ Ob.nat) :
    ((a +ₙ b) *ₙ c) ≅ ((a *ₙ c) +ₙ (b *ₙ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) *ₙ Mor.snd) ∘ m) ≅ ((a +ₙ b) *ₙ c) :=
    binComp mul m ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) Mor.snd ⟫
    binCong mul
      (binComp add m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
       binCong add (natProj3_1 a b c) (natProj3_2 a b c))
      (natProj3_3 a b c)
  let p2 : ((((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) +ₙ ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd)) ∘ m) ≅ ((a *ₙ c) +ₙ (b *ₙ c)) :=
    binComp add m ((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd) ⟫
    binCong add
      (binComp mul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong mul (natProj3_1 a b c) (natProj3_3 a b c))
      (binComp mul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong mul (natProj3_2 a b c) (natProj3_3 a b c))
  Protop.Proof.sym p1 ⟫ Proof.compCongL mulDistribRUniv m ⟫ p2

def mulDistribR {Γ : Ob} (θ : Pred Γ) (a b c : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (((a +ₙ b) *ₙ c) =ₜ ((a *ₙ c) +ₙ (b *ₙ c))) :=
  entailsOfValid θ (eqOfProof (mulDistribR_cong a b c))

private def mulDistribLUniv :
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
      ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
       Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) ≅
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
        (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) +ₙ
      ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
       Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  mulComm_cong a (b +ₙ c) ⟫
  mulDistribR_cong b c a ⟫
  binCong add (mulComm_cong b a) (mulComm_cong c a)

private theorem mulDistribLUniv_isPure : mulDistribLUniv.isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := mulCommUniv_isPure
  have _ := mulDistribRUniv_isPure
  prove_pure

def mulDistribL_cong {Γ : Ob} (a b c : Γ ⟶ Ob.nat) :
    (a *ₙ (b +ₙ c)) ≅ ((a *ₙ b) +ₙ (a *ₙ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : (((Mor.fst ∘ Mor.fst) *ₙ ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)) ∘ m) ≅ (a *ₙ (b +ₙ c)) :=
    binComp mul m (Mor.fst ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd) ⟫
    binCong mul (natProj3_1 a b c)
      (binComp add m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong add (natProj3_2 a b c) (natProj3_3 a b c))
  let p2 : ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) +ₙ ((Mor.fst ∘ Mor.fst) *ₙ Mor.snd)) ∘ m) ≅ ((a *ₙ b) +ₙ (a *ₙ c)) :=
    binComp add m ((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) ((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ⟫
    binCong add
      (binComp mul m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ binCong mul (natProj3_1 a b c) (natProj3_2 a b c))
      (binComp mul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong mul (natProj3_1 a b c) (natProj3_3 a b c))
  Protop.Proof.sym p1 ⟫ Proof.compCongL mulDistribLUniv m ⟫ p2

def mulDistribL {Γ : Ob} (θ : Pred Γ) (a b c : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a *ₙ (b +ₙ c)) =ₜ ((a *ₙ b) +ₙ (a *ₙ c))) :=
  entailsOfValid θ (eqOfProof (mulDistribL_cong a b c))

private def mulAssocUniv :
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
      (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) *ₙ
     Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) ≅
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
      ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) *ₙ
       Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  let ctx := Γ ×ₜ Ob.nat
  let b' : ctx ⟶ Ob.nat := b ∘ Mor.fst
  let c' : ctx ⟶ Ob.nat := c ∘ Mor.fst
  let φ : Pred ctx := ((Mor.snd *ₙ b') *ₙ c') =ₜ (Mor.snd *ₙ (b' *ₙ c'))
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let p0 := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hb0 : (b' ∘ p0) ≅ b :=
      Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId b
    let hc0 : (c' ∘ p0) ≅ c :=
      Protop.Proof.ass c Mor.fst p0 ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id natZeroT) ⟫
      Protop.Proof.rightId c
    let hL : (((Mor.snd *ₙ b') *ₙ c') ∘ p0) ≅ natZeroT :=
      binComp mul p0 (Mor.snd *ₙ b') c' ⟫
      binCong mul (binComp mul p0 Mor.snd b' ⟫ binCong mul (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ mulZeroL_cong b) hc0 ⟫
      mulZeroL_cong c
    let hR : ((Mor.snd *ₙ (b' *ₙ c')) ∘ p0) ≅ natZeroT :=
      binComp mul p0 Mor.snd (b' *ₙ c') ⟫
      binCong mul (Protop.Proof.pair2 Mor.id natZeroT) (binComp mul p0 b' c' ⟫ binCong mul hb0 hc0) ⟫
      mulZeroL_cong (b *ₙ c)
    entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL hR)) (eqRefl natZeroT))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫
      Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hc' : (c' ∘ m) ≅ c' :=
      Protop.Proof.ass c Mor.fst m ⟫
      Proof.compCongR c (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let lhsEq : (((Mor.snd *ₙ b') *ₙ c') ∘ m) ≅ (((Mor.snd *ₙ b') +ₙ b') *ₙ c') :=
      binComp mul m (Mor.snd *ₙ b') c' ⟫
      binCong mul (binComp mul m Mor.snd b' ⟫ binCong mul (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫
                    mulSucL_cong Mor.snd b') hc'
    let rhsEq : ((Mor.snd *ₙ (b' *ₙ c')) ∘ m) ≅ ((Mor.snd *ₙ (b' *ₙ c')) +ₙ (b' *ₙ c')) :=
      binComp mul m Mor.snd (b' *ₙ c') ⟫
      binCong mul (Proof.sndProdMap Mor.id Mor.suc)
        (binComp mul m b' c' ⟫ binCong mul hb' hc') ⟫
      mulSucL_cong Mor.snd (b' *ₙ c')
    let C := ((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ
    let step :=
      eqTrans (mulDistribR C (Mor.snd *ₙ b') b' c')
        (eqBinCong add (andElim2 _ φ) (eqReflEntails C (b' *ₙ c')))
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq rhsEq)) step
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hcA : (c' ∘ pA) ≅ c :=
    Protop.Proof.ass c Mor.fst pA ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId c
  let hSub : (φ ∘ pA) ≅ (((a *ₙ b) *ₙ c) =ₜ (a *ₙ (b *ₙ c))) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp mul pA (Mor.snd *ₙ b') c' ⟫ binCong mul (binComp mul pA Mor.snd b' ⟫ binCong mul (Protop.Proof.pair2 Mor.id a) hbA) hcA)
      (binComp mul pA Mor.snd (b' *ₙ c') ⟫ binCong mul (Protop.Proof.pair2 Mor.id a) (binComp mul pA b' c' ⟫ binCong mul hbA hcA))
  proofOfTtEq (entailsCong (Protop.Proof.refl (tt (Γ := Γ))) hSub (natIndAt φ hz hs a))

private theorem mulAssocUniv_isPure : mulAssocUniv.isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := mulDistribRUniv_isPure
  prove_pure

def mulAssoc_cong {Γ : Ob} (a b c : Γ ⟶ Ob.nat) :
    ((a *ₙ b) *ₙ c) ≅ (a *ₙ (b *ₙ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) *ₙ Mor.snd) ∘ m) ≅ ((a *ₙ b) *ₙ c) :=
    binComp mul m ((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) Mor.snd ⟫
    binCong mul
      (binComp mul m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
       binCong mul (natProj3_1 a b c) (natProj3_2 a b c))
      (natProj3_3 a b c)
  let p2 : (((Mor.fst ∘ Mor.fst) *ₙ ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd)) ∘ m) ≅ (a *ₙ (b *ₙ c)) :=
    binComp mul m (Mor.fst ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd) ⟫
    binCong mul (natProj3_1 a b c)
      (binComp mul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       binCong mul (natProj3_2 a b c) (natProj3_3 a b c))
  Protop.Proof.sym p1 ⟫ Proof.compCongL mulAssocUniv m ⟫ p2

def mulAssoc {Γ : Ob} (θ : Pred Γ) (a b c : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (((a *ₙ b) *ₙ c) =ₜ (a *ₙ (b *ₙ c))) :=
  entailsOfValid θ (eqOfProof (mulAssoc_cong a b c))

def mulOneL_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (natNumT 1 *ₙ a) ≅ a :=
  let eq1 : natNumT (Γ := Γ) 1 ≅ natSucT natZeroT :=
    Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ)
  Proof.compCongR mul (Protop.Proof.pairCong eq1 (Protop.Proof.refl a)) ⟫
  mulSucL_cong natZeroT a ⟫
  binCong add (mulZeroL_cong a) (Protop.Proof.refl a) ⟫
  addZeroL_cong a

def mulOneR_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (a *ₙ natNumT 1) ≅ a :=
  mulComm_cong a (natNumT 1) ⟫ mulOneL_cong a

def mulOneR {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((a *ₙ natNumT 1) =ₜ a) :=
  entailsOfValid θ (eqOfProof (mulOneR_cong a))

def isZeroPred : Pred Ob.nat :=
  Mor.natRec Mor.true (ff (Γ := Ob.omega))

theorem isZeroPred_isPure : isZeroPred.isPure = Bool.true := by prove_pure

def sucNeZero {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (natSucT a =ₜ natZeroT)) : θ ⊢ₜ ff :=
  let h0 : Valid (isZeroPred ∘ (natZeroT (Γ := Γ))) :=
    Protop.Proof.sym (Protop.Proof.ass isZeroPred Mor.zero (Mor.bang Γ)) ⟫
    Proof.compCongL (Protop.Proof.recZ Mor.true (ff (Γ := Ob.omega))) (Mor.bang Γ)
  let h1 : (isZeroPred ∘ natSucT a) ≅ ff :=
    Protop.Proof.sym (Protop.Proof.ass isZeroPred Mor.suc a) ⟫
    Proof.compCongL (Protop.Proof.recS Mor.true (ff (Γ := Ob.omega))) a ⟫
    Protop.Proof.ass (ff (Γ := Ob.omega)) isZeroPred a ⟫
    ffSubst (isZeroPred ∘ a)
  let ht0 := entailsOfValid θ h0
  let hSub : θ ⊢ₜ ((isZeroPred ∘ Mor.snd) ∘ Mor.pair Mor.id (natSucT a)) :=
    eqSubstPred (isZeroPred ∘ Mor.snd) (eqSymm h)
      (entailsCong (Protop.Proof.refl θ)
        (Protop.Proof.sym
          (Protop.Proof.ass isZeroPred Mor.snd (Mor.pair Mor.id natZeroT) ⟫
           Proof.compCongR isZeroPred (Protop.Proof.pair2 Mor.id natZeroT)))
        ht0)
  entailsCong (Protop.Proof.refl θ)
    (Protop.Proof.ass isZeroPred Mor.snd (Mor.pair Mor.id (natSucT a)) ⟫
     Proof.compCongR isZeroPred (Protop.Proof.pair2 Mor.id (natSucT a)) ⟫ h1)
    hSub

def sucInj {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (natSucT a =ₜ natSucT b)) : θ ⊢ₜ (a =ₜ b) :=
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (predSuc_cong a) (predSuc_cong b))
    (eqCong predRaw h)

def natToBool : Ob.nat ⟶ Ob.nat :=
  natCondT Mor.id natZeroT (natNumT 1)

theorem natToBool_isPure : natToBool.isPure = Bool.true := by
  have _ := condNat_isPure
  prove_pure

def natToBoolZero_cong {Γ : Ob} :
    (natToBool ∘ (natZeroT (Γ := Γ))) ≅ natZeroT :=
  Protop.Proof.ass condNat (Mor.pair Mor.id (Mor.pair natZeroT (natNumT 1))) natZeroT ⟫
  Proof.compCongR condNat
    (Protop.Proof.pairComp Mor.id (Mor.pair natZeroT (natNumT 1)) natZeroT ⟫
     Protop.Proof.pairCong (Protop.Proof.leftId natZeroT)
       (Protop.Proof.pairComp natZeroT (natNumT 1) natZeroT ⟫
        Protop.Proof.pairCong (natZeroSubst natZeroT) (natNumSubst 1 natZeroT))) ⟫
  condNatZero_cong natZeroT (natNumT 1)

theorem natToBoolZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (natToBoolZero_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := condNat_isPure
  have _ := @condNatZero_cong_isPure
  have _ := @natZeroSubst_isPure
  have _ := @natNumSubst_isPure
  prove_pure

def natToBoolSuc_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (natToBool ∘ natSucT a) ≅ natNumT 1 :=
  Protop.Proof.ass condNat (Mor.pair Mor.id (Mor.pair natZeroT (natNumT 1))) (natSucT a) ⟫
  Proof.compCongR condNat
    (Protop.Proof.pairComp Mor.id (Mor.pair natZeroT (natNumT 1)) (natSucT a) ⟫
     Protop.Proof.pairCong (Protop.Proof.leftId (natSucT a))
       (Protop.Proof.pairComp natZeroT (natNumT 1) (natSucT a) ⟫
        Protop.Proof.pairCong (natZeroSubst (natSucT a)) (natNumSubst 1 (natSucT a)))) ⟫
  condNatSuc_cong a natZeroT (natNumT 1)

theorem natToBoolSuc_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (natToBoolSuc_cong a).isPure = Bool.true := by
  have _ := condNat_isPure
  have _ := @condNatSuc_cong_isPure
  have _ := @natZeroSubst_isPure
  have _ := @natNumSubst_isPure
  prove_pure

def natEqErase {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a =ₜ b)) : θ ⊢ₜ (a =ₜ b) :=
  validCong (Protop.Proof.sym (eqSubstMap (compInc θ) a b)) (eqOfProof (eqElim h))

theorem natEqErase_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a =ₜ b)} (hh : h.isPure = Bool.true) :
    (natEqErase h).isPure = Bool.true := by
  have _ := @eqElim_isPure
  have _ := @eqOfProof_isPure
  prove_pure

def natEqEraseDelay {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : Unit → (θ ⊢ₜ (a =ₜ b))) : θ ⊢ₜ (a =ₜ b) :=
  natEqErase (Protop.Proof.delay h)

theorem natEqErase_extEq {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a =ₜ b)) : (natEqErase h).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

theorem natEqEraseDelay_extEq {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : Unit → (θ ⊢ₜ (a =ₜ b))) : (natEqEraseDelay h).extEq = false :=
  natEqErase_extEq _

theorem natEqEraseDelay_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : Unit → (θ ⊢ₜ (a =ₜ b))} (hh : (h ()).isPure = Bool.true) :
    (natEqEraseDelay h).isPure = Bool.true := by
  exact natEqErase_isPure (Protop.Proof.delay_isPure hh)

-- O(1) runtime `natZeroOrSuc`: splits via `natToBool` (using `natCondT` / `condNat`)
-- instead of iterating `natIndValid` O(n) times at runtime.
def natZeroOrSuc :
    Valid ((Mor.id =ₜ natZeroT) ∨ₜ existsₜ (Mor.fst =ₜ natSucT Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ψ : Pred Ob.nat := (Mor.id =ₜ natZeroT) ∨ₜ existsₜ (Mor.fst =ₜ natSucT Mor.snd)
  let body0 : Pred (Ob.nat ×ₜ Ob.nat) := Mor.fst =ₜ natSucT Mor.snd
  let hBranch0 : (tt (Γ := Ob.nat) ∧ₜ (natToBool =ₜ natZeroT)) ⊢ₜ ψ :=
    let C0 := tt (Γ := Ob.nat) ∧ₜ (natToBool =ₜ natZeroT)
    let hNTB0 : C0 ⊢ₜ (natToBool =ₜ natZeroT) := andElim2 _ _
    let hEq0Raw : C0 ⊢ₜ (Mor.id =ₜ natZeroT) :=
      natCaseAtInd (Mor.id : Ob.nat ⟶ Ob.nat)
        (andElim2 C0 (Mor.id =ₜ natZeroT))
        (let C01 := (C0 ∘ Mor.fst) ∧ₜ ((Mor.id ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let h0S : C01 ⊢ₜ ((Mor.id ∘ Mor.fst) =ₜ natSucT Mor.snd) := andElim2 _ _
         let hNTB0_S : C01 ⊢ₜ ((natToBool ∘ Mor.fst) =ₜ natZeroT) :=
           entailsTrans (andElim1 _ _)
             (entailsCong (Protop.Proof.refl (C0 ∘ Mor.fst))
               (eqSubstMap Mor.fst natToBool natZeroT ⟫
                eqCongTerm (Protop.Proof.refl _) (natZeroSubst Mor.fst))
               (entailsSubst Mor.fst hNTB0))
         let eqNum1 : natNumT 1 ≅ natSucT (natZeroT (Γ := Ob.nat ×ₜ Ob.nat)) :=
           Protop.Proof.ass Mor.suc Mor.zero (Mor.bang (Ob.nat ×ₜ Ob.nat))
         let hNTB1 : C01 ⊢ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT natZeroT) :=
           entailsCong (Protop.Proof.refl C01)
             (eqCongTerm (Proof.compCongR natToBool (Protop.Proof.leftId Mor.fst))
               (natToBoolSuc_cong Mor.snd ⟫ eqNum1))
             (eqCong natToBool h0S)
         let hF : C01 ⊢ₜ ff := sucNeZero (eqTrans (eqSymm hNTB1) hNTB0_S)
         ffElimCtx hF ((Mor.id =ₜ natZeroT) ∘ Mor.fst))
    orIntro1Ctx (natEqErase hEq0Raw)
  let hBranch1 : ((tt (Γ := Ob.nat) ∘ Mor.fst) ∧ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst) :=
    let C1 := (tt (Γ := Ob.nat) ∘ Mor.fst) ∧ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT Mor.snd)
    let n1 : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.fst
    let w : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := predRaw ∘ n1
    let hEq1Raw : C1 ⊢ₜ (n1 =ₜ natSucT w) :=
      natCaseAtInd n1
        (let C10 := C1 ∧ₜ (n1 =ₜ natZeroT)
         let hnZ : C10 ⊢ₜ (n1 =ₜ natZeroT) := andElim2 _ _
         let hNTB0 : C10 ⊢ₜ ((natToBool ∘ n1) =ₜ natZeroT) :=
           entailsCong (Protop.Proof.refl C10)
             (eqCongTerm (Protop.Proof.refl _) natToBoolZero_cong)
             (eqCong natToBool hnZ)
         let hNTBS : C10 ⊢ₜ ((natToBool ∘ n1) =ₜ natSucT Mor.snd) :=
           entailsTrans (andElim1 _ _) (andElim2 _ _)
         let hF : C10 ⊢ₜ ff := sucNeZero (eqTrans (eqSymm hNTBS) hNTB0)
         ffElimCtx hF (n1 =ₜ natSucT w))
        (let C11 := (C1 ∘ Mor.fst) ∧ₜ ((n1 ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let hk : C11 ⊢ₜ ((n1 ∘ Mor.fst) =ₜ natSucT Mor.snd) := andElim2 _ _
         let hPred : C11 ⊢ₜ ((w ∘ Mor.fst) =ₜ Mor.snd) :=
           entailsCong (Protop.Proof.refl C11)
             (eqCongTerm (Protop.Proof.sym (Protop.Proof.ass predRaw n1 Mor.fst)) (Protop.Proof.refl Mor.snd))
             (eqTrans
               (eqCong predRaw hk)
               (entailsOfValid C11 (eqOfProof (predSuc_cong Mor.snd))))
         let hRes : C11 ⊢ₜ ((n1 ∘ Mor.fst) =ₜ natSucT (w ∘ Mor.fst)) :=
           eqTrans hk (eqCong Mor.suc (eqSymm hPred))
         entailsCong (Protop.Proof.refl C11)
           (Protop.Proof.sym (eqSubstMap Mor.fst n1 (natSucT w) ⟫
             eqCongTerm (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc w Mor.fst)))
           hRes)
    let eqOr : (ψ ∘ Mor.fst) ≅ (((Mor.id =ₜ natZeroT) ∘ Mor.fst) ∨ₜ (existsₜ body0 ∘ Mor.fst)) :=
      orSubst Mor.fst (Mor.id =ₜ natZeroT) (existsₜ body0)
    let eqBody : (existsₜ body0 ∘ Mor.fst) ≅ existsₜ (body0 ∘ (Mor.fst ×ₘ Mor.id)) :=
      existsSubst Mor.fst body0
    let σ := Mor.pair (Mor.id (X := Ob.nat ×ₜ Ob.nat)) w
    let eqWit : ((body0 ∘ (Mor.fst (X := Ob.nat) (Y := Ob.nat) ×ₘ Mor.id)) ∘ σ) ≅ (n1 =ₜ natSucT w) :=
      Protop.Proof.ass body0 (Mor.fst ×ₘ Mor.id) σ ⟫
      Proof.compCongR body0
        (Proof.prodMapPair Mor.fst Mor.id Mor.id w ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId w)) ⟫
      eqSubstMap (Mor.pair n1 w) Mor.fst (natSucT Mor.snd) ⟫
      eqCongTerm (Protop.Proof.pair1 n1 w)
        (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair n1 w) ⟫
         Proof.compCongR Mor.suc (Protop.Proof.pair2 n1 w))
    let hEx : C1 ⊢ₜ existsₜ (body0 ∘ (Mor.fst ×ₘ Mor.id)) :=
      existsIntroCtx w (entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqWit) (natEqErase hEq1Raw))
    entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqOr)
      (orIntro2Ctx (entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqBody) hEx))
  validOfTtEntails (natCaseAtInd natToBool hBranch0 hBranch1))
  (by
    dsimp only [validOfTtEntails, natCaseAtInd]
    exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

theorem natZeroOrSuc_isPure : natZeroOrSuc.isPure = Bool.true := by
  have _ := natToBool_isPure
  have _ := @natToBoolZero_cong_isPure
  have _ := @natToBoolSuc_cong_isPure
  have _ := @natEqErase_isPure
  have _ := @natCaseAtInd_isPure
  have _ := isZeroPred_isPure
  have _ := @predSuc_cong_isPure
  prove_pure

def natCaseAt {Γ : Ob} {θ ψ : Pred Γ} (t : Γ ⟶ Ob.nat)
    (h0 : (θ ∧ₜ (t =ₜ natZeroT)) ⊢ₜ ψ)
    (hS : ((θ ∘ Mor.fst) ∧ₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  let hDisj : θ ⊢ₜ ((t =ₜ natZeroT) ∨ₜ existsₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) :=
    let pSub := entailsOfValid θ (validSubst t natZeroOrSuc)
    let body0 : Pred (Ob.nat ×ₜ Ob.nat) := Mor.fst =ₜ natSucT Mor.snd
    let eqD : (((Mor.id =ₜ natZeroT) ∨ₜ existsₜ body0) ∘ t) ≅
        ((t =ₜ natZeroT) ∨ₜ existsₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) :=
      orSubst t (Mor.id =ₜ natZeroT) (existsₜ body0) ⟫
      orCong
        (eqSubstMap t Mor.id natZeroT ⟫
         eqCongTerm (Protop.Proof.leftId t)
           (Protop.Proof.ass Mor.zero (Mor.bang Ob.nat) t ⟫ Proof.compCongR Mor.zero (Proof.bangComp t)))
        (existsSubst t body0 ⟫
         existsCong
           (eqSubstMap (t ×ₘ Mor.id) Mor.fst (natSucT Mor.snd) ⟫
            eqCongTerm (Proof.fstProdMap t Mor.id)
              (Protop.Proof.ass Mor.suc Mor.snd (t ×ₘ Mor.id) ⟫
               Proof.compCongR Mor.suc (Proof.sndProdMap t Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
    entailsCong (Protop.Proof.refl θ) eqD pSub
  orElimCtx hDisj h0 (existsElim hS)

theorem natCaseAt_isPure {Γ : Ob} {θ ψ : Pred Γ} {t : Γ ⟶ Ob.nat}
    {h0 : (θ ∧ₜ (t =ₜ natZeroT)) ⊢ₜ ψ}
    {hS : ((θ ∘ Mor.fst) ∧ₜ ((t ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)}
    (hh0 : h0.isPure = Bool.true) (hhS : hS.isPure = Bool.true) :
    (natCaseAt t h0 hS).isPure = Bool.true := by
  have _ := natZeroOrSuc_isPure
  prove_pure

def addEqZero {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a +ₙ b) =ₜ natZeroT)) :
    θ ⊢ₜ ((a =ₜ natZeroT) ∧ₜ (b =ₜ natZeroT)) :=
  natCaseAt a
    (let ha0 := andElim2 θ (a =ₜ natZeroT)
     let hZeroB : (θ ∧ₜ (a =ₜ natZeroT)) ⊢ₜ ((natZeroT +ₙ b) =ₜ natZeroT) :=
       eqTrans
         (eqBinCong add (eqSymm ha0) (eqReflEntails (θ ∧ₜ (a =ₜ natZeroT)) b))
         (entailsTrans (andElim1 θ (a =ₜ natZeroT)) h)
     let hb0 : (θ ∧ₜ (a =ₜ natZeroT)) ⊢ₜ (b =ₜ natZeroT) :=
       eqTrans (entailsOfValid _ (eqOfProof (Protop.Proof.sym (addZeroL_cong b)))) hZeroB
     andIntro ha0 hb0)
    (let C := (θ ∘ Mor.fst) ∧ₜ ((a ∘ Mor.fst) =ₜ natSucT Mor.snd)
     let hF : C ⊢ₜ ff :=
       sucNeZero
         (eqTrans
           (entailsOfValid C (eqOfProof (Protop.Proof.sym (addSucL_cong Mor.snd (b ∘ Mor.fst)))))
           (eqTrans
             (eqBinCong add (eqSymm (andElim2 _ _)) (eqReflEntails C (b ∘ Mor.fst)))
             (entailsTrans (andElim1 _ _)
               (entailsCong (Protop.Proof.refl _)
                 (eqSubstMap Mor.fst (a +ₙ b) natZeroT ⟫
                  eqCongTerm (binComp add Mor.fst a b) (natZeroSubst Mor.fst))
                 (entailsSubst Mor.fst h)))))
     ffElimCtx hF (((a =ₜ natZeroT) ∧ₜ (b =ₜ natZeroT)) ∘ Mor.fst))

theorem sucNeZero_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (natSucT a =ₜ natZeroT)} (hh : h.isPure = Bool.true) :
    (sucNeZero h).isPure = Bool.true :=
  have _ := isZeroPred_isPure
  by prove_pure

theorem sucInj_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (natSucT a =ₜ natSucT b)} (hh : h.isPure = Bool.true) :
    (sucInj h).isPure = Bool.true := by prove_pure

theorem addEqZero_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a +ₙ b) =ₜ natZeroT)} (hh : h.isPure = Bool.true) :
    (addEqZero h).isPure = Bool.true :=
  have _ := isZeroPred_isPure
  by prove_pure

theorem addZeroR_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (addZeroR θ a).isPure = Bool.true := by
  have _ := add_isPure
  have _ := addZeroRUniv_isPure
  prove_pure

theorem addSucR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (addSucR θ a b).isPure = Bool.true := by
  have _ := add_isPure
  have _ := addSucRUniv_isPure
  prove_pure

theorem addComm_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (addComm θ a b).isPure = Bool.true := by
  have _ := add_isPure
  have _ := addCommUniv_isPure
  prove_pure

theorem addAssoc_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (addAssoc θ a b c).isPure = Bool.true := by
  have _ := add_isPure
  have _ := addAssocUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem addCancelL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a +ₙ b) =ₜ (a +ₙ c))} (hh : h.isPure = Bool.true) :
    (addCancelL h).isPure = Bool.true := by
  have _ := add_isPure
  have _ := addCancelLUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem addCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a +ₙ c) =ₜ (b +ₙ c))} (hh : h.isPure = Bool.true) :
    (addCancelR h).isPure = Bool.true := by
  have _ := @addCancelL_isPure; have _ := @addComm_isPure
  prove_pure

theorem mulZeroR_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (mulZeroR θ a).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := mulZeroRUniv_isPure
  prove_pure

theorem mulSucR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (mulSucR θ a b).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := mulSucRUniv_isPure
  prove_pure

theorem mulComm_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (mulComm θ a b).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := mulCommUniv_isPure
  prove_pure

theorem mulDistribR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (mulDistribR θ a b c).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := mulDistribRUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulDistribL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (mulDistribL θ a b c).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := add_isPure
  have _ := mulDistribLUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulAssoc_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (mulAssoc θ a b c).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := mulAssocUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulOneL_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (mulOneL_cong a).isPure = Bool.true := by prove_pure

theorem mulOneR_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (mulOneR θ a).isPure = Bool.true := by
  have _ := mul_isPure
  have _ := mulCommUniv_isPure
  prove_pure

-- Congruence versions (`≅`) already defined via universal proofs
def mulOneSucL_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (natSucT natZeroT *ₙ a) ≅ a :=
  binCong mul (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ))) (Protop.Proof.refl a) ⟫
  mulOneL_cong a

def mulOneSucR_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (a *ₙ natSucT natZeroT) ≅ a :=
  mulComm_cong a (natSucT natZeroT) ⟫ mulOneSucL_cong a

def natNumSucc_cong {Γ : Ob} (n : Nat) :
    natNumT (Γ := Γ) (n + 1) ≅ natSucT (natNumT n) :=
  Protop.Proof.ass Mor.suc (Mor.numeral n) (Mor.bang Γ)

def natSucAsAddOneL_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    natSucT a ≅ (natSucT natZeroT +ₙ a) :=
  Protop.Proof.sym (addSucL_cong natZeroT a ⟫ Proof.compCongR Mor.suc (addZeroL_cong a))

theorem addZeroR_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (addZeroR_cong a).isPure = Bool.true := by
  have _ := add_isPure; have _ := addZeroRUniv_isPure
  prove_pure

theorem addSucR_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (addSucR_cong a b).isPure = Bool.true := by
  have _ := add_isPure; have _ := addSucRUniv_isPure
  prove_pure

theorem addComm_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (addComm_cong a b).isPure = Bool.true := by
  have _ := add_isPure; have _ := addCommUniv_isPure
  prove_pure

theorem addAssoc_cong_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (addAssoc_cong a b c).isPure = Bool.true := by
  have _ := add_isPure; have _ := addAssocUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulZeroR_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (mulZeroR_cong a).isPure = Bool.true := by
  have _ := mul_isPure; have _ := mulZeroRUniv_isPure
  prove_pure

theorem mulSucR_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (mulSucR_cong a b).isPure = Bool.true := by
  have _ := mul_isPure; have _ := add_isPure; have _ := mulSucRUniv_isPure
  prove_pure

theorem mulComm_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (mulComm_cong a b).isPure = Bool.true := by
  have _ := mul_isPure; have _ := mulCommUniv_isPure
  prove_pure

theorem mulDistribR_cong_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (mulDistribR_cong a b c).isPure = Bool.true := by
  have _ := mul_isPure; have _ := add_isPure; have _ := mulDistribRUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulDistribL_cong_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (mulDistribL_cong a b c).isPure = Bool.true := by
  have _ := mul_isPure; have _ := add_isPure; have _ := mulDistribLUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulAssoc_cong_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (mulAssoc_cong a b c).isPure = Bool.true := by
  have _ := mul_isPure; have _ := mulAssocUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

theorem mulOneR_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (mulOneR_cong a).isPure = Bool.true := by
  have _ := mul_isPure; have _ := mulCommUniv_isPure
  prove_pure

theorem mulOneSucL_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (mulOneSucL_cong a).isPure = Bool.true := by prove_pure

theorem mulOneSucR_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (mulOneSucR_cong a).isPure = Bool.true := by prove_pure

theorem natNumSucc_cong_isPure {Γ : Ob} (n : Nat) (hΓ : Γ.isPure = Bool.true) :
    (natNumSucc_cong (Γ := Γ) n).isPure = Bool.true := by prove_pure

theorem natSucAsAddOneL_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (natSucAsAddOneL_cong a).isPure = Bool.true := by prove_pure

-- ============================================================
-- 4b. Structural Commutative Semiring Normalizer (`NatPoly`)
-- ============================================================

def proofOfMorEq {X Y : Ob} {u v : X ⟶ Y} (h : u = v) : u ≅ v :=
  h ▸ Protop.Proof.refl u

theorem proofOfMorEq_isPure {X Y : Ob} {u v : X ⟶ Y}
    (hu : u.isPure = Bool.true) (h : u = v) :
    (proofOfMorEq h).isPure = Bool.true := by
  subst h
  exact Protop.Proof.refl_isPure hu

def atomsPure {Γ : Ob} : List (Γ ⟶ Ob.nat) → Bool
  | [] => true
  | a :: as => a.isPure && atomsPure as

def getAtom {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) (i : Nat) : Γ ⟶ Ob.nat :=
  match atoms, i with
  | [], _ => natZeroT
  | a :: _, 0 => a
  | _ :: as, n + 1 => getAtom as n

private theorem bool_and_fst {a b : Bool} (h : (a && b) = Bool.true) : a = Bool.true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_snd {a b : Bool} (h : (a && b) = Bool.true) : b = Bool.true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem getAtom_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (i : Nat) :
    (getAtom atoms i).isPure = Bool.true := by
  induction atoms generalizing i with
  | nil =>
    cases i <;> exact natZeroT_isPure hΓ
  | cons a as ih =>
    cases i with
    | zero => exact bool_and_fst ha
    | succ n => exact ih (bool_and_snd ha) n

inductive NatPoly {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) : Type where
  | atom (i : Nat)
  | lit (n : Nat)
  | num (n : Nat)
  | suc (e : NatPoly atoms)
  | add (e₁ e₂ : NatPoly atoms)
  | mul (e₁ e₂ : NatPoly atoms)

def natSucRec {Γ : Ob} : Nat → (Γ ⟶ Ob.nat)
  | 0 => natZeroT
  | n + 1 => natSucT (natSucRec n)

theorem natSucRec_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) (n : Nat) :
    (natSucRec (Γ := Γ) n).isPure = Bool.true := by
  induction n with
  | zero => exact natZeroT_isPure hΓ
  | succ k ih => exact natSucT_isPure ih

def natNumEqSucRec {Γ : Ob} : (n : Nat) → (natNumT (Γ := Γ) n ≅ natSucRec n)
  | 0 => Protop.Proof.refl natZeroT
  | k + 1 => natNumSucc_cong k ⟫ Proof.compCongR Mor.suc (natNumEqSucRec k)

theorem natNumEqSucRec_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) (n : Nat) :
    (natNumEqSucRec (Γ := Γ) n).isPure = Bool.true := by
  induction n with
  | zero => exact Protop.Proof.refl_isPure (natZeroT_isPure hΓ)
  | succ k ih =>
    have hk := natNumSucc_cong_isPure k hΓ
    have hrec : (natSucRec (Γ := Γ) k).isPure = Bool.true := natSucRec_isPure hΓ k
    prove_pure

def NatPoly.eval {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)} : NatPoly atoms → (Γ ⟶ Ob.nat)
  | .atom i => getAtom atoms i
  | .lit n => natSucRec n
  | .num n => natNumT n
  | .suc e => natSucT (eval e)
  | .add e₁ e₂ => eval e₁ +ₙ eval e₂
  | .mul e₁ e₂ => eval e₁ *ₙ eval e₂

theorem NatPoly.eval_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (e : NatPoly atoms) :
    e.eval.isPure = Bool.true := by
  induction e with
  | atom i => exact getAtom_isPure hΓ ha i
  | lit n => exact natSucRec_isPure hΓ n
  | num n => exact natNumT_isPure n hΓ
  | suc _ ih => exact natSucT_isPure ih
  | add _ _ ih1 ih2 => exact natAddT_isPure ih1 ih2
  | mul _ _ ih1 ih2 => exact natMulT_isPure ih1 ih2

abbrev PolyNF : Type := List (List Nat)

def evalMono {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) : List Nat → (Γ ⟶ Ob.nat)
  | [] => natSucT natZeroT
  | i :: is => getAtom atoms i *ₙ evalMono atoms is

theorem evalMono_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (m : List Nat) :
    (evalMono atoms m).isPure = Bool.true := by
  induction m with
  | nil => exact natSucT_isPure (natZeroT_isPure hΓ)
  | cons i is ih => exact natMulT_isPure (getAtom_isPure hΓ ha i) ih

def evalNF {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) : PolyNF → (Γ ⟶ Ob.nat)
  | [] => natZeroT
  | m :: ms => evalMono atoms m +ₙ evalNF atoms ms

theorem evalNF_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (p : PolyNF) :
    (evalNF atoms p).isPure = Bool.true := by
  induction p with
  | nil => exact natZeroT_isPure hΓ
  | cons m ms ih => exact natAddT_isPure (evalMono_isPure hΓ ha m) ih

def ltMono : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then ltMono xs ys else false

def leMono : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then leMono xs ys else false

def insertMono (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => match Nat.ble i j with | true => i :: j :: js | false => j :: insertMono i js

private def branchMono {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) (i j : Nat) (js : List Nat)
    (pt : Unit → ((getAtom atoms i *ₙ evalMono atoms (j :: js)) ≅ evalMono atoms (i :: j :: js)))
    (pf : Unit → ((getAtom atoms i *ₙ evalMono atoms (j :: js)) ≅ evalMono atoms (j :: insertMono i js))) :
    (b : Bool) → (Nat.ble i j = b) →
    ((getAtom atoms i *ₙ evalMono atoms (j :: js)) ≅ evalMono atoms (insertMono i (j :: js)))
  | true, h =>
    pt () ⟫ proofOfMorEq (congrArg (fun b => evalMono atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)
  | false, h =>
    pf () ⟫ proofOfMorEq (congrArg (fun b => evalMono atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)

private theorem branchMono_isPure {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat))
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true)
    (i j : Nat) (js : List Nat)
    {pt : Unit → ((getAtom atoms i *ₙ evalMono atoms (j :: js)) ≅ evalMono atoms (i :: j :: js))}
    {pf : Unit → ((getAtom atoms i *ₙ evalMono atoms (j :: js)) ≅ evalMono atoms (j :: insertMono i js))}
    (hpt : (pt ()).isPure = Bool.true) (hpf : (pf ()).isPure = Bool.true) :
    ∀ (b : Bool) (h : Nat.ble i j = b), (branchMono atoms i j js pt pf b h).isPure = Bool.true
  | true, h =>
    have _ := hpt
    have h1 := evalMono_isPure hΓ ha (i :: j :: js)
    have h2 := proofOfMorEq_isPure h1
      (congrArg (fun b => evalMono atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)
    by dsimp only [branchMono]; prove_pure
  | false, h =>
    have _ := hpf
    have h1 := evalMono_isPure hΓ ha (j :: insertMono i js)
    have h2 := proofOfMorEq_isPure h1
      (congrArg (fun b => evalMono atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)
    by dsimp only [branchMono]; prove_pure

def insertMonoProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) (i : Nat) :
    (m : List Nat) → ((getAtom atoms i *ₙ evalMono atoms m) ≅ evalMono atoms (insertMono i m))
  | [] =>
    let heq : evalMono atoms [i] = evalMono atoms (insertMono i []) := rfl
    binCong mul (Protop.Proof.refl (getAtom atoms i)) (Protop.Proof.refl (natSucT natZeroT)) ⟫
    proofOfMorEq heq
  | j :: js =>
    let a := getAtom atoms i
    let b := getAtom atoms j
    let y := evalMono atoms js
    branchMono atoms i j js
      (fun _ => Protop.Proof.refl (a *ₙ evalMono atoms (j :: js)))
      (fun _ =>
        Protop.Proof.sym (mulAssoc_cong a b y) ⟫
        binCong mul (mulComm_cong a b) (Protop.Proof.refl y) ⟫
        mulAssoc_cong b a y ⟫
        binCong mul (Protop.Proof.refl b) (insertMonoProof atoms i js))
      (Nat.ble i j) rfl

theorem insertMonoProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (i : Nat) (m : List Nat) :
    (insertMonoProof atoms i m).isPure = Bool.true := by
  induction m with
  | nil =>
    have hi := getAtom_isPure hΓ ha i
    have h1 := evalMono_isPure hΓ ha [i]
    have hc := proofOfMorEq_isPure h1 (rfl : evalMono atoms [i] = evalMono atoms (insertMono i []))
    prove_pure
  | cons j js ih =>
    have h1 := getAtom_isPure hΓ ha i
    have h2 := getAtom_isPure hΓ ha j
    have h3 := evalMono_isPure hΓ ha js
    have h4 := evalMono_isPure hΓ ha (j :: js)
    have hpt : ((fun _ : Unit => Protop.Proof.refl (getAtom atoms i *ₙ evalMono atoms (j :: js))) ()).isPure = Bool.true := by
      dsimp only; prove_pure
    have hpf : ((fun _ : Unit =>
        Protop.Proof.sym (mulAssoc_cong (getAtom atoms i) (getAtom atoms j) (evalMono atoms js)) ⟫
        binCong mul (mulComm_cong (getAtom atoms i) (getAtom atoms j)) (Protop.Proof.refl (evalMono atoms js)) ⟫
        mulAssoc_cong (getAtom atoms j) (getAtom atoms i) (evalMono atoms js) ⟫
        binCong mul (Protop.Proof.refl (getAtom atoms j)) (insertMonoProof atoms i js)) ()).isPure = Bool.true := by
      dsimp only; prove_pure
    exact branchMono_isPure atoms hΓ ha i j js hpt hpf (Nat.ble i j) rfl

def mergeMono : List Nat → List Nat → List Nat
  | [], m₂ => m₂
  | i :: is, m₂ => insertMono i (mergeMono is m₂)

def mergeMonoProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) :
    (m₁ m₂ : List Nat) → ((evalMono atoms m₁ *ₙ evalMono atoms m₂) ≅ evalMono atoms (mergeMono m₁ m₂))
  | [], m₂ => mulOneSucL_cong (evalMono atoms m₂)
  | i :: is, m₂ =>
    mulAssoc_cong (getAtom atoms i) (evalMono atoms is) (evalMono atoms m₂) ⟫
    binCong mul (Protop.Proof.refl (getAtom atoms i)) (mergeMonoProof atoms is m₂) ⟫
    insertMonoProof atoms i (mergeMono is m₂)

theorem mergeMonoProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (m₁ m₂ : List Nat) :
    (mergeMonoProof atoms m₁ m₂).isPure = Bool.true := by
  induction m₁ with
  | nil => exact mulOneSucL_cong_isPure (evalMono_isPure hΓ ha m₂)
  | cons i is ih =>
    have h1 := getAtom_isPure hΓ ha i
    have h2 := evalMono_isPure hΓ ha is
    have h3 := evalMono_isPure hΓ ha m₂
    have h4 := evalMono_isPure hΓ ha (mergeMono is m₂)
    have h5 := ih
    have h6 := insertMonoProof_isPure hΓ ha i (mergeMono is m₂)
    prove_pure

def insertNF (m : List Nat) : PolyNF → PolyNF
  | [] => [m]
  | n :: ns => match leMono m n with | true => m :: n :: ns | false => n :: insertNF m ns

private def branchNF {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) (m n : List Nat) (ns : PolyNF)
    (pt : Unit → ((evalMono atoms m +ₙ evalNF atoms (n :: ns)) ≅ evalNF atoms (m :: n :: ns)))
    (pf : Unit → ((evalMono atoms m +ₙ evalNF atoms (n :: ns)) ≅ evalNF atoms (n :: insertNF m ns))) :
    (b : Bool) → (leMono m n = b) →
    ((evalMono atoms m +ₙ evalNF atoms (n :: ns)) ≅ evalNF atoms (insertNF m (n :: ns)))
  | true, h =>
    pt () ⟫ proofOfMorEq (congrArg (fun b => evalNF atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)
  | false, h =>
    pf () ⟫ proofOfMorEq (congrArg (fun b => evalNF atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)

private theorem branchNF_isPure {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat))
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true)
    (m n : List Nat) (ns : PolyNF)
    {pt : Unit → ((evalMono atoms m +ₙ evalNF atoms (n :: ns)) ≅ evalNF atoms (m :: n :: ns))}
    {pf : Unit → ((evalMono atoms m +ₙ evalNF atoms (n :: ns)) ≅ evalNF atoms (n :: insertNF m ns))}
    (hpt : (pt ()).isPure = Bool.true) (hpf : (pf ()).isPure = Bool.true) :
    ∀ (b : Bool) (h : leMono m n = b), (branchNF atoms m n ns pt pf b h).isPure = Bool.true
  | true, h =>
    have _ := hpt
    have h1 := evalNF_isPure hΓ ha (m :: n :: ns)
    have h2 := proofOfMorEq_isPure h1
      (congrArg (fun b => evalNF atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)
    by dsimp only [branchNF]; prove_pure
  | false, h =>
    have _ := hpf
    have h1 := evalNF_isPure hΓ ha (n :: insertNF m ns)
    have h2 := proofOfMorEq_isPure h1
      (congrArg (fun b => evalNF atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)
    by dsimp only [branchNF]; prove_pure

def insertNFProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) (m : List Nat) :
    (q : PolyNF) → ((evalMono atoms m +ₙ evalNF atoms q) ≅ evalNF atoms (insertNF m q))
  | [] => Protop.Proof.refl (evalMono atoms m +ₙ natZeroT)
  | n :: ns =>
    let x := evalMono atoms m
    let y := evalMono atoms n
    let z := evalNF atoms ns
    branchNF atoms m n ns
      (fun _ => Protop.Proof.refl (x +ₙ evalNF atoms (n :: ns)))
      (fun _ =>
        Protop.Proof.sym (addAssoc_cong x y z) ⟫
        binCong add (addComm_cong x y) (Protop.Proof.refl z) ⟫
        addAssoc_cong y x z ⟫
        binCong add (Protop.Proof.refl y) (insertNFProof atoms m ns))
      (leMono m n) rfl

theorem insertNFProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (m : List Nat) (q : PolyNF) :
    (insertNFProof atoms m q).isPure = Bool.true := by
  induction q with
  | nil =>
    have h1 := natAddT_isPure (evalMono_isPure hΓ ha m) (natZeroT_isPure hΓ)
    exact Protop.Proof.refl_isPure h1
  | cons n ns ih =>
    have h1 := evalMono_isPure hΓ ha m
    have h2 := evalMono_isPure hΓ ha n
    have h3 := evalNF_isPure hΓ ha ns
    have h4 := evalNF_isPure hΓ ha (n :: ns)
    have hpt : ((fun _ : Unit => Protop.Proof.refl (evalMono atoms m +ₙ evalNF atoms (n :: ns))) ()).isPure = Bool.true := by
      dsimp only; prove_pure
    have hpf : ((fun _ : Unit =>
        Protop.Proof.sym (addAssoc_cong (evalMono atoms m) (evalMono atoms n) (evalNF atoms ns)) ⟫
        binCong add (addComm_cong (evalMono atoms m) (evalMono atoms n)) (Protop.Proof.refl (evalNF atoms ns)) ⟫
        addAssoc_cong (evalMono atoms n) (evalMono atoms m) (evalNF atoms ns) ⟫
        binCong add (Protop.Proof.refl (evalMono atoms n)) (insertNFProof atoms m ns)) ()).isPure = Bool.true := by
      dsimp only; prove_pure
    exact branchNF_isPure atoms hΓ ha m n ns hpt hpf (leMono m n) rfl

def addNF : PolyNF → PolyNF → PolyNF
  | [], q => q
  | m :: p', q => insertNF m (addNF p' q)

def addNFProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) :
    (p q : PolyNF) → ((evalNF atoms p +ₙ evalNF atoms q) ≅ evalNF atoms (addNF p q))
  | [], q => addZeroL_cong (evalNF atoms q)
  | m :: p', q =>
    addAssoc_cong (evalMono atoms m) (evalNF atoms p') (evalNF atoms q) ⟫
    binCong add (Protop.Proof.refl (evalMono atoms m)) (addNFProof atoms p' q) ⟫
    insertNFProof atoms m (addNF p' q)

theorem addNFProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (p q : PolyNF) :
    (addNFProof atoms p q).isPure = Bool.true := by
  induction p with
  | nil => exact addZeroL_cong_isPure (evalNF_isPure hΓ ha q)
  | cons m p' ih =>
    have h1 := evalMono_isPure hΓ ha m
    have h2 := evalNF_isPure hΓ ha p'
    have h3 := evalNF_isPure hΓ ha q
    have h4 := evalNF_isPure hΓ ha (addNF p' q)
    have h5 := ih
    have h6 := insertNFProof_isPure hΓ ha m (addNF p' q)
    prove_pure

def mulMonoNF (m : List Nat) : PolyNF → PolyNF
  | [] => []
  | n :: ns => insertNF (mergeMono m n) (mulMonoNF m ns)

def mulMonoNFProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) (m : List Nat) :
    (q : PolyNF) → ((evalMono atoms m *ₙ evalNF atoms q) ≅ evalNF atoms (mulMonoNF m q))
  | [] => mulZeroR_cong (evalMono atoms m)
  | n :: ns =>
    mulDistribL_cong (evalMono atoms m) (evalMono atoms n) (evalNF atoms ns) ⟫
    binCong add (mergeMonoProof atoms m n) (mulMonoNFProof atoms m ns) ⟫
    insertNFProof atoms (mergeMono m n) (mulMonoNF m ns)

theorem mulMonoNFProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (m : List Nat) (q : PolyNF) :
    (mulMonoNFProof atoms m q).isPure = Bool.true := by
  induction q with
  | nil => exact mulZeroR_cong_isPure (evalMono_isPure hΓ ha m)
  | cons n ns ih =>
    have hm := evalMono_isPure hΓ ha m
    have hn := evalMono_isPure hΓ ha n
    have hns := evalNF_isPure hΓ ha ns
    have hmm := mergeMonoProof_isPure hΓ ha m n
    have hres := evalNF_isPure hΓ ha (mulMonoNF m ns)
    have hins := insertNFProof_isPure hΓ ha (mergeMono m n) (mulMonoNF m ns)
    prove_pure

def mulNF : PolyNF → PolyNF → PolyNF
  | [], _ => []
  | m :: p', q => addNF (mulMonoNF m q) (mulNF p' q)

def mulNFProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) :
    (p q : PolyNF) → ((evalNF atoms p *ₙ evalNF atoms q) ≅ evalNF atoms (mulNF p q))
  | [], q => mulZeroL_cong (evalNF atoms q)
  | m :: p', q =>
    mulDistribR_cong (evalMono atoms m) (evalNF atoms p') (evalNF atoms q) ⟫
    binCong add (mulMonoNFProof atoms m q) (mulNFProof atoms p' q) ⟫
    addNFProof atoms (mulMonoNF m q) (mulNF p' q)

theorem mulNFProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (p q : PolyNF) :
    (mulNFProof atoms p q).isPure = Bool.true := by
  induction p with
  | nil => exact mulZeroL_cong_isPure (evalNF_isPure hΓ ha q)
  | cons m p' ih =>
    have hm := evalMono_isPure hΓ ha m
    have hp' := evalNF_isPure hΓ ha p'
    have hq := evalNF_isPure hΓ ha q
    have hmul := mulMonoNFProof_isPure hΓ ha m q
    have hrec := ih
    have hadd := addNFProof_isPure hΓ ha (mulMonoNF m q) (mulNF p' q)
    prove_pure

def litNF : Nat → PolyNF
  | 0 => []
  | n + 1 => [] :: litNF n

def litNFProof {Γ : Ob} (atoms : List (Γ ⟶ Ob.nat)) :
    (n : Nat) → (natSucRec (Γ := Γ) n ≅ evalNF atoms (litNF n))
  | 0 => Protop.Proof.refl natZeroT
  | n + 1 =>
    natSucAsAddOneL_cong (natSucRec n) ⟫
    binCong add (Protop.Proof.refl (natSucT natZeroT)) (litNFProof atoms n)

theorem litNFProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (n : Nat) :
    (litNFProof atoms n).isPure = Bool.true := by
  induction n with
  | zero => exact Protop.Proof.refl_isPure (natZeroT_isPure hΓ)
  | succ k ih =>
    have h1 := natSucRec_isPure hΓ k
    have h2 := natSucT_isPure (natZeroT_isPure hΓ)
    prove_pure

def normNF {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)} : NatPoly atoms → PolyNF
  | .atom i => [[i]]
  | .lit n => litNF n
  | .num n => litNF n
  | .suc e => addNF [[]] (normNF e)
  | .add e₁ e₂ => addNF (normNF e₁) (normNF e₂)
  | .mul e₁ e₂ => mulNF (normNF e₁) (normNF e₂)

def normProof {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)} :
    (e : NatPoly atoms) → (e.eval ≅ evalNF atoms (normNF e))
  | .atom i =>
    Protop.Proof.sym (mulOneSucR_cong (getAtom atoms i)) ⟫
    Protop.Proof.sym (addZeroR_cong (getAtom atoms i *ₙ natSucT natZeroT))
  | .lit n => litNFProof atoms n
  | .num n => natNumEqSucRec n ⟫ litNFProof atoms n
  | .suc e =>
    natSucAsAddOneL_cong e.eval ⟫
    binCong add (Protop.Proof.sym (addZeroR_cong (natSucT natZeroT))) (normProof e) ⟫
    addNFProof atoms [[]] (normNF e)
  | .add e₁ e₂ =>
    binCong add (normProof e₁) (normProof e₂) ⟫
    addNFProof atoms (normNF e₁) (normNF e₂)
  | .mul e₁ e₂ =>
    binCong mul (normProof e₁) (normProof e₂) ⟫
    mulNFProof atoms (normNF e₁) (normNF e₂)

theorem normProof_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true) (e : NatPoly atoms) :
    (normProof e).isPure = Bool.true := by
  induction e with
  | atom i =>
    have hi := getAtom_isPure hΓ ha i
    prove_pure
  | lit n => exact litNFProof_isPure hΓ n
  | num n =>
    have h1 := natNumEqSucRec_isPure hΓ n
    have h2 := litNFProof_isPure (atoms := atoms) hΓ n
    have h3 := natSucRec_isPure hΓ n
    prove_pure
  | suc e ih =>
    have he := NatPoly.eval_isPure hΓ ha e
    have h1 := evalNF_isPure hΓ ha [[]]
    have h2 := evalNF_isPure hΓ ha (normNF e)
    have hadd := addNFProof_isPure hΓ ha [[]] (normNF e)
    prove_pure
  | add e₁ e₂ ih1 ih2 =>
    have hadd := addNFProof_isPure hΓ ha (normNF e₁) (normNF e₂)
    prove_pure
  | mul e₁ e₂ ih1 ih2 =>
    have hmul := mulNFProof_isPure hΓ ha (normNF e₁) (normNF e₂)
    prove_pure

def natPolyEq {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (e₁ e₂ : NatPoly atoms) (h : normNF e₁ = normNF e₂ := by rfl) :
    e₁.eval ≅ e₂.eval :=
  Protop.Proof.delay fun () =>
    normProof e₁ ⟫ proofOfMorEq (congrArg (evalNF atoms) h) ⟫ Protop.Proof.sym (normProof e₂)

def natPolyEntails {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)} (θ : Pred Γ)
    (e₁ e₂ : NatPoly atoms) (h : normNF e₁ = normNF e₂ := by rfl) :
    θ ⊢ₜ (e₁.eval =ₜ e₂.eval) :=
  entailsOfValid θ (eqOfProof (natPolyEq e₁ e₂ h))

def natPolyValid {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (e₁ e₂ : NatPoly atoms) (h : normNF e₁ = normNF e₂ := by rfl) :
    Valid (e₁.eval =ₜ e₂.eval) :=
  eqOfProof (natPolyEq e₁ e₂ h)

theorem natPolyEq_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true)
    (e₁ e₂ : NatPoly atoms) (h : normNF e₁ = normNF e₂) :
    (natPolyEq e₁ e₂ h).isPure = Bool.true := by
  have h1 := normProof_isPure hΓ ha e₁
  have h2 := normProof_isPure hΓ ha e₂
  have hnf := evalNF_isPure hΓ ha (normNF e₁)
  have hm := proofOfMorEq_isPure hnf (congrArg (evalNF atoms) h)
  exact Protop.Proof.delay_isPure (by prove_pure)

theorem natPolyEntails_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)} {θ : Pred Γ}
    (hΓ : Γ.isPure = Bool.true) (hθ : θ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true)
    (e₁ e₂ : NatPoly atoms) (h : normNF e₁ = normNF e₂) :
    (natPolyEntails θ e₁ e₂ h).isPure = Bool.true :=
  have _ := natPolyEq_isPure hΓ ha e₁ e₂ h
  by prove_pure

theorem natPolyValid_isPure {Γ : Ob} {atoms : List (Γ ⟶ Ob.nat)}
    (hΓ : Γ.isPure = Bool.true) (ha : atomsPure atoms = Bool.true)
    (e₁ e₂ : NatPoly atoms) (h : normNF e₁ = normNF e₂) :
    (natPolyValid e₁ e₂ h).isPure = Bool.true :=
  have _ := natPolyEq_isPure hΓ ha e₁ e₂ h
  by prove_pure

theorem atomsPure_nil {Γ : Ob} : atomsPure (Γ := Γ) [] = Bool.true := rfl

private theorem bool_and_intro_p : ∀ {a b : Bool}, a = Bool.true → b = Bool.true → (a && b) = Bool.true
  | true, true, _, _ => rfl
  | false, _, h, _ => Bool.noConfusion h
  | _, false, _, h => Bool.noConfusion h

theorem atomsPure_cons {Γ : Ob} {a : Γ ⟶ Ob.nat} {as : List (Γ ⟶ Ob.nat)}
    (ha : a.isPure = Bool.true) (has : atomsPure as = Bool.true) :
    atomsPure (a :: as) = Bool.true :=
  bool_and_intro_p ha has

def natPoly1 {Γ : Ob} (a : Γ ⟶ Ob.nat) (e₁ e₂ : NatPoly [a])
    (h : normNF e₁ = normNF e₂ := by rfl) : e₁.eval ≅ e₂.eval :=
  natPolyEq e₁ e₂ h

def natPoly2 {Γ : Ob} (a b : Γ ⟶ Ob.nat) (e₁ e₂ : NatPoly [a, b])
    (h : normNF e₁ = normNF e₂ := by rfl) : e₁.eval ≅ e₂.eval :=
  natPolyEq e₁ e₂ h

def natPoly3 {Γ : Ob} (a b c : Γ ⟶ Ob.nat) (e₁ e₂ : NatPoly [a, b, c])
    (h : normNF e₁ = normNF e₂ := by rfl) : e₁.eval ≅ e₂.eval :=
  natPolyEq e₁ e₂ h

def natPoly4 {Γ : Ob} (a b c d : Γ ⟶ Ob.nat) (e₁ e₂ : NatPoly [a, b, c, d])
    (h : normNF e₁ = normNF e₂ := by rfl) : e₁.eval ≅ e₂.eval :=
  natPolyEq e₁ e₂ h

theorem natPoly1_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} {e₁ e₂ : NatPoly [a]}
    {h : normNF e₁ = normNF e₂} (ha : a.isPure = Bool.true) :
    (natPoly1 a e₁ e₂ h).isPure = Bool.true :=
  natPolyEq_isPure (Ob.dom_isPure_of_mor ha) (atomsPure_cons ha atomsPure_nil) e₁ e₂ h

theorem natPoly2_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat} {e₁ e₂ : NatPoly [a, b]}
    {h : normNF e₁ = normNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natPoly2 a b e₁ e₂ h).isPure = Bool.true :=
  natPolyEq_isPure (Ob.dom_isPure_of_mor ha)
    (atomsPure_cons ha (atomsPure_cons hb atomsPure_nil)) e₁ e₂ h

theorem natPoly3_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat} {e₁ e₂ : NatPoly [a, b, c]}
    {h : normNF e₁ = normNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (natPoly3 a b c e₁ e₂ h).isPure = Bool.true :=
  natPolyEq_isPure (Ob.dom_isPure_of_mor ha)
    (atomsPure_cons ha (atomsPure_cons hb (atomsPure_cons hc atomsPure_nil))) e₁ e₂ h

theorem natPoly4_isPure {Γ : Ob} {a b c d : Γ ⟶ Ob.nat} {e₁ e₂ : NatPoly [a, b, c, d]}
    {h : normNF e₁ = normNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (natPoly4 a b c d e₁ e₂ h).isPure = Bool.true :=
  natPolyEq_isPure (Ob.dom_isPure_of_mor ha)
    (atomsPure_cons ha (atomsPure_cons hb (atomsPure_cons hc (atomsPure_cons hd atomsPure_nil))))
    e₁ e₂ h

def iffIntroValid {Γ : Ob} {φ ψ : Pred Γ}
    (h₁ : φ ⊢ₜ ψ) (h₂ : ψ ⊢ₜ φ) : Valid (φ ⇔ₜ ψ) :=
  andIntroValid (impIntroValid h₁) (impIntroValid h₂)

theorem iffIntroValid_isPure {Γ : Ob} {φ ψ : Pred Γ}
    {h₁ : φ ⊢ₜ ψ} {h₂ : ψ ⊢ₜ φ}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (iffIntroValid h₁ h₂).isPure = Bool.true := by prove_pure

def forallInst {Γ Δ X : Ob} {θ : Pred Δ} {φ : Pred (Γ ×ₜ X)} {σ : Δ ⟶ Γ}
    (h : θ ⊢ₜ (forallₜ φ ∘ σ)) (t : Δ ⟶ X) : θ ⊢ₜ (φ ∘ Mor.pair σ t) :=
  let h1 := entailsCong (Protop.Proof.refl θ) (forallSubst σ φ) h
  let h2 := forallElim h1 t
  let eq : ((φ ∘ (σ ×ₘ Mor.id)) ∘ Mor.pair Mor.id t) ≅ (φ ∘ Mor.pair σ t) :=
    Protop.Proof.ass φ (σ ×ₘ Mor.id) (Mor.pair Mor.id t) ⟫
    Proof.compCongR φ
      (Proof.prodMapPair σ Mor.id Mor.id t ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId σ) (Protop.Proof.leftId t))
  entailsCong (Protop.Proof.refl θ) eq h2

theorem forallInst_isPure {Γ Δ X : Ob} {θ : Pred Δ} {φ : Pred (Γ ×ₜ X)} {σ : Δ ⟶ Γ}
    {h : θ ⊢ₜ (forallₜ φ ∘ σ)} {t : Δ ⟶ X}
    (hh : h.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (forallInst h t).isPure = Bool.true := by prove_pure

def natInd2Valid {R : Pred (Ob.nat ×ₜ Ob.nat)}
    (h0 : Valid (R ∘ Mor.pair natZeroT Mor.id))
    (hs : (forallₜ R ∘ Mor.fst) ⊢ₜ (R ∘ (Mor.suc ×ₘ Mor.id))) :
    Valid R :=
  let P : Pred Ob.nat := forallₜ R
  let zEq : (R ∘ (Mor.zero ×ₘ Mor.id (X := Ob.nat))) ≅ ((R ∘ Mor.pair natZeroT Mor.id) ∘ Mor.snd) :=
    Proof.compCongR R
      (Protop.Proof.pairCong
         (Proof.compCongR Mor.zero
            (Protop.Proof.term (Mor.fst : (Ob.top ×ₜ Ob.nat) ⟶ Ob.top) (Mor.bang (Ob.top ×ₜ Ob.nat)) ⟫
             Protop.Proof.sym (Proof.bangComp Mor.snd)) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.zero (Mor.bang Ob.nat) Mor.snd))
         (Protop.Proof.refl (Mor.id ∘ Mor.snd)) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp natZeroT Mor.id Mor.snd)) ⟫
    Protop.Proof.sym (Protop.Proof.ass R (Mor.pair natZeroT Mor.id) Mor.snd)
  let hP0 : Valid (P ∘ Mor.zero) :=
    validCong (Protop.Proof.sym (forallSubst Mor.zero R))
      (forallIntroValid (validCong (Protop.Proof.sym zEq) (validSubst Mor.snd h0)))
  let hPS : P ⊢ₜ (P ∘ Mor.suc) :=
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym (forallSubst Mor.suc R)) (forallIntro hs)
  let hAll : Valid P := natIndClosed hP0 hPS
  let ctx := Ob.nat ×ₜ Ob.nat
  let hPair : (R ∘ Mor.pair (Mor.fst : ctx ⟶ Ob.nat) Mor.snd) ≅ R :=
    Proof.compCongR R Proof.pairEta ⟫ Protop.Proof.rightId R
  validOfTt (entailsCong (Protop.Proof.refl (tt (Γ := ctx))) hPair
    (forallInst (entailsOfValid (tt (Γ := ctx)) (validSubst Mor.fst hAll)) Mor.snd))

theorem natInd2Valid_isPure {R : Pred (Ob.nat ×ₜ Ob.nat)}
    {h0 : Valid (R ∘ Mor.pair natZeroT Mor.id)}
    {hs : (forallₜ R ∘ Mor.fst) ⊢ₜ (R ∘ (Mor.suc ×ₘ Mor.id))}
    (hh0 : h0.isPure = Bool.true) (hhs : hs.isPure = Bool.true) :
    (natInd2Valid h0 hs).isPure = Bool.true := by prove_pure

-- ============================================================
-- 5. Monus Laws
-- ============================================================

private def monusZeroLUniv :
    (natZeroT (Γ := Ob.nat) -ₙ Mor.id) ≅ natZeroT := Protop.Proof.delay fun () =>
  let Γ := Ob.nat
  let φ : Pred (Γ ×ₜ Ob.nat) := (natZeroT -ₙ Mor.snd) =ₜ natZeroT
  let p0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ p0) :=
    let eq : (φ ∘ p0) ≅ (natZeroT =ₜ natZeroT) :=
      eqSubstMap p0 (natZeroT -ₙ Mor.snd) natZeroT ⟫
      eqCongTerm
        (binComp monus p0 natZeroT Mor.snd ⟫
         binCong monus (natZeroSubst p0) (Protop.Proof.pair2 Mor.id natZeroT) ⟫
         monusZeroR_cong natZeroT)
        (natZeroSubst p0)
    entailsOfValid _ (validCong (Protop.Proof.sym eq) (eqRefl natZeroT))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let lhsEq : ((natZeroT -ₙ Mor.snd) ∘ m) ≅ natPredT (natZeroT -ₙ Mor.snd) :=
      binComp monus m natZeroT Mor.snd ⟫
      binCong monus (natZeroSubst m) (Proof.sndProdMap Mor.id Mor.suc) ⟫
      monusSucR_cong natZeroT Mor.snd
    let goalEq : (φ ∘ m) ≅ (natPredT (natZeroT -ₙ Mor.snd) =ₜ natZeroT) :=
      eqSubstMap m (natZeroT -ₙ Mor.snd) natZeroT ⟫ eqCongTerm lhsEq (natZeroSubst m)
    let ih := andElim2 (tt (Γ := Γ) ∘ Mor.fst) φ
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym goalEq)
      (eqTrans (eqCong predRaw ih) (entailsOfValid _ (eqOfProof predZero_cong)))
  let pA := Mor.pair Mor.id (Mor.id (X := Γ))
  let hSub : (φ ∘ pA) ≅ ((natZeroT -ₙ Mor.id) =ₜ natZeroT) :=
    eqSubstMap pA (natZeroT -ₙ Mor.snd) natZeroT ⟫
    eqCongTerm (binComp monus pA natZeroT Mor.snd ⟫ binCong monus (natZeroSubst pA) (Protop.Proof.pair2 Mor.id Mor.id))
      (natZeroSubst pA)
  proofOfTtEq (entailsCong (Protop.Proof.refl _) hSub (natIndAt φ hz hs Mor.id))

private theorem monusZeroLUniv_isPure : monusZeroLUniv.isPure = Bool.true := by
  have _ := monus_isPure
  have _ := predRaw_isPure
  prove_pure

def monusZeroL_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (natZeroT -ₙ a) ≅ natZeroT :=
  Protop.Proof.sym (binComp monus a natZeroT Mor.id ⟫ binCong monus (natZeroSubst a) (Protop.Proof.leftId a)) ⟫
  Proof.compCongL monusZeroLUniv a ⟫
  natZeroSubst a

theorem monusZeroL_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (monusZeroL_cong a).isPure = Bool.true := by
  have _ := monus_isPure
  have _ := monusZeroLUniv_isPure
  prove_pure

private def predMonusSwapUniv :
    natPredT (Mor.fst (X := Ob.nat) (Y := Ob.nat) -ₙ Mor.snd) ≅
    (natPredT (Mor.fst (X := Ob.nat) (Y := Ob.nat)) -ₙ Mor.snd) := Protop.Proof.delay fun () =>
  let Γ := Ob.nat ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd
  let a' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := a ∘ Mor.fst
  let φ : Pred (Γ ×ₜ Ob.nat) := natPredT (a' -ₙ Mor.snd) =ₜ (natPredT a' -ₙ Mor.snd)
  let p0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  let ha0 : (a' ∘ p0) ≅ a :=
    Protop.Proof.ass a Mor.fst p0 ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId a
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ p0) :=
    let hL : (natPredT (a' -ₙ Mor.snd) ∘ p0) ≅ natPredT a :=
      Protop.Proof.ass predRaw (a' -ₙ Mor.snd) p0 ⟫
      Proof.compCongR predRaw
        (binComp monus p0 a' Mor.snd ⟫ binCong monus ha0 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ monusZeroR_cong a)
    let hR : ((natPredT a' -ₙ Mor.snd) ∘ p0) ≅ natPredT a :=
      binComp monus p0 (natPredT a') Mor.snd ⟫
      binCong monus (Protop.Proof.ass predRaw a' p0 ⟫ Proof.compCongR predRaw ha0) (Protop.Proof.pair2 Mor.id natZeroT) ⟫
      monusZeroR_cong (natPredT a)
    entailsOfValid _ (validCong (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL hR)) (eqRefl (natPredT a)))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let ha' : (a' ∘ m) ≅ a' :=
      Protop.Proof.ass a Mor.fst m ⟫ Proof.compCongR a (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hL : (natPredT (a' -ₙ Mor.snd) ∘ m) ≅ natPredT (natPredT (a' -ₙ Mor.snd)) :=
      Protop.Proof.ass predRaw (a' -ₙ Mor.snd) m ⟫
      Proof.compCongR predRaw
        (binComp monus m a' Mor.snd ⟫ binCong monus ha' (Proof.sndProdMap Mor.id Mor.suc) ⟫ monusSucR_cong a' Mor.snd)
    let hR : ((natPredT a' -ₙ Mor.snd) ∘ m) ≅ natPredT (natPredT a' -ₙ Mor.snd) :=
      binComp monus m (natPredT a') Mor.snd ⟫
      binCong monus (Protop.Proof.ass predRaw a' m ⟫ Proof.compCongR predRaw ha') (Proof.sndProdMap Mor.id Mor.suc) ⟫
      monusSucR_cong (natPredT a') Mor.snd
    let ih := andElim2 (tt (Γ := Γ) ∘ Mor.fst) φ
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm hL hR))
      (eqCong predRaw ih)
  let pB := Mor.pair Mor.id b
  let haB : (a' ∘ pB) ≅ a :=
    Protop.Proof.ass a Mor.fst pB ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id b) ⟫ Protop.Proof.rightId a
  let hSub : (φ ∘ pB) ≅ (natPredT (a -ₙ b) =ₜ (natPredT a -ₙ b)) :=
    eqSubstMap pB _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass predRaw (a' -ₙ Mor.snd) pB ⟫
       Proof.compCongR predRaw (binComp monus pB a' Mor.snd ⟫ binCong monus haB (Protop.Proof.pair2 Mor.id b)))
      (binComp monus pB (natPredT a') Mor.snd ⟫
       binCong monus (Protop.Proof.ass predRaw a' pB ⟫ Proof.compCongR predRaw haB) (Protop.Proof.pair2 Mor.id b))
  proofOfTtEq (entailsCong (Protop.Proof.refl _) hSub (natIndAt φ hz hs b))

private theorem predMonusSwapUniv_isPure : predMonusSwapUniv.isPure = Bool.true := by
  have _ := predRaw_isPure
  have _ := monus_isPure
  prove_pure

def predMonusSwap_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    natPredT (a -ₙ b) ≅ (natPredT a -ₙ b) :=
  let m := Mor.pair a b
  let hL : (natPredT (Mor.fst -ₙ Mor.snd) ∘ m) ≅ natPredT (a -ₙ b) :=
    Protop.Proof.ass predRaw (Mor.fst -ₙ Mor.snd) m ⟫
    Proof.compCongR predRaw (binComp monus m Mor.fst Mor.snd ⟫ binCong monus (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  let hR : ((natPredT Mor.fst -ₙ Mor.snd) ∘ m) ≅ (natPredT a -ₙ b) :=
    binComp monus m (natPredT Mor.fst) Mor.snd ⟫
    binCong monus (Protop.Proof.ass predRaw Mor.fst m ⟫ Proof.compCongR predRaw (Protop.Proof.pair1 a b)) (Protop.Proof.pair2 a b)
  Protop.Proof.sym hL ⟫ Proof.compCongL predMonusSwapUniv m ⟫ hR

theorem predMonusSwap_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (predMonusSwap_cong a b).isPure = Bool.true := by
  have _ := predRaw_isPure
  have _ := monus_isPure
  have _ := predMonusSwapUniv_isPure
  prove_pure

def monusSucSuc_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (natSucT a -ₙ natSucT b) ≅ (a -ₙ b) :=
  monusSucR_cong (natSucT a) b ⟫
  predMonusSwap_cong (natSucT a) b ⟫
  binCong monus (predSuc_cong a) (Protop.Proof.refl b)

theorem monusSucSuc_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (monusSucSuc_cong a b).isPure = Bool.true := by prove_pure

private def monusSelfUniv :
    (Mor.id (X := Ob.nat) -ₙ Mor.id) ≅ natZeroT := Protop.Proof.delay fun () =>
  let Γ := Ob.nat
  let φ : Pred (Γ ×ₜ Ob.nat) := (Mor.snd -ₙ Mor.snd) =ₜ natZeroT
  let p0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ p0) :=
    let eq : (φ ∘ p0) ≅ (natZeroT =ₜ natZeroT) :=
      eqSubstMap p0 _ _ ⟫
      eqCongTerm (binComp monus p0 Mor.snd Mor.snd ⟫
        binCong monus (Protop.Proof.pair2 Mor.id natZeroT) (Protop.Proof.pair2 Mor.id natZeroT) ⟫
        monusZeroR_cong natZeroT) (natZeroSubst p0)
    entailsOfValid _ (validCong (Protop.Proof.sym eq) (eqRefl natZeroT))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let lhsEq : ((Mor.snd -ₙ Mor.snd) ∘ m) ≅ (Mor.snd -ₙ Mor.snd) :=
      binComp monus m Mor.snd Mor.snd ⟫
      binCong monus (Proof.sndProdMap Mor.id Mor.suc) (Proof.sndProdMap Mor.id Mor.suc) ⟫
      monusSucSuc_cong Mor.snd Mor.snd
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm lhsEq (natZeroSubst m)))
      (andElim2 (tt (Γ := Γ) ∘ Mor.fst) φ)
  let pA := Mor.pair Mor.id (Mor.id (X := Γ))
  let hSub : (φ ∘ pA) ≅ ((Mor.id -ₙ Mor.id) =ₜ natZeroT) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm (binComp monus pA Mor.snd Mor.snd ⟫ binCong monus (Protop.Proof.pair2 Mor.id Mor.id) (Protop.Proof.pair2 Mor.id Mor.id))
      (natZeroSubst pA)
  proofOfTtEq (entailsCong (Protop.Proof.refl _) hSub (natIndAt φ hz hs Mor.id))

private theorem monusSelfUniv_isPure : monusSelfUniv.isPure = Bool.true := by
  have _ := monus_isPure
  prove_pure

def monusSelf_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (a -ₙ a) ≅ natZeroT :=
  Protop.Proof.sym (binComp monus a Mor.id Mor.id ⟫ binCong monus (Protop.Proof.leftId a) (Protop.Proof.leftId a)) ⟫
  Proof.compCongL monusSelfUniv a ⟫
  natZeroSubst a

theorem monusSelf_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (monusSelf_cong a).isPure = Bool.true := by
  have _ := monus_isPure
  have _ := monusSelfUniv_isPure
  prove_pure

private def monusAddCancelUniv :
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) +ₙ Mor.snd) -ₙ Mor.fst) ≅ Mor.snd := Protop.Proof.delay fun () =>
  let Γ := Ob.nat ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd
  let b' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred (Γ ×ₜ Ob.nat) := ((Mor.snd +ₙ b') -ₙ Mor.snd) =ₜ b'
  let p0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  let hb0 : (b' ∘ p0) ≅ b :=
    Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId b
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ p0) :=
    let hL : (((Mor.snd +ₙ b') -ₙ Mor.snd) ∘ p0) ≅ b :=
      binComp monus p0 (Mor.snd +ₙ b') Mor.snd ⟫
      binCong monus
        (binComp add p0 Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id natZeroT) hb0 ⟫ addZeroL_cong b)
        (Protop.Proof.pair2 Mor.id natZeroT) ⟫
      monusZeroR_cong b
    entailsOfValid _ (validCong (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL hb0)) (eqRefl b))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫ Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hL : (((Mor.snd +ₙ b') -ₙ Mor.snd) ∘ m) ≅ ((Mor.snd +ₙ b') -ₙ Mor.snd) :=
      binComp monus m (Mor.snd +ₙ b') Mor.snd ⟫
      binCong monus
        (binComp add m Mor.snd b' ⟫ binCong add (Proof.sndProdMap Mor.id Mor.suc) hb' ⟫ addSucL_cong Mor.snd b')
        (Proof.sndProdMap Mor.id Mor.suc) ⟫
      monusSucSuc_cong (Mor.snd +ₙ b') Mor.snd
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm hL hb'))
      (andElim2 (tt (Γ := Γ) ∘ Mor.fst) φ)
  let pA := Mor.pair Mor.id a
  let hbA : (b' ∘ pA) ≅ b :=
    Protop.Proof.ass b Mor.fst pA ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id a) ⟫
    Protop.Proof.rightId b
  let hSub : (φ ∘ pA) ≅ (((a +ₙ b) -ₙ a) =ₜ b) :=
    eqSubstMap pA _ _ ⟫
    eqCongTerm
      (binComp monus pA (Mor.snd +ₙ b') Mor.snd ⟫
       binCong monus (binComp add pA Mor.snd b' ⟫ binCong add (Protop.Proof.pair2 Mor.id a) hbA)
         (Protop.Proof.pair2 Mor.id a))
      hbA
  proofOfTtEq (entailsCong (Protop.Proof.refl _) hSub (natIndAt φ hz hs a))

private theorem monusAddCancelUniv_isPure : monusAddCancelUniv.isPure = Bool.true := by
  have _ := monus_isPure
  have _ := add_isPure
  prove_pure

def monusAddCancel_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    ((a +ₙ b) -ₙ a) ≅ b :=
  let m := Mor.pair a b
  let hL : (((Mor.fst +ₙ Mor.snd) -ₙ Mor.fst) ∘ m) ≅ ((a +ₙ b) -ₙ a) :=
    binComp monus m (Mor.fst +ₙ Mor.snd) Mor.fst ⟫
    binCong monus
      (binComp add m Mor.fst Mor.snd ⟫ binCong add (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
      (Protop.Proof.pair1 a b)
  Protop.Proof.sym hL ⟫ Proof.compCongL monusAddCancelUniv m ⟫ Protop.Proof.pair2 a b

theorem monusAddCancel_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (monusAddCancel_cong a b).isPure = Bool.true := by
  have _ := monus_isPure
  have _ := add_isPure
  have _ := monusAddCancelUniv_isPure
  prove_pure

private def monusAddAssocUniv :
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) -ₙ
      (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) -ₙ
     Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) ≅
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) -ₙ
      ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
       Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  let a' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := a ∘ Mor.fst
  let b' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred (Γ ×ₜ Ob.nat) := ((a' -ₙ b') -ₙ Mor.snd) =ₜ (a' -ₙ (b' +ₙ Mor.snd))
  let p0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  let ha0 : (a' ∘ p0) ≅ a :=
    Protop.Proof.ass a Mor.fst p0 ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId a
  let hb0 : (b' ∘ p0) ≅ b :=
    Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId b
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ p0) :=
    let hL : (((a' -ₙ b') -ₙ Mor.snd) ∘ p0) ≅ (a -ₙ b) :=
      binComp monus p0 (a' -ₙ b') Mor.snd ⟫
      binCong monus (binComp monus p0 a' b' ⟫ binCong monus ha0 hb0) (Protop.Proof.pair2 Mor.id natZeroT) ⟫
      monusZeroR_cong (a -ₙ b)
    let hR : ((a' -ₙ (b' +ₙ Mor.snd)) ∘ p0) ≅ (a -ₙ b) :=
      binComp monus p0 a' (b' +ₙ Mor.snd) ⟫
      binCong monus ha0
        (binComp add p0 b' Mor.snd ⟫ binCong add hb0 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ addZeroR_cong b)
    entailsOfValid _ (validCong (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL hR)) (eqRefl (a -ₙ b)))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let ha' : (a' ∘ m) ≅ a' :=
      Protop.Proof.ass a Mor.fst m ⟫ Proof.compCongR a (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫ Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hL : (((a' -ₙ b') -ₙ Mor.snd) ∘ m) ≅ natPredT ((a' -ₙ b') -ₙ Mor.snd) :=
      binComp monus m (a' -ₙ b') Mor.snd ⟫
      binCong monus (binComp monus m a' b' ⟫ binCong monus ha' hb') (Proof.sndProdMap Mor.id Mor.suc) ⟫
      monusSucR_cong (a' -ₙ b') Mor.snd
    let hR : ((a' -ₙ (b' +ₙ Mor.snd)) ∘ m) ≅ natPredT (a' -ₙ (b' +ₙ Mor.snd)) :=
      binComp monus m a' (b' +ₙ Mor.snd) ⟫
      binCong monus ha'
        (binComp add m b' Mor.snd ⟫ binCong add hb' (Proof.sndProdMap Mor.id Mor.suc) ⟫ addSucR_cong b' Mor.snd) ⟫
      monusSucR_cong a' (b' +ₙ Mor.snd)
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm hL hR))
      (eqCong predRaw (andElim2 _ φ))
  let pC := Mor.pair Mor.id c
  let haC : (a' ∘ pC) ≅ a :=
    Protop.Proof.ass a Mor.fst pC ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId a
  let hbC : (b' ∘ pC) ≅ b :=
    Protop.Proof.ass b Mor.fst pC ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId b
  let hSub : (φ ∘ pC) ≅ (((a -ₙ b) -ₙ c) =ₜ (a -ₙ (b +ₙ c))) :=
    eqSubstMap pC _ _ ⟫
    eqCongTerm
      (binComp monus pC (a' -ₙ b') Mor.snd ⟫
       binCong monus (binComp monus pC a' b' ⟫ binCong monus haC hbC) (Protop.Proof.pair2 Mor.id c))
      (binComp monus pC a' (b' +ₙ Mor.snd) ⟫
       binCong monus haC (binComp add pC b' Mor.snd ⟫ binCong add hbC (Protop.Proof.pair2 Mor.id c)))
  proofOfTtEq (entailsCong (Protop.Proof.refl _) hSub (natIndAt φ hz hs c))

private theorem monusAddAssocUniv_isPure : monusAddAssocUniv.isPure = Bool.true := by
  have _ := monus_isPure
  have _ := add_isPure
  have _ := predRaw_isPure
  prove_pure

def monusAddAssoc_cong {Γ : Ob} (a b c : Γ ⟶ Ob.nat) :
    ((a -ₙ b) -ₙ c) ≅ (a -ₙ (b +ₙ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((((Mor.fst ∘ Mor.fst) -ₙ (Mor.snd ∘ Mor.fst)) -ₙ Mor.snd) ∘ m) ≅ ((a -ₙ b) -ₙ c) :=
    binComp monus m ((Mor.fst ∘ Mor.fst) -ₙ (Mor.snd ∘ Mor.fst)) Mor.snd ⟫
    binCong monus
      (binComp monus m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
       binCong monus (natProj3_1 a b c) (natProj3_2 a b c))
      (natProj3_3 a b c)
  let p2 : (((Mor.fst ∘ Mor.fst) -ₙ ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)) ∘ m) ≅ (a -ₙ (b +ₙ c)) :=
    binComp monus m (Mor.fst ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd) ⟫
    binCong monus (natProj3_1 a b c)
      (binComp add m (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       binCong add (natProj3_2 a b c) (natProj3_3 a b c))
  Protop.Proof.sym p1 ⟫ Proof.compCongL monusAddAssocUniv m ⟫ p2

theorem monusAddAssoc_cong_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (monusAddAssoc_cong a b c).isPure = Bool.true := by
  have _ := monus_isPure
  have _ := add_isPure
  have _ := monusAddAssocUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

private def monusAddRightUniv :
    (((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
      Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) -ₙ
      ((Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) +ₙ
       Mor.snd (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) ≅
    ((Mor.fst (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat)) -ₙ
      (Mor.snd (X := Ob.nat) (Y := Ob.nat) ∘ Mor.fst (X := Ob.nat ×ₜ Ob.nat) (Y := Ob.nat))) := Protop.Proof.delay fun () =>
  let Γ := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c : Γ ⟶ Ob.nat := Mor.snd
  let a' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := a ∘ Mor.fst
  let b' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := b ∘ Mor.fst
  let φ : Pred (Γ ×ₜ Ob.nat) := ((a' +ₙ Mor.snd) -ₙ (b' +ₙ Mor.snd)) =ₜ (a' -ₙ b')
  let p0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  let ha0 : (a' ∘ p0) ≅ a :=
    Protop.Proof.ass a Mor.fst p0 ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId a
  let hb0 : (b' ∘ p0) ≅ b :=
    Protop.Proof.ass b Mor.fst p0 ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id natZeroT) ⟫
    Protop.Proof.rightId b
  let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ p0) :=
    let hL : (((a' +ₙ Mor.snd) -ₙ (b' +ₙ Mor.snd)) ∘ p0) ≅ (a -ₙ b) :=
      binComp monus p0 (a' +ₙ Mor.snd) (b' +ₙ Mor.snd) ⟫
      binCong monus
        (binComp add p0 a' Mor.snd ⟫ binCong add ha0 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ addZeroR_cong a)
        (binComp add p0 b' Mor.snd ⟫ binCong add hb0 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ addZeroR_cong b)
    let hR : ((a' -ₙ b') ∘ p0) ≅ (a -ₙ b) :=
      binComp monus p0 a' b' ⟫ binCong monus ha0 hb0
    entailsOfValid _ (validCong (Protop.Proof.sym (eqSubstMap p0 _ _ ⟫ eqCongTerm hL hR)) (eqRefl (a -ₙ b)))
  let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let ha' : (a' ∘ m) ≅ a' :=
      Protop.Proof.ass a Mor.fst m ⟫ Proof.compCongR a (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hb' : (b' ∘ m) ≅ b' :=
      Protop.Proof.ass b Mor.fst m ⟫ Proof.compCongR b (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hL : (((a' +ₙ Mor.snd) -ₙ (b' +ₙ Mor.snd)) ∘ m) ≅ ((a' +ₙ Mor.snd) -ₙ (b' +ₙ Mor.snd)) :=
      binComp monus m (a' +ₙ Mor.snd) (b' +ₙ Mor.snd) ⟫
      binCong monus
        (binComp add m a' Mor.snd ⟫ binCong add ha' (Proof.sndProdMap Mor.id Mor.suc) ⟫ addSucR_cong a' Mor.snd)
        (binComp add m b' Mor.snd ⟫ binCong add hb' (Proof.sndProdMap Mor.id Mor.suc) ⟫ addSucR_cong b' Mor.snd) ⟫
      monusSucSuc_cong (a' +ₙ Mor.snd) (b' +ₙ Mor.snd)
    let hR : ((a' -ₙ b') ∘ m) ≅ (a' -ₙ b') :=
      binComp monus m a' b' ⟫ binCong monus ha' hb'
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm hL hR))
      (andElim2 _ φ)
  let pC := Mor.pair Mor.id c
  let haC : (a' ∘ pC) ≅ a :=
    Protop.Proof.ass a Mor.fst pC ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId a
  let hbC : (b' ∘ pC) ≅ b :=
    Protop.Proof.ass b Mor.fst pC ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId b
  let hSub : (φ ∘ pC) ≅ (((a +ₙ c) -ₙ (b +ₙ c)) =ₜ (a -ₙ b)) :=
    eqSubstMap pC _ _ ⟫
    eqCongTerm
      (binComp monus pC (a' +ₙ Mor.snd) (b' +ₙ Mor.snd) ⟫
       binCong monus
         (binComp add pC a' Mor.snd ⟫ binCong add haC (Protop.Proof.pair2 Mor.id c))
         (binComp add pC b' Mor.snd ⟫ binCong add hbC (Protop.Proof.pair2 Mor.id c)))
      (binComp monus pC a' b' ⟫ binCong monus haC hbC)
  proofOfTtEq (entailsCong (Protop.Proof.refl _) hSub (natIndAt φ hz hs c))

private theorem monusAddRightUniv_isPure : monusAddRightUniv.isPure = Bool.true := by
  have _ := monus_isPure
  have _ := add_isPure
  prove_pure

def monusAddRight_cong {Γ : Ob} (a b c : Γ ⟶ Ob.nat) :
    ((a +ₙ c) -ₙ (b +ₙ c)) ≅ (a -ₙ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((((Mor.fst ∘ Mor.fst) +ₙ Mor.snd) -ₙ ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)) ∘ m) ≅ ((a +ₙ c) -ₙ (b +ₙ c)) :=
    binComp monus m ((Mor.fst ∘ Mor.fst) +ₙ Mor.snd) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd) ⟫
    binCong monus
      (binComp add m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong add (natProj3_1 a b c) (natProj3_3 a b c))
      (binComp add m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong add (natProj3_2 a b c) (natProj3_3 a b c))
  let p2 : (((Mor.fst ∘ Mor.fst) -ₙ (Mor.snd ∘ Mor.fst)) ∘ m) ≅ (a -ₙ b) :=
    binComp monus m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
    binCong monus (natProj3_1 a b c) (natProj3_2 a b c)
  Protop.Proof.sym p1 ⟫ Proof.compCongL monusAddRightUniv m ⟫ p2

theorem monusAddRight_cong_isPure {Γ : Ob} {a b c : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (monusAddRight_cong a b c).isPure = Bool.true := by
  have _ := monus_isPure
  have _ := add_isPure
  have _ := monusAddRightUniv_isPure
  have _ := @natProj3_1_isPure; have _ := @natProj3_2_isPure; have _ := @natProj3_3_isPure
  prove_pure

def monusEqZeroOfAdd_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (a -ₙ (a +ₙ b)) ≅ natZeroT :=
  Protop.Proof.sym (monusAddAssoc_cong a a b) ⟫
  binCong monus (monusSelf_cong a) (Protop.Proof.refl b) ⟫
  monusZeroL_cong b

theorem monusEqZeroOfAdd_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (monusEqZeroOfAdd_cong a b).isPure = Bool.true := by prove_pure

private def addMonusSubst {Γ : Ob} (x y : Γ ⟶ Ob.nat) :
    ((((Mor.fst -ₙ Mor.snd) =ₜ natZeroT) ⇒ₜ ((Mor.fst +ₙ (Mor.snd -ₙ Mor.fst)) =ₜ Mor.snd)) ∘ Mor.pair x y) ≅
    (((x -ₙ y) =ₜ natZeroT) ⇒ₜ ((x +ₙ (y -ₙ x)) =ₜ y)) :=
  impSubst (Mor.pair x y) _ _ ⟫
  impCong
    (eqSubstMap (Mor.pair x y) (Mor.fst -ₙ Mor.snd) natZeroT ⟫
     eqCongTerm (binComp monus (Mor.pair x y) Mor.fst Mor.snd ⟫
       binCong monus (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y))
       (natZeroSubst (Mor.pair x y)))
    (eqSubstMap (Mor.pair x y) (Mor.fst +ₙ (Mor.snd -ₙ Mor.fst)) Mor.snd ⟫
     eqCongTerm
       (binComp add (Mor.pair x y) Mor.fst (Mor.snd -ₙ Mor.fst) ⟫
        binCong add (Protop.Proof.pair1 x y)
          (binComp monus (Mor.pair x y) Mor.snd Mor.fst ⟫
           binCong monus (Protop.Proof.pair2 x y) (Protop.Proof.pair1 x y)))
       (Protop.Proof.pair2 x y))

private theorem addMonusSubst_isPure {Γ : Ob} {x y : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (addMonusSubst x y).isPure = Bool.true := by prove_pure

private def addMonusOfEqZeroUniv :
    Valid (((Mor.fst -ₙ Mor.snd) =ₜ natZeroT) ⇒ₜ ((Mor.fst +ₙ (Mor.snd -ₙ Mor.fst)) =ₜ Mor.snd)) := Protop.Proof.delay fun () =>
  let R : Pred (Ob.nat ×ₜ Ob.nat) :=
    ((Mor.fst -ₙ Mor.snd) =ₜ natZeroT) ⇒ₜ ((Mor.fst +ₙ (Mor.snd -ₙ Mor.fst)) =ₜ Mor.snd)
  let h0 : Valid (R ∘ Mor.pair natZeroT Mor.id) :=
    let hBody : ((natZeroT -ₙ Mor.id) =ₜ natZeroT) ⊢ₜ ((natZeroT +ₙ (Mor.id -ₙ natZeroT)) =ₜ Mor.id) :=
      entailsOfValid _ (eqOfProof (addZeroL_cong (Mor.id -ₙ natZeroT) ⟫ monusZeroR_cong Mor.id))
    validCong (Protop.Proof.sym (addMonusSubst natZeroT Mor.id)) (impIntroValid hBody)
  let hS : (forallₜ R ∘ Mor.fst) ⊢ₜ (R ∘ (Mor.suc ×ₘ Mor.id)) :=
    let ctx := Ob.nat ×ₜ Ob.nat
    let k : ctx ⟶ Ob.nat := Mor.fst
    let b : ctx ⟶ Ob.nat := Mor.snd
    let mEq : (Mor.suc ×ₘ Mor.id (X := Ob.nat)) ≅ Mor.pair (natSucT k) b :=
      Protop.Proof.sym (Protop.Proof.rightId (Mor.suc ×ₘ Mor.id)) ⟫
      Proof.compCongR (Mor.suc ×ₘ Mor.id) (Protop.Proof.sym Proof.pairEta) ⟫
      Proof.prodMapPair Mor.suc Mor.id Mor.fst Mor.snd ⟫
      Protop.Proof.pairCong (Protop.Proof.refl (natSucT Mor.fst)) (Protop.Proof.leftId Mor.snd)
    let eqR : (R ∘ (Mor.suc ×ₘ Mor.id)) ≅
        (((natSucT k -ₙ b) =ₜ natZeroT) ⇒ₜ ((natSucT k +ₙ (b -ₙ natSucT k)) =ₜ b)) :=
      Proof.compCongR R mEq ⟫ addMonusSubst (natSucT k) b
    let C := (forallₜ R ∘ k) ∧ₜ ((natSucT k -ₙ b) =ₜ natZeroT)
    let hCase : C ⊢ₜ ((natSucT k +ₙ (b -ₙ natSucT k)) =ₜ b) :=
      natCaseAt b
        (let C0 := C ∧ₜ (b =ₜ natZeroT)
         let hKb0 : C0 ⊢ₜ ((natSucT k -ₙ natZeroT) =ₜ natZeroT) :=
           eqTrans
             (eqBinCong monus (eqReflEntails C0 (natSucT k)) (eqSymm (andElim2 C (b =ₜ natZeroT))))
             (entailsTrans (andElim1 C (b =ₜ natZeroT)) (andElim2 (forallₜ R ∘ k) ((natSucT k -ₙ b) =ₜ natZeroT)))
         let hF : C0 ⊢ₜ ff :=
           sucNeZero (eqTrans (entailsOfValid C0 (eqOfProof (Protop.Proof.sym (monusZeroR_cong (natSucT k))))) hKb0)
         ffElimCtx hF ((natSucT k +ₙ (b -ₙ natSucT k)) =ₜ b))
        (let C1 := (C ∘ Mor.fst) ∧ₜ ((b ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let k1 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := k ∘ Mor.fst
         let b1 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := b ∘ Mor.fst
         let b0 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let hb1 := andElim2 (C ∘ Mor.fst) (b1 =ₜ natSucT b0)
         let hLe0 : C1 ⊢ₜ ((k1 -ₙ b0) =ₜ natZeroT) :=
           let hAnt : C1 ⊢ₜ ((natSucT k1 -ₙ b1) =ₜ natZeroT) :=
             entailsCong (Protop.Proof.refl C1)
               (eqSubstMap Mor.fst (natSucT k -ₙ b) natZeroT ⟫
                eqCongTerm (binComp monus Mor.fst (natSucT k) b ⟫
                  binCong monus (Protop.Proof.ass Mor.suc k Mor.fst) (Protop.Proof.refl b1))
                  (natZeroSubst Mor.fst))
               (entailsTrans (andElim1 (C ∘ Mor.fst) _)
                 (entailsSubst Mor.fst (andElim2 (forallₜ R ∘ k) ((natSucT k -ₙ b) =ₜ natZeroT))))
           let hSub : C1 ⊢ₜ ((natSucT k1 -ₙ natSucT b0) =ₜ natZeroT) :=
             eqTrans (eqBinCong monus (eqReflEntails C1 (natSucT k1)) (eqSymm hb1)) hAnt
           eqTrans (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (monusSucSuc_cong k1 b0)))) hSub
         let hAll1 : C1 ⊢ₜ (forallₜ R ∘ k1) :=
           entailsCong (Protop.Proof.refl C1) (Protop.Proof.ass (forallₜ R) k Mor.fst)
             (entailsTrans (andElim1 (C ∘ Mor.fst) _)
               (entailsSubst Mor.fst (andElim1 (forallₜ R ∘ k) ((natSucT k -ₙ b) =ₜ natZeroT))))
         let hIh : C1 ⊢ₜ (((k1 -ₙ b0) =ₜ natZeroT) ⇒ₜ ((k1 +ₙ (b0 -ₙ k1)) =ₜ b0)) :=
           entailsCong (Protop.Proof.refl C1) (addMonusSubst k1 b0) (forallInst hAll1 b0)
         let hEq0 : C1 ⊢ₜ ((k1 +ₙ (b0 -ₙ k1)) =ₜ b0) := impElim hIh hLe0
         let hSuc : C1 ⊢ₜ ((natSucT k1 +ₙ (natSucT b0 -ₙ natSucT k1)) =ₜ natSucT b0) :=
           eqTrans
             (entailsOfValid C1 (eqOfProof
               (binCong add (Protop.Proof.refl (natSucT k1)) (monusSucSuc_cong b0 k1) ⟫
                addSucL_cong k1 (b0 -ₙ k1))))
             (eqCong Mor.suc hEq0)
         let hRes : C1 ⊢ₜ ((natSucT k1 +ₙ (b1 -ₙ natSucT k1)) =ₜ b1) :=
           eqTrans
             (eqBinCong add (eqReflEntails C1 (natSucT k1))
               (eqBinCong monus hb1 (eqReflEntails C1 (natSucT k1))))
             (eqTrans hSuc (eqSymm hb1))
         let eqGoal : (((natSucT k +ₙ (b -ₙ natSucT k)) =ₜ b) ∘ Mor.fst) ≅
             ((natSucT k1 +ₙ (b1 -ₙ natSucT k1)) =ₜ b1) :=
           eqSubstMap Mor.fst (natSucT k +ₙ (b -ₙ natSucT k)) b ⟫
           eqCongTerm
             (binComp add Mor.fst (natSucT k) (b -ₙ natSucT k) ⟫
              binCong add (Protop.Proof.ass Mor.suc k Mor.fst)
                (binComp monus Mor.fst b (natSucT k) ⟫
                 binCong monus (Protop.Proof.refl b1) (Protop.Proof.ass Mor.suc k Mor.fst)))
             (Protop.Proof.refl b1)
         entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqGoal) hRes)
    entailsCong (Protop.Proof.refl (forallₜ R ∘ k)) (Protop.Proof.sym eqR) (impIntro hCase)
  natInd2Valid h0 hS

private theorem addMonusOfEqZeroUniv_isPure : addMonusOfEqZeroUniv.isPure = Bool.true := by
  have _ := @addMonusSubst_isPure
  prove_pure

def addMonusOfEqZero {Γ : Ob} {θ : Pred Γ} (a b : Γ ⟶ Ob.nat)
    (h : θ ⊢ₜ ((a -ₙ b) =ₜ natZeroT)) : θ ⊢ₜ ((a +ₙ (b -ₙ a)) =ₜ b) :=
  natEqEraseDelay fun () =>
    let hSub := entailsOfValid θ (validCong (addMonusSubst a b) (validSubst (Mor.pair a b) addMonusOfEqZeroUniv))
    impElim hSub h

theorem addMonusOfEqZero_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a -ₙ b) =ₜ natZeroT)} (hh : h.isPure = Bool.true) :
    (addMonusOfEqZero a b h).isPure = Bool.true := by
  have _ := addMonusOfEqZeroUniv_isPure
  have _ := @addMonusSubst_isPure
  prove_pure

-- ============================================================
-- 6. Natural Number Order (`≤ₙ`, `<ₙ`), Decidability, and Monotonicity
-- ============================================================

def natLe {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Pred Γ := (a -ₙ b) =ₜ natZeroT
def natLt {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Pred Γ := natLe (natSucT a) b

scoped infix:50 " ≤ₙ " => natLe
scoped infix:50 " <ₙ " => natLt

theorem natLe_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a ≤ₙ b).isPure = Bool.true := by prove_pure

theorem natLt_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a <ₙ b).isPure = Bool.true := by prove_pure

def natLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ Ob.nat) :
    ((a ≤ₙ b) ∘ σ) ≅ ((a ∘ σ) ≤ₙ (b ∘ σ)) :=
  eqSubstMap σ (a -ₙ b) natZeroT ⟫
  eqCongTerm (binComp monus σ a b) (natZeroSubst σ)

def natLtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ Ob.nat) :
    ((a <ₙ b) ∘ σ) ≅ ((a ∘ σ) <ₙ (b ∘ σ)) :=
  natLeSubst σ (natSucT a) b ⟫
  eqCongTerm (binCong monus (Protop.Proof.ass Mor.suc a σ) (Protop.Proof.refl (b ∘ σ)))
    (Protop.Proof.refl natZeroT)

def natLeCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) : (a₁ ≤ₙ b₁) ≅ (a₂ ≤ₙ b₂) :=
  eqCongTerm (binCong monus ha hb) (Protop.Proof.refl natZeroT)

def natLtCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) : (a₁ <ₙ b₁) ≅ (a₂ <ₙ b₂) :=
  natLeCong (Proof.compCongR Mor.suc ha) hb

theorem natLeSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeSubst σ a b).isPure = Bool.true := by prove_pure

theorem natLtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLtSubst σ a b).isPure = Bool.true := by prove_pure

theorem natLeCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (natLeCong ha hb).isPure = Bool.true := by prove_pure

theorem natLtCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (natLtCong ha hb).isPure = Bool.true := by prove_pure

private def natZeroDecUniv :
    Valid ((Mor.id (X := Ob.nat) =ₜ natZeroT) ∨ₜ ¬ₜ (Mor.id (X := Ob.nat) =ₜ natZeroT)) :=
  Protop.Proof.delayFalse (fun () =>
    let ψ : Pred Ob.nat := (Mor.id =ₜ natZeroT) ∨ₜ ¬ₜ (Mor.id =ₜ natZeroT)
    let hBranch0 : (tt (Γ := Ob.nat) ∧ₜ (natToBool =ₜ natZeroT)) ⊢ₜ ψ :=
      let C0 := tt (Γ := Ob.nat) ∧ₜ (natToBool =ₜ natZeroT)
      let hNTB0 : C0 ⊢ₜ (natToBool =ₜ natZeroT) := andElim2 _ _
      let hEq0 : C0 ⊢ₜ (Mor.id =ₜ natZeroT) := natEqEraseDelay fun () =>
        natCaseAtInd (Mor.id : Ob.nat ⟶ Ob.nat)
          (andElim2 C0 (Mor.id =ₜ natZeroT))
          (let C01 := (C0 ∘ Mor.fst) ∧ₜ ((Mor.id ∘ Mor.fst) =ₜ natSucT Mor.snd)
           let h0S : C01 ⊢ₜ ((Mor.id ∘ Mor.fst) =ₜ natSucT Mor.snd) := andElim2 _ _
           let hNTB0_S : C01 ⊢ₜ ((natToBool ∘ Mor.fst) =ₜ natZeroT) :=
             entailsTrans (andElim1 _ _)
               (entailsCong (Protop.Proof.refl (C0 ∘ Mor.fst))
                 (eqSubstMap Mor.fst natToBool natZeroT ⟫
                  eqCongTerm (Protop.Proof.refl _) (natZeroSubst Mor.fst))
                 (entailsSubst Mor.fst hNTB0))
           let eqNum1 : natNumT 1 ≅ natSucT (natZeroT (Γ := Ob.nat ×ₜ Ob.nat)) :=
             Protop.Proof.ass Mor.suc Mor.zero (Mor.bang (Ob.nat ×ₜ Ob.nat))
           let hNTB1 : C01 ⊢ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT natZeroT) :=
             entailsCong (Protop.Proof.refl C01)
               (eqCongTerm (Proof.compCongR natToBool (Protop.Proof.leftId Mor.fst))
                 (natToBoolSuc_cong Mor.snd ⟫ eqNum1))
               (eqCong natToBool h0S)
           let hF : C01 ⊢ₜ ff := sucNeZero (eqTrans (eqSymm hNTB1) hNTB0_S)
           ffElimCtx hF ((Mor.id =ₜ natZeroT) ∘ Mor.fst))
      orIntro1Ctx hEq0
    let hBranch1 : ((tt (Γ := Ob.nat) ∘ Mor.fst) ∧ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst) :=
      let C1 := (tt (Γ := Ob.nat) ∘ Mor.fst) ∧ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT Mor.snd)
      let hNot : C1 ⊢ₜ ((¬ₜ (Mor.id =ₜ natZeroT)) ∘ Mor.fst) :=
        let hNTBS : (C1 ∧ₜ ((Mor.id =ₜ natZeroT) ∘ Mor.fst)) ⊢ₜ ((natToBool ∘ Mor.fst) =ₜ natSucT Mor.snd) :=
          entailsTrans (andElim1 _ _) (andElim2 _ _)
        let hEqZero : (C1 ∧ₜ ((Mor.id =ₜ natZeroT) ∘ Mor.fst)) ⊢ₜ ((Mor.id ∘ Mor.fst) =ₜ natZeroT) :=
          entailsCong (Protop.Proof.refl _)
            (eqSubstMap Mor.fst Mor.id natZeroT ⟫ eqCongTerm (Protop.Proof.refl _) (natZeroSubst Mor.fst))
            (andElim2 _ _)
        let hNTB0 : (C1 ∧ₜ ((Mor.id =ₜ natZeroT) ∘ Mor.fst)) ⊢ₜ ((natToBool ∘ Mor.fst) =ₜ natZeroT) :=
          entailsCong (Protop.Proof.refl _)
            (eqCongTerm (Proof.compCongR natToBool (Protop.Proof.leftId Mor.fst)) natToBoolZero_cong)
            (eqCong natToBool hEqZero)
        entailsCong (Protop.Proof.refl C1)
          (Protop.Proof.sym (notSubst Mor.fst (Mor.id =ₜ natZeroT)))
          (notIntro (sucNeZero (eqTrans (eqSymm hNTBS) hNTB0)))
      entailsCong (Protop.Proof.refl C1)
        (Protop.Proof.sym (orSubst Mor.fst (Mor.id =ₜ natZeroT) (¬ₜ (Mor.id =ₜ natZeroT))))
        (orIntro2Ctx hNot)
    validOfTtEntails (natCaseAtInd natToBool hBranch0 hBranch1))
    (by
      dsimp only [validOfTtEntails, natCaseAtInd]
      exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

private theorem natZeroDecUniv_isPure : natZeroDecUniv.isPure = Bool.true := by
  have _ := natToBool_isPure
  have _ := @natToBoolZero_cong_isPure
  have _ := @natToBoolSuc_cong_isPure
  have _ := @natCaseAtInd_isPure
  have _ := @natEqEraseDelay_isPure
  prove_pure

def natZeroDec {Γ : Ob} (t : Γ ⟶ Ob.nat) :
    Valid ((t =ₜ natZeroT) ∨ₜ ¬ₜ (t =ₜ natZeroT)) :=
  let eqZ : ((Mor.id (X := Ob.nat) =ₜ natZeroT) ∘ t) ≅ (t =ₜ natZeroT) :=
    eqSubstMap t Mor.id natZeroT ⟫ eqCongTerm (Protop.Proof.leftId t) (natZeroSubst t)
  validCong
    (orSubst t (Mor.id =ₜ natZeroT) (¬ₜ (Mor.id =ₜ natZeroT)) ⟫
     orCong eqZ (notSubst t (Mor.id =ₜ natZeroT) ⟫ notCong eqZ))
    (validSubst t natZeroDecUniv)

def natLeDecidable {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((a ≤ₙ b) ∨ₜ ¬ₜ (a ≤ₙ b)) :=
  natZeroDec (a -ₙ b)

theorem natZeroDec_isPure {Γ : Ob} {t : Γ ⟶ Ob.nat} (ht : t.isPure = Bool.true) :
    (natZeroDec t).isPure = Bool.true := by
  have _ := natZeroDecUniv_isPure
  prove_pure

theorem natLeDecidable_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeDecidable a b).isPure = Bool.true := by prove_pure

def natLeAddWitness {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a ≤ₙ b)) : θ ⊢ₜ ((a +ₙ (b -ₙ a)) =ₜ b) :=
  addMonusOfEqZero a b h

def natLeOfAdd {Γ : Ob} {θ : Pred Γ} (a b c : Γ ⟶ Ob.nat)
    (h : θ ⊢ₜ ((a +ₙ c) =ₜ b)) : θ ⊢ₜ (a ≤ₙ b) :=
  natEqEraseDelay fun () =>
    eqTrans
      (eqBinCong monus (eqReflEntails θ a) (eqSymm h))
      (entailsOfValid θ (eqOfProof (monusEqZeroOfAdd_cong a c)))

def natLeIffExistsAdd {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((a ≤ₙ b) ⇔ₜ existsₜ ((a ∘ Mor.fst +ₙ Mor.snd) =ₜ (b ∘ Mor.fst))) :=
  let body := (a ∘ Mor.fst +ₙ Mor.snd) =ₜ (b ∘ Mor.fst)
  let hFwd : (a ≤ₙ b) ⊢ₜ existsₜ body :=
    let wit := b -ₙ a
    let eq : (body ∘ Mor.pair Mor.id wit) ≅ ((a +ₙ wit) =ₜ b) :=
      eqSubstMap (Mor.pair Mor.id wit) _ _ ⟫
      eqCongTerm
        (binComp add (Mor.pair Mor.id wit) (a ∘ Mor.fst) Mor.snd ⟫
         binCong add
           (Protop.Proof.ass a Mor.fst (Mor.pair Mor.id wit) ⟫
            Proof.compCongR a (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId a)
           (Protop.Proof.pair2 Mor.id wit))
        (Protop.Proof.ass b Mor.fst (Mor.pair Mor.id wit) ⟫
         Proof.compCongR b (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId b)
    existsIntroCtx wit (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq)
      (natLeAddWitness (entailsRefl (a ≤ₙ b))))
  let hBwd : existsₜ body ⊢ₜ (a ≤ₙ b) :=
    existsElimCtx (entailsRefl (existsₜ body))
      (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (natLeSubst Mor.fst a b))
        (natLeOfAdd (a ∘ Mor.fst) (b ∘ Mor.fst) Mor.snd (andElim2 _ _)))
  iffIntroValid hFwd hBwd

def natLeRefl {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) : θ ⊢ₜ (a ≤ₙ a) :=
  entailsOfValid θ (eqOfProof (monusSelf_cong a))

def natLeTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hbc : θ ⊢ₜ (b ≤ₙ c)) : θ ⊢ₜ (a ≤ₙ c) :=
  natEqEraseDelay fun () =>
    let h1 := natLeAddWitness hab
    let h2 := natLeAddWitness hbc
    let h3 : θ ⊢ₜ (((a +ₙ (b -ₙ a)) +ₙ (c -ₙ b)) =ₜ c) :=
      eqTrans (eqBinCong add h1 (eqReflEntails θ (c -ₙ b))) h2
    natLeOfAdd a c ((b -ₙ a) +ₙ (c -ₙ b))
      (eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (addAssoc_cong a (b -ₙ a) (c -ₙ b))))) h3)

def natLeAntisym {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hba : θ ⊢ₜ (b ≤ₙ a)) : θ ⊢ₜ (a =ₜ b) :=
  natEqEraseDelay fun () =>
    let h1 := natLeAddWitness hab
    let h2 := natLeAddWitness hba
    let h3 : θ ⊢ₜ ((a +ₙ ((b -ₙ a) +ₙ (a -ₙ b))) =ₜ (a +ₙ natZeroT)) :=
      eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (addAssoc_cong a (b -ₙ a) (a -ₙ b)))))
        (eqTrans (eqBinCong add h1 (eqReflEntails θ (a -ₙ b)))
          (eqTrans h2 (eqSymm (addZeroR θ a))))
    let hZero := addEqZero (addCancelL h3)
    eqTrans (eqSymm (addZeroR θ a))
      (eqTrans (eqBinCong add (eqReflEntails θ a) (eqSymm (andElim1Ctx hZero))) h1)

theorem natLeAntisym_extEq {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hba : θ ⊢ₜ (b ≤ₙ a)) :
    (natLeAntisym hab hba).extEq = false :=
  natEqEraseDelay_extEq _

def natZeroLe {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) : θ ⊢ₜ (natZeroT ≤ₙ a) :=
  entailsOfValid θ (eqOfProof (monusZeroL_cong a))

def natLeOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ b)) : θ ⊢ₜ (a ≤ₙ b) :=
  natEqEraseDelay fun () =>
    let hW := natLeAddWitness h
    let hRe : θ ⊢ₜ ((a +ₙ natSucT (b -ₙ natSucT a)) =ₜ b) :=
      eqTrans (entailsOfValid θ (eqOfProof (addSucR_cong a (b -ₙ natSucT a) ⟫ Protop.Proof.sym (addSucL_cong a (b -ₙ natSucT a))))) hW
    natLeOfAdd a b (natSucT (b -ₙ natSucT a)) hRe

def natLeSelfSuc {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) : θ ⊢ₜ (a ≤ₙ natSucT a) :=
  natLeOfAdd a (natSucT a) (natNumT 1)
    (entailsOfValid θ (eqOfProof (natPoly1 a (.add (.atom 0) (.num 1)) (.suc (.atom 0)))))

def natLtSelfSuc {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) : θ ⊢ₜ (a <ₙ natSucT a) :=
  natLeRefl θ (natSucT a)

def natZeroLtSuc {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) : θ ⊢ₜ (natZeroT <ₙ natSucT a) :=
  natEqEraseDelay fun () =>
    natLeOfAdd (natSucT natZeroT) (natSucT a) a
      (entailsOfValid θ (eqOfProof (addSucL_cong natZeroT a ⟫ Proof.compCongR Mor.suc (addZeroL_cong a))))

def natEqDecidable {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((a =ₜ b) ∨ₜ ¬ₜ (a =ₜ b)) :=
  let h1 := entailsOfValid (tt (Γ := Γ)) (natLeDecidable a b)
  let h2 := entailsOfValid (tt (Γ := Γ)) (natLeDecidable b a)
  validOfTt
    (orElimCtx h1
      (orElimCtx (entailsTrans (andElim1 _ _) h2)
        (orIntro1Ctx (natLeAntisym (entailsTrans (andElim1 _ _) (andElim2 _ _)) (andElim2 _ _)))
        (orIntro2Ctx (notIntro
          (let ant := ((tt ∧ₜ (a ≤ₙ b)) ∧ₜ ¬ₜ (b ≤ₙ a)) ∧ₜ (a =ₜ b)
           let hbLeA : ant ⊢ₜ (b ≤ₙ a) :=
             eqTrans (eqBinCong monus (eqSymm (andElim2 _ (a =ₜ b))) (eqReflEntails ant a))
               (natLeRefl ant a)
           notElim (entailsTrans (andElim1 _ _) (andElim2 _ _)) hbLeA ff))))
      (orIntro2Ctx (notIntro
        (let ant := (tt ∧ₜ ¬ₜ (a ≤ₙ b)) ∧ₜ (a =ₜ b)
         let haLeB : ant ⊢ₜ (a ≤ₙ b) :=
           eqTrans (eqBinCong monus (andElim2 _ (a =ₜ b)) (eqReflEntails ant b))
             (natLeRefl ant b)
         notElim (entailsTrans (andElim1 _ _) (andElim2 _ _)) haLeB ff))))

theorem natLeAddWitness_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a ≤ₙ b)} (hh : h.isPure = Bool.true) :
    (natLeAddWitness h).isPure = Bool.true := by prove_pure

theorem natLeOfAdd_isPure {Γ : Ob} {θ : Pred Γ} (a b c : Γ ⟶ Ob.nat)
    {h : θ ⊢ₜ ((a +ₙ c) =ₜ b)} (hh : h.isPure = Bool.true) :
    (natLeOfAdd a b c h).isPure = Bool.true := by
  have _ := @natEqEraseDelay_isPure; prove_pure

theorem natLeIffExistsAdd_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeIffExistsAdd a b).isPure = Bool.true := by prove_pure

theorem natLeRefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (natLeRefl θ a).isPure = Bool.true := by prove_pure

theorem natLeTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a ≤ₙ b)} {hbc : θ ⊢ₜ (b ≤ₙ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (natLeTrans hab hbc).isPure = Bool.true := by prove_pure

theorem natLeAntisym_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a ≤ₙ b)} {hba : θ ⊢ₜ (b ≤ₙ a)}
    (h1 : hab.isPure = Bool.true) (h2 : hba.isPure = Bool.true) :
    (natLeAntisym hab hba).isPure = Bool.true := by prove_pure

theorem natZeroLe_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (natZeroLe θ a).isPure = Bool.true := by prove_pure

theorem natLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ b)} (hh : h.isPure = Bool.true) :
    (natLeOfLt h).isPure = Bool.true := by
  have _ := @natEqEraseDelay_isPure; prove_pure

theorem natLeSelfSuc_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (natLeSelfSuc θ a).isPure = Bool.true := by prove_pure

theorem natLtSelfSuc_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (natLtSelfSuc θ a).isPure = Bool.true := by prove_pure

theorem natZeroLtSuc_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (natZeroLtSuc θ a).isPure = Bool.true := by
  have _ := @natEqEraseDelay_isPure; prove_pure

theorem natEqDecidable_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natEqDecidable a b).isPure = Bool.true := by prove_pure

private def notLeLtSubst {Γ : Ob} (x y : Γ ⟶ Ob.nat) :
    ((¬ₜ (Mor.fst ≤ₙ Mor.snd) ⇒ₜ (Mor.snd <ₙ Mor.fst)) ∘ Mor.pair x y) ≅
    (¬ₜ (x ≤ₙ y) ⇒ₜ (y <ₙ x)) :=
  impSubst (Mor.pair x y) (¬ₜ (Mor.fst ≤ₙ Mor.snd)) (Mor.snd <ₙ Mor.fst) ⟫
  impCong
    (notSubst (Mor.pair x y) (Mor.fst ≤ₙ Mor.snd) ⟫
     notCong (natLeSubst (Mor.pair x y) Mor.fst Mor.snd ⟫
       natLeCong (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y)))
    (natLtSubst (Mor.pair x y) Mor.snd Mor.fst ⟫
     natLtCong (Protop.Proof.pair2 x y) (Protop.Proof.pair1 x y))

private theorem notLeLtSubst_isPure {Γ : Ob} {x y : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (notLeLtSubst x y).isPure = Bool.true := by prove_pure

private def natNotLeToLtUniv :
    Valid (¬ₜ (Mor.fst ≤ₙ Mor.snd) ⇒ₜ (Mor.snd <ₙ Mor.fst)) := Protop.Proof.delay fun () =>
  let R : Pred (Ob.nat ×ₜ Ob.nat) := ¬ₜ (Mor.fst ≤ₙ Mor.snd) ⇒ₜ (Mor.snd <ₙ Mor.fst)
  let h0 : Valid (R ∘ Mor.pair natZeroT Mor.id) :=
    validCong (Protop.Proof.sym (notLeLtSubst natZeroT Mor.id))
      (impIntroValid (notElim (entailsRefl (¬ₜ (natZeroT ≤ₙ Mor.id))) (natZeroLe _ Mor.id) (Mor.id <ₙ natZeroT)))
  let hS : (forallₜ R ∘ Mor.fst) ⊢ₜ (R ∘ (Mor.suc ×ₘ Mor.id)) :=
    let ctx := Ob.nat ×ₜ Ob.nat
    let k : ctx ⟶ Ob.nat := Mor.fst
    let b : ctx ⟶ Ob.nat := Mor.snd
    let mEq : (Mor.suc ×ₘ Mor.id (X := Ob.nat)) ≅ Mor.pair (natSucT k) b :=
      Protop.Proof.sym (Protop.Proof.rightId (Mor.suc ×ₘ Mor.id)) ⟫
      Proof.compCongR (Mor.suc ×ₘ Mor.id) (Protop.Proof.sym Proof.pairEta) ⟫
      Proof.prodMapPair Mor.suc Mor.id Mor.fst Mor.snd ⟫
      Protop.Proof.pairCong (Protop.Proof.refl (natSucT Mor.fst)) (Protop.Proof.leftId Mor.snd)
    let eqR : (R ∘ (Mor.suc ×ₘ Mor.id)) ≅ (¬ₜ (natSucT k ≤ₙ b) ⇒ₜ (b <ₙ natSucT k)) :=
      Proof.compCongR R mEq ⟫ notLeLtSubst (natSucT k) b
    let C := (forallₜ R ∘ k) ∧ₜ ¬ₜ (natSucT k ≤ₙ b)
    let hCase : C ⊢ₜ (b <ₙ natSucT k) :=
      natCaseAt b
        (let C0 := C ∧ₜ (b =ₜ natZeroT)
         let hb0 := andElim2 C (b =ₜ natZeroT)
         let hk1 : C0 ⊢ₜ (natZeroT <ₙ natSucT k) := natZeroLtSuc C0 k
         eqTrans (eqBinCong monus (eqCong Mor.suc hb0) (eqReflEntails C0 (natSucT k))) hk1)
        (let C1 := (C ∘ Mor.fst) ∧ₜ ((b ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let k1 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := k ∘ Mor.fst
         let b1 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := b ∘ Mor.fst
         let b0 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let hb1 := andElim2 (C ∘ Mor.fst) (b1 =ₜ natSucT b0)
         let hNotRaw : C1 ⊢ₜ ¬ₜ (natSucT k1 ≤ₙ b1) :=
           entailsCong (Protop.Proof.refl C1)
             (notSubst Mor.fst (natSucT k ≤ₙ b) ⟫
              notCong (natLeSubst Mor.fst (natSucT k) b ⟫
                natLeCong (Protop.Proof.ass Mor.suc k Mor.fst) (Protop.Proof.refl b1)))
             (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ (¬ₜ (natSucT k ≤ₙ b)))))
         let hNot0 : C1 ⊢ₜ ¬ₜ (k1 ≤ₙ b0) :=
           notIntro
             (let ant := C1 ∧ₜ (k1 ≤ₙ b0)
              let hSub : ant ⊢ₜ (natSucT k1 ≤ₙ b1) :=
                eqTrans (eqBinCong monus (eqReflEntails ant (natSucT k1)) (entailsTrans (andElim1 _ _) hb1))
                  (eqTrans (entailsOfValid ant (eqOfProof (monusSucSuc_cong k1 b0))) (andElim2 C1 _))
              notElim (entailsTrans (andElim1 _ _) hNotRaw) hSub ff)
         let hAll1 : C1 ⊢ₜ (forallₜ R ∘ k1) :=
           entailsCong (Protop.Proof.refl C1) (Protop.Proof.ass (forallₜ R) k Mor.fst)
             (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ (¬ₜ (natSucT k ≤ₙ b)))))
         let hIh : C1 ⊢ₜ (¬ₜ (k1 ≤ₙ b0) ⇒ₜ (b0 <ₙ k1)) :=
           entailsCong (Protop.Proof.refl C1) (notLeLtSubst k1 b0) (forallInst hAll1 b0)
         let hLt0 : C1 ⊢ₜ (b0 <ₙ k1) := impElim hIh hNot0
         let hLtS : C1 ⊢ₜ (natSucT b0 <ₙ natSucT k1) :=
           eqTrans (entailsOfValid C1 (eqOfProof (monusSucSuc_cong (natSucT b0) k1))) hLt0
         let hLtB : C1 ⊢ₜ (b1 <ₙ natSucT k1) :=
           eqTrans (eqBinCong monus (eqCong Mor.suc hb1) (eqReflEntails C1 (natSucT k1))) hLtS
         entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym (natLtSubst Mor.fst b (natSucT k) ⟫
           natLtCong (Protop.Proof.refl b1) (Protop.Proof.ass Mor.suc k Mor.fst))) hLtB)
    entailsCong (Protop.Proof.refl (forallₜ R ∘ k)) (Protop.Proof.sym eqR) (impIntro hCase)
  natInd2Valid h0 hS

private theorem natNotLeToLtUniv_isPure : natNotLeToLtUniv.isPure = Bool.true := by
  have _ := @notLeLtSubst_isPure
  prove_pure

def natNotLeToLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ¬ₜ (a ≤ₙ b)) : θ ⊢ₜ (b <ₙ a) :=
  let hImp := entailsOfValid θ (validCong (notLeLtSubst a b) (validSubst (Mor.pair a b) natNotLeToLtUniv))
  impElim hImp h

theorem natNotLeToLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ¬ₜ (a ≤ₙ b)} (hh : h.isPure = Bool.true) :
    (natNotLeToLt h).isPure = Bool.true := by
  have _ := natNotLeToLtUniv_isPure
  have _ := @notLeLtSubst_isPure
  prove_pure

def natLtToNotLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ b)) : θ ⊢ₜ ¬ₜ (b ≤ₙ a) :=
  notIntro
    (let ant := θ ∧ₜ (b ≤ₙ a)
     let h1 := natLeAddWitness (entailsTrans (andElim1 _ _) h)
     let h2 := natLeAddWitness (andElim2 θ (b ≤ₙ a))
     let hSum : ant ⊢ₜ (((natSucT a +ₙ (b -ₙ natSucT a)) +ₙ (a -ₙ b)) =ₜ a) :=
       eqTrans (eqBinCong add h1 (eqReflEntails ant (a -ₙ b))) h2
     let hZero : ant ⊢ₜ ((a +ₙ natSucT ((b -ₙ natSucT a) +ₙ (a -ₙ b))) =ₜ (a +ₙ natZeroT)) :=
       eqTrans
         (entailsOfValid ant (eqOfProof (natPoly3 a (b -ₙ natSucT a) (a -ₙ b)
           (.add (.atom 0) (.suc (.add (.atom 1) (.atom 2))))
           (.add (.add (.suc (.atom 0)) (.atom 1)) (.atom 2)))))
         (eqTrans hSum (eqSymm (addZeroR ant a)))
     sucNeZero (addCancelL hZero))

theorem natLtToNotLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ b)} (hh : h.isPure = Bool.true) :
    (natLtToNotLe h).isPure = Bool.true := by prove_pure

def natLtIffNotLe {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((a <ₙ b) ⇔ₜ ¬ₜ (b ≤ₙ a)) :=
  iffIntroValid (natLtToNotLe (entailsRefl (a <ₙ b))) (natNotLeToLt (entailsRefl (¬ₜ (b ≤ₙ a))))

def natLeTotality {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((a ≤ₙ b) ∨ₜ (b ≤ₙ a)) :=
  validOfTt
    (orElimCtx (entailsOfValid _ (natLeDecidable a b))
      (orIntro1Ctx (andElim2 _ _))
      (orIntro2Ctx (natLeOfLt (natNotLeToLt (andElim2 _ _)))))

def natLtDecidable {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((a <ₙ b) ∨ₜ ¬ₜ (a <ₙ b)) :=
  natLeDecidable (natSucT a) b

def natTrichotomy {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid (((a <ₙ b) ∨ₜ (a =ₜ b)) ∨ₜ (b <ₙ a)) :=
  let h1 := entailsOfValid (tt (Γ := Γ)) (natLeDecidable a b)
  let h2 := entailsOfValid (tt (Γ := Γ)) (natLeDecidable b a)
  validOfTt
    (orElimCtx h1
      (orElimCtx (entailsTrans (andElim1 _ _) h2)
        (orIntro1Ctx (orIntro2Ctx (natLeAntisym (entailsTrans (andElim1 _ _) (andElim2 _ _)) (andElim2 _ _))))
        (orIntro1Ctx (orIntro1Ctx (natNotLeToLt (andElim2 _ _)))))
      (orIntro2Ctx (natNotLeToLt (andElim2 _ _))))

def natLtIrrefl {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ a)) : θ ⊢ₜ ff :=
  notElim (natLtToNotLe h) (natLeRefl θ a) ff

def natLtTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a <ₙ b)) (hbc : θ ⊢ₜ (b <ₙ c)) : θ ⊢ₜ (a <ₙ c) :=
  natLeTrans hab (natLeOfLt hbc)

def natLtOfLeOfLt {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hbc : θ ⊢ₜ (b <ₙ c)) : θ ⊢ₜ (a <ₙ c) :=
  let hSuc : θ ⊢ₜ (natSucT a ≤ₙ natSucT b) :=
    eqTrans (entailsOfValid θ (eqOfProof (monusSucSuc_cong a b))) hab
  natLeTrans hSuc hbc

def natLtOfLtOfLe {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a <ₙ b)) (hbc : θ ⊢ₜ (b ≤ₙ c)) : θ ⊢ₜ (a <ₙ c) :=
  natLeTrans hab hbc

private def natAdd4SwapUniv :
    ((((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) +ₙ ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.snd))) ≅
     (((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd)) +ₙ ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delay fun () =>
  natPoly4 (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)
    (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
    (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))

private theorem natAdd4SwapUniv_isPure : natAdd4SwapUniv.isPure = Bool.true := by
  have _ := @natPoly4_isPure
  prove_pure

def natAddLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hcd : θ ⊢ₜ (c ≤ₙ d)) : θ ⊢ₜ ((a +ₙ c) ≤ₙ (b +ₙ d)) :=
  natEqEraseDelay fun () =>
    let hw1 := natLeAddWitness hab
    let hw2 := natLeAddWitness hcd
    let u := b -ₙ a
    let v := d -ₙ c
    let m := Mor.pair (Mor.pair a c) (Mor.pair u v)
    let pa := natProj4_1 a c u v
    let pc := natProj4_2 a c u v
    let pu := natProj4_3 a c u v
    let pv := natProj4_4 a c u v
    let p1 : ((((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) +ₙ ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.snd))) ∘ m) ≅
        ((a +ₙ c) +ₙ (u +ₙ v)) :=
      binComp add m ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.snd)) ⟫
      binCong add
        (binComp add m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ binCong add pa pc)
        (binComp add m (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) ⟫ binCong add pu pv)
    let p2 : ((((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd)) +ₙ ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd))) ∘ m) ≅
        ((a +ₙ u) +ₙ (c +ₙ v)) :=
      binComp add m ((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd)) ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) ⟫
      binCong add
        (binComp add m (Mor.fst ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ⟫ binCong add pa pu)
        (binComp add m (Mor.snd ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫ binCong add pc pv)
    let hSum : θ ⊢ₜ (((a +ₙ c) +ₙ (u +ₙ v)) =ₜ (b +ₙ d)) :=
      eqTrans
        (entailsOfValid θ (eqOfProof (Protop.Proof.sym p1 ⟫ Proof.compCongL natAdd4SwapUniv m ⟫ p2)))
        (eqBinCong add hw1 hw2)
    natLeOfAdd (a +ₙ c) (b +ₙ d) (u +ₙ v) hSum

def natAddLeCancelL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a +ₙ b) ≤ₙ (a +ₙ c))) : θ ⊢ₜ (b ≤ₙ c) :=
  let eqM : ((a +ₙ b) -ₙ (a +ₙ c)) ≅ (b -ₙ c) :=
    binCong monus (addComm_cong a b) (addComm_cong a c) ⟫ monusAddRight_cong b c a
  eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym eqM))) h

def natAddLeCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a +ₙ c) ≤ₙ (b +ₙ c))) : θ ⊢ₜ (a ≤ₙ b) :=
  eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (monusAddRight_cong a b c)))) h

def natAddLtMonoL {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a <ₙ b)) (hcd : θ ⊢ₜ (c ≤ₙ d)) : θ ⊢ₜ ((a +ₙ c) <ₙ (b +ₙ d)) :=
  natEqEraseDelay fun () =>
    let h0 := natAddLeMono hab hcd
    eqTrans (entailsOfValid θ (eqOfProof (binCong monus (Protop.Proof.sym (addSucL_cong a c)) (Protop.Proof.refl (b +ₙ d))))) h0

def natAddLtMonoR {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hcd : θ ⊢ₜ (c <ₙ d)) : θ ⊢ₜ ((a +ₙ c) <ₙ (b +ₙ d)) :=
  natEqEraseDelay fun () =>
    let h0 := natAddLeMono hab hcd
    eqTrans (entailsOfValid θ (eqOfProof (binCong monus (Protop.Proof.sym (addSucR_cong a c)) (Protop.Proof.refl (b +ₙ d))))) h0

private def natMulAdd4Univ :
    ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) +ₙ
      ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.snd)) +ₙ ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.fst))) +ₙ
       ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.snd)))) ≅
     (((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd)) *ₙ ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delay fun () =>
  natPoly4 (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)
    (.add (.mul (.atom 0) (.atom 1)) (.add (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 2) (.atom 1))) (.mul (.atom 2) (.atom 3))))
    (.mul (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))

private theorem natMulAdd4Univ_isPure : natMulAdd4Univ.isPure = Bool.true := by
  have _ := @natPoly4_isPure
  prove_pure

def natMulLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a ≤ₙ b)) (hcd : θ ⊢ₜ (c ≤ₙ d)) : θ ⊢ₜ ((a *ₙ c) ≤ₙ (b *ₙ d)) :=
  natEqEraseDelay fun () =>
    let hw1 := natLeAddWitness hab
    let hw2 := natLeAddWitness hcd
    let u := b -ₙ a
    let v := d -ₙ c
    let wit := ((a *ₙ v) +ₙ (u *ₙ c)) +ₙ (u *ₙ v)
    let m := Mor.pair (Mor.pair a c) (Mor.pair u v)
    let pa := natProj4_1 a c u v
    let pc := natProj4_2 a c u v
    let pu := natProj4_3 a c u v
    let pv := natProj4_4 a c u v
    let p1 : ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) +ₙ
        ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.snd)) +ₙ ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.fst))) +ₙ
         ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.snd)))) ∘ m) ≅ ((a *ₙ c) +ₙ wit) :=
      binComp add m
        ((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst))
        ((((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.snd)) +ₙ ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.fst))) +ₙ
         ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.snd))) ⟫
      binCong add
        (binComp mul m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ binCong mul pa pc)
        (binComp add m
           (((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.snd)) +ₙ ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.fst)))
           ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.snd)) ⟫
         binCong add
           (binComp add m
              ((Mor.fst ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.snd))
              ((Mor.fst ∘ Mor.snd) *ₙ (Mor.snd ∘ Mor.fst)) ⟫
            binCong add
              (binComp mul m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫ binCong mul pa pv)
              (binComp mul m (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫ binCong mul pu pc))
           (binComp mul m (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) ⟫ binCong mul pu pv))
    let p2 : ((((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd)) *ₙ ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd))) ∘ m) ≅
        ((a +ₙ u) *ₙ (c +ₙ v)) :=
      binComp mul m
        ((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd))
        ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) ⟫
      binCong mul
        (binComp add m (Mor.fst ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ⟫ binCong add pa pu)
        (binComp add m (Mor.snd ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫ binCong add pc pv)
    let hEq : θ ⊢ₜ (((a *ₙ c) +ₙ wit) =ₜ ((a +ₙ u) *ₙ (c +ₙ v))) :=
      entailsOfValid θ (eqOfProof (Protop.Proof.sym p1 ⟫ Proof.compCongL natMulAdd4Univ m ⟫ p2))
    natLeOfAdd (a *ₙ c) (b *ₙ d) wit (eqTrans hEq (eqBinCong mul hw1 hw2))

private def natPosToSucPredUniv :
    Valid ((natZeroT (Γ := Ob.nat) <ₙ Mor.id) ⇒ₜ (natSucT (natPredT Mor.id) =ₜ Mor.id)) :=
  Protop.Proof.delayFalse
    (fun () =>
      let θ : Pred Ob.nat := natZeroT <ₙ Mor.id
      let c : Ob.nat ⟶ Ob.nat := Mor.id
      let hc : θ ⊢ₜ (natZeroT <ₙ c) := entailsRefl θ
      let hEnt : θ ⊢ₜ (natSucT (natPredT c) =ₜ c) :=
        natCaseAt c
          (let ant := θ ∧ₜ (c =ₜ natZeroT)
           let hc0 := eqTrans (eqBinCong monus (eqReflEntails ant (natSucT natZeroT)) (eqSymm (andElim2 _ _)))
             (entailsTrans (andElim1 _ _) hc)
           ffElimCtx (sucNeZero (eqTrans (entailsOfValid ant (eqOfProof (Protop.Proof.sym (monusZeroR_cong (natSucT natZeroT))))) hc0))
             (natSucT (natPredT c) =ₜ c))
          (let C := (θ ∘ Mor.fst) ∧ₜ ((c ∘ Mor.fst) =ₜ natSucT Mor.snd)
           let hc1 := andElim2 (θ ∘ Mor.fst) _
           let hPred : C ⊢ₜ (natSucT (natPredT (c ∘ Mor.fst)) =ₜ (c ∘ Mor.fst)) :=
             eqTrans
               (eqCong Mor.suc (eqTrans (eqCong predRaw hc1) (entailsOfValid C (eqOfProof (predSuc_cong Mor.snd)))))
               (eqSymm hc1)
           entailsCong (Protop.Proof.refl C)
             (Protop.Proof.sym (eqSubstMap Mor.fst (natSucT (natPredT c)) c ⟫
               eqCongTerm (Protop.Proof.ass Mor.suc (natPredT c) Mor.fst ⟫
                 Proof.compCongR Mor.suc (Protop.Proof.ass predRaw c Mor.fst))
                 (Protop.Proof.refl (c ∘ Mor.fst))))
             hPred)
      impIntroValid hEnt)
    (by dsimp only; exact impIntroValid_extEq _)

def natPosToSucPred {Γ : Ob} {θ : Pred Γ} {c : Γ ⟶ Ob.nat}
    (hc : θ ⊢ₜ (natZeroT <ₙ c)) : θ ⊢ₜ (natSucT (natPredT c) =ₜ c) :=
  natEqEraseDelay fun () =>
    let subEq :
        (((natZeroT (Γ := Ob.nat) <ₙ Mor.id) ⇒ₜ (natSucT (natPredT Mor.id) =ₜ Mor.id)) ∘ c) ≅
          ((natZeroT <ₙ c) ⇒ₜ (natSucT (natPredT c) =ₜ c)) :=
      impSubst c (natZeroT (Γ := Ob.nat) <ₙ Mor.id) (natSucT (natPredT Mor.id) =ₜ Mor.id) ⟫
      impCong
        (natLtSubst c natZeroT Mor.id ⟫ natLtCong (natZeroSubst c) (Protop.Proof.leftId c))
        (eqSubstMap c (natSucT (natPredT Mor.id)) Mor.id ⟫
         eqCongTerm
           (Protop.Proof.ass Mor.suc (natPredT Mor.id) c ⟫
            Proof.compCongR Mor.suc (Protop.Proof.ass predRaw Mor.id c ⟫ Proof.compCongR predRaw (Protop.Proof.leftId c)))
           (Protop.Proof.leftId c))
    let hImp := entailsOfValid θ (validCong subEq (validSubst c natPosToSucPredUniv))
    impElim hImp hc

private def natMulLt3Univ :
    ((natSucT ((Mor.fst ∘ Mor.fst) *ₙ natSucT (Mor.snd ∘ Mor.fst)) +ₙ
      ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd *ₙ natSucT (Mor.snd ∘ Mor.fst)))) ≅
     (natSucT ((Mor.fst ∘ Mor.fst) +ₙ Mor.snd) *ₙ natSucT (Mor.snd ∘ Mor.fst))) := Protop.Proof.delay fun () =>
  natPoly3 (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd
    (.add (.suc (.mul (.atom 0) (.suc (.atom 1)))) (.add (.atom 1) (.mul (.atom 2) (.suc (.atom 1)))))
    (.mul (.suc (.add (.atom 0) (.atom 2))) (.suc (.atom 1)))

private theorem natMulLt3Univ_isPure : natMulLt3Univ.isPure = Bool.true := by
  have _ := @natPoly3_isPure
  prove_pure

def natMulLtMono {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hab : θ ⊢ₜ (a <ₙ b)) (hc : θ ⊢ₜ (natZeroT <ₙ c)) : θ ⊢ₜ ((a *ₙ c) <ₙ (b *ₙ c)) :=
  natEqEraseDelay fun () =>
    let hw1 := natLeAddWitness hab
    let hw2 := natPosToSucPred hc
    let u := b -ₙ natSucT a
    let c0 := natPredT c
    let wit := c0 +ₙ (u *ₙ natSucT c0)
    let m := Mor.pair (Mor.pair a c0) u
    let pa := natProj3_1 a c0 u
    let pc0 := natProj3_2 a c0 u
    let pu := natProj3_3 a c0 u
    let psc0 : (natSucT (Mor.snd ∘ Mor.fst) ∘ m) ≅ natSucT c0 :=
      Protop.Proof.ass Mor.suc (Mor.snd ∘ Mor.fst) m ⟫ Proof.compCongR Mor.suc pc0
    let p1 : ((natSucT ((Mor.fst ∘ Mor.fst) *ₙ natSucT (Mor.snd ∘ Mor.fst)) +ₙ
        ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd *ₙ natSucT (Mor.snd ∘ Mor.fst)))) ∘ m) ≅
        (natSucT (a *ₙ natSucT c0) +ₙ wit) :=
      binComp add m
        (natSucT ((Mor.fst ∘ Mor.fst) *ₙ natSucT (Mor.snd ∘ Mor.fst)))
        ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd *ₙ natSucT (Mor.snd ∘ Mor.fst))) ⟫
      binCong add
        (Protop.Proof.ass Mor.suc ((Mor.fst ∘ Mor.fst) *ₙ natSucT (Mor.snd ∘ Mor.fst)) m ⟫
         Proof.compCongR Mor.suc
           (binComp mul m (Mor.fst ∘ Mor.fst) (natSucT (Mor.snd ∘ Mor.fst)) ⟫ binCong mul pa psc0))
        (binComp add m (Mor.snd ∘ Mor.fst) (Mor.snd *ₙ natSucT (Mor.snd ∘ Mor.fst)) ⟫
         binCong add pc0
           (binComp mul m Mor.snd (natSucT (Mor.snd ∘ Mor.fst)) ⟫ binCong mul pu psc0))
    let p2 : ((natSucT ((Mor.fst ∘ Mor.fst) +ₙ Mor.snd) *ₙ natSucT (Mor.snd ∘ Mor.fst)) ∘ m) ≅
        (natSucT (a +ₙ u) *ₙ natSucT c0) :=
      binComp mul m (natSucT ((Mor.fst ∘ Mor.fst) +ₙ Mor.snd)) (natSucT (Mor.snd ∘ Mor.fst)) ⟫
      binCong mul
        (Protop.Proof.ass Mor.suc ((Mor.fst ∘ Mor.fst) +ₙ Mor.snd) m ⟫
         Proof.compCongR Mor.suc (binComp add m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong add pa pu))
        psc0
    let hEq : θ ⊢ₜ ((natSucT (a *ₙ natSucT c0) +ₙ wit) =ₜ (natSucT (a +ₙ u) *ₙ natSucT c0)) :=
      entailsOfValid θ (eqOfProof (Protop.Proof.sym p1 ⟫ Proof.compCongL natMulLt3Univ m ⟫ p2))
    let hSub : θ ⊢ₜ ((natSucT (a *ₙ c) +ₙ wit) =ₜ (b *ₙ c)) :=
      eqTrans
        (eqBinCong add
          (eqCong Mor.suc (eqBinCong mul (eqReflEntails θ a) (eqSymm hw2)))
          (eqReflEntails θ wit))
        (eqTrans hEq (eqBinCong mul
          (eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (addSucL_cong a u)))) hw1)
          hw2))
    natLeOfAdd (natSucT (a *ₙ c)) (b *ₙ c) wit hSub

private def natMulLeCancelRUniv :
    Valid (((natZeroT <ₙ Mor.snd) ∧ₜ (((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ≤ₙ ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.fst) ≤ₙ (Mor.snd ∘ Mor.fst))) := Protop.Proof.delay fun () =>
  let a3 : ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let b3 : ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let c3 : ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let ant := (natZeroT <ₙ c3) ∧ₜ ((a3 *ₙ c3) ≤ₙ (b3 *ₙ c3))
  let hc : ant ⊢ₜ (natZeroT <ₙ c3) := andElim1 _ _
  let hle : ant ⊢ₜ ((a3 *ₙ c3) ≤ₙ (b3 *ₙ c3)) := andElim2 _ _
  let hCancel : ant ⊢ₜ (a3 ≤ₙ b3) :=
    orElimCtx (entailsOfValid ant (natLeDecidable a3 b3))
      (andElim2 ant (a3 ≤ₙ b3))
      (let hba := natNotLeToLt (andElim2 ant (¬ₜ (a3 ≤ₙ b3)))
       let hMulLt := natMulLtMono hba (entailsTrans (andElim1 _ _) hc)
       notElim (natLtToNotLe hMulLt) (entailsTrans (andElim1 _ _) hle) (a3 ≤ₙ b3))
  impIntroValid hCancel

def natMulLeCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hc : θ ⊢ₜ (natZeroT <ₙ c)) (hle : θ ⊢ₜ ((a *ₙ c) ≤ₙ (b *ₙ c))) : θ ⊢ₜ (a ≤ₙ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := natProj3_1 a b c
  let pb := natProj3_2 a b c
  let pc := natProj3_3 a b c
  let hLtSubst : ((natZeroT <ₙ Mor.snd) ∘ m) ≅ (natZeroT <ₙ c) :=
    natLtSubst m natZeroT Mor.snd ⟫ natLtCong (natZeroSubst m) pc
  let hMulLeSubst : ((((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ≤ₙ ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd)) ∘ m) ≅
      ((a *ₙ c) ≤ₙ (b *ₙ c)) :=
    natLeSubst m ((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd) ⟫
    natLeCong
      (binComp mul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong mul pa pc)
      (binComp mul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong mul pb pc)
  let hAbSubst : (((Mor.fst ∘ Mor.fst) ≤ₙ (Mor.snd ∘ Mor.fst)) ∘ m) ≅ (a ≤ₙ b) :=
    natLeSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ natLeCong pa pb
  let subEq :=
    impSubst m
      ((natZeroT <ₙ Mor.snd) ∧ₜ (((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ≤ₙ ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd)))
      ((Mor.fst ∘ Mor.fst) ≤ₙ (Mor.snd ∘ Mor.fst)) ⟫
    impCong
      (andSubst m (natZeroT <ₙ Mor.snd) (((Mor.fst ∘ Mor.fst) *ₙ Mor.snd) ≤ₙ ((Mor.snd ∘ Mor.fst) *ₙ Mor.snd)) ⟫
       andCong hLtSubst hMulLeSubst)
      hAbSubst
  let hImp : θ ⊢ₜ (((natZeroT <ₙ c) ∧ₜ ((a *ₙ c) ≤ₙ (b *ₙ c))) ⇒ₜ (a ≤ₙ b)) :=
    entailsOfValid θ (validCong subEq (validSubst m natMulLeCancelRUniv))
  impElim hImp (andIntro hc hle)

def natMulCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (hc : θ ⊢ₜ (natZeroT <ₙ c)) (heq : θ ⊢ₜ ((a *ₙ c) =ₜ (b *ₙ c))) : θ ⊢ₜ (a =ₜ b) :=
  let h1 := eqTrans (eqBinCong monus heq (eqReflEntails θ (b *ₙ c))) (natLeRefl θ (b *ₙ c))
  let h2 := eqTrans (eqBinCong monus (eqSymm heq) (eqReflEntails θ (a *ₙ c))) (natLeRefl θ (a *ₙ c))
  natLeAntisym (natMulLeCancelR hc h1) (natMulLeCancelR hc h2)

private def natMulPosOfPosUniv :
    Valid (((natZeroT <ₙ Mor.fst (X := Ob.nat) (Y := Ob.nat)) ∧ₜ
            (natZeroT <ₙ Mor.snd (X := Ob.nat) (Y := Ob.nat))) ⇒ₜ
           (natZeroT <ₙ (Mor.fst *ₙ Mor.snd))) :=
  Protop.Proof.delayFalse
    (fun () =>
      let θ : Pred (Ob.nat ×ₜ Ob.nat) := (natZeroT <ₙ Mor.fst) ∧ₜ (natZeroT <ₙ Mor.snd)
      let a : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.fst
      let b : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
      let ha : θ ⊢ₜ (natZeroT <ₙ a) := andElim1 _ _
      let hb : θ ⊢ₜ (natZeroT <ₙ b) := andElim2 _ _
      let hZero : θ ⊢ₜ ((natZeroT *ₙ b) =ₜ natZeroT) := entailsOfValid θ (eqOfProof (mulZeroL_cong b))
      impIntroValid
        (eqTrans
          (eqBinCong monus (eqCong Mor.suc (eqSymm hZero)) (eqReflEntails θ (a *ₙ b)))
          (natMulLtMono ha hb)))
    (by dsimp only; exact impIntroValid_extEq _)

def natMulPosOfPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (ha : θ ⊢ₜ (natZeroT <ₙ a)) (hb : θ ⊢ₜ (natZeroT <ₙ b)) : θ ⊢ₜ (natZeroT <ₙ (a *ₙ b)) :=
  let m := Mor.pair a b
  let subEq :
      ((((natZeroT <ₙ Mor.fst (X := Ob.nat) (Y := Ob.nat)) ∧ₜ
         (natZeroT <ₙ Mor.snd (X := Ob.nat) (Y := Ob.nat))) ⇒ₜ
        (natZeroT <ₙ (Mor.fst *ₙ Mor.snd))) ∘ m) ≅
        (((natZeroT <ₙ a) ∧ₜ (natZeroT <ₙ b)) ⇒ₜ (natZeroT <ₙ (a *ₙ b))) :=
    impSubst m _ _ ⟫
    impCong
      (andSubst m _ _ ⟫
       andCong
         (natLtSubst m natZeroT Mor.fst ⟫ natLtCong (natZeroSubst m) (Protop.Proof.pair1 a b))
         (natLtSubst m natZeroT Mor.snd ⟫ natLtCong (natZeroSubst m) (Protop.Proof.pair2 a b)))
      (natLtSubst m natZeroT (Mor.fst *ₙ Mor.snd) ⟫
       natLtCong (natZeroSubst m)
         (binComp mul m Mor.fst Mor.snd ⟫ binCong mul (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)))
  let hImp := entailsOfValid θ (validCong subEq (validSubst m natMulPosOfPosUniv))
  impElim hImp (andIntro ha hb)

def natCaseOfLeSuc {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a ≤ₙ natSucT b)) : θ ⊢ₜ ((a ≤ₙ b) ∨ₜ (a =ₜ natSucT b)) :=
  let wit := natSucT b -ₙ a
  let hw := natLeAddWitness h
  natCaseAt wit
    (orIntro2Ctx
      (eqTrans (eqSymm (addZeroR _ a))
        (eqTrans (eqBinCong add (eqReflEntails _ a) (eqSymm (andElim2 _ (wit =ₜ natZeroT))))
          (entailsTrans (andElim1 _ _) hw))))
    (let C := (θ ∘ Mor.fst) ∧ₜ ((wit ∘ Mor.fst) =ₜ natSucT Mor.snd)
     let hw1 : C ⊢ₜ (((a ∘ Mor.fst) +ₙ (wit ∘ Mor.fst)) =ₜ (natSucT b ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C)
         (eqSubstMap Mor.fst (a +ₙ wit) (natSucT b) ⟫ eqCongTerm (binComp add Mor.fst a wit) (Protop.Proof.refl _))
         (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hw))
     let hEq : C ⊢ₜ (natSucT ((a ∘ Mor.fst) +ₙ Mor.snd) =ₜ natSucT (b ∘ Mor.fst)) :=
       eqTrans
         (entailsOfValid C (eqOfProof (Protop.Proof.sym (addSucR_cong (a ∘ Mor.fst) Mor.snd))))
         (eqTrans
           (eqBinCong add (eqReflEntails C (a ∘ Mor.fst)) (eqSymm (andElim2 _ _)))
           (eqTrans hw1 (entailsOfValid C (eqOfProof (Protop.Proof.ass Mor.suc b Mor.fst)))))
     let hLe0 : C ⊢ₜ ((a ∘ Mor.fst) ≤ₙ (b ∘ Mor.fst)) :=
       natLeOfAdd (a ∘ Mor.fst) (b ∘ Mor.fst) Mor.snd (sucInj hEq)
     entailsCong (Protop.Proof.refl C)
       (Protop.Proof.sym (orSubst Mor.fst (a ≤ₙ b) (a =ₜ natSucT b)))
       (orIntro1Ctx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (natLeSubst Mor.fst a b)) hLe0)))

def natAddSubOfLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a ≤ₙ b)) : θ ⊢ₜ ((a +ₙ (b -ₙ a)) =ₜ b) :=
  natLeAddWitness h

def natSubAddOfLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a ≤ₙ b)) : θ ⊢ₜ (((b -ₙ a) +ₙ a) =ₜ b) :=
  eqTrans (addComm θ (b -ₙ a) a) (natLeAddWitness h)

def natEqBoolTrueOfEq {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a =ₜ b)) : θ ⊢ₜ (natEqBoolT a b =ₜ natNumT 1) :=
  let d := (a -ₙ b) +ₙ (b -ₙ a)
  let hd0 : θ ⊢ₜ (d =ₜ natZeroT) :=
    eqTrans
      (eqBinCong add
        (eqTrans (eqBinCong monus h (eqReflEntails θ b)) (entailsOfValid θ (eqOfProof (monusSelf_cong b))))
        (eqTrans (eqBinCong monus (eqReflEntails θ b) h) (entailsOfValid θ (eqOfProof (monusSelf_cong b)))))
      (entailsOfValid θ (eqOfProof (addZeroL_cong natZeroT)))
  let eqDef : natEqBoolT a b ≅ natCondT d (natNumT 1) natZeroT :=
    Protop.Proof.ass condNat
      (Mor.pair (add ∘ Mor.pair monus (monus ∘ Mor.pair Mor.snd Mor.fst))
        (Mor.pair (Mor.numeral 1) Mor.zero ∘ Mor.bang (Ob.nat ×ₜ Ob.nat)))
      (Mor.pair a b) ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ (Mor.pair a b) ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass add (Mor.pair monus (monus ∘ Mor.pair Mor.snd Mor.fst)) (Mor.pair a b) ⟫
          Proof.compCongR add
            (Protop.Proof.pairComp monus (monus ∘ Mor.pair Mor.snd Mor.fst) (Mor.pair a b) ⟫
             Protop.Proof.pairCong (Protop.Proof.refl (a -ₙ b))
               (Protop.Proof.ass monus (Mor.pair Mor.snd Mor.fst) (Mor.pair a b) ⟫
                Proof.compCongR monus (Proof.swapPair a b))))
         (Protop.Proof.ass (Mor.pair (Mor.numeral 1) Mor.zero) (Mor.bang (Ob.nat ×ₜ Ob.nat)) (Mor.pair a b) ⟫
          Proof.compCongR (Mor.pair (Mor.numeral 1) Mor.zero) (Proof.bangComp (Mor.pair a b)) ⟫
          Protop.Proof.pairComp (Mor.numeral 1) Mor.zero (Mor.bang Γ)))
  eqTrans (entailsOfValid θ (eqOfProof eqDef))
    (eqTrans (eqCong condNat (eqPairIntro hd0 (eqReflEntails θ _)))
      (entailsOfValid θ (eqOfProof (condNatZero_cong (natNumT 1) natZeroT))))

def natEqBoolFalseOfNe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ¬ₜ (a =ₜ b)) : θ ⊢ₜ (natEqBoolT a b =ₜ natZeroT) :=
  let d := (a -ₙ b) +ₙ (b -ₙ a)
  let eqDef : natEqBoolT a b ≅ natCondT d (natNumT 1) natZeroT :=
    Protop.Proof.ass condNat
      (Mor.pair (add ∘ Mor.pair monus (monus ∘ Mor.pair Mor.snd Mor.fst))
        (Mor.pair (Mor.numeral 1) Mor.zero ∘ Mor.bang (Ob.nat ×ₜ Ob.nat)))
      (Mor.pair a b) ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ (Mor.pair a b) ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass add (Mor.pair monus (monus ∘ Mor.pair Mor.snd Mor.fst)) (Mor.pair a b) ⟫
          Proof.compCongR add
            (Protop.Proof.pairComp monus (monus ∘ Mor.pair Mor.snd Mor.fst) (Mor.pair a b) ⟫
             Protop.Proof.pairCong (Protop.Proof.refl (a -ₙ b))
               (Protop.Proof.ass monus (Mor.pair Mor.snd Mor.fst) (Mor.pair a b) ⟫
                Proof.compCongR monus (Proof.swapPair a b))))
         (Protop.Proof.ass (Mor.pair (Mor.numeral 1) Mor.zero) (Mor.bang (Ob.nat ×ₜ Ob.nat)) (Mor.pair a b) ⟫
          Proof.compCongR (Mor.pair (Mor.numeral 1) Mor.zero) (Proof.bangComp (Mor.pair a b)) ⟫
          Protop.Proof.pairComp (Mor.numeral 1) Mor.zero (Mor.bang Γ)))
  natCaseAt d
    (let ant := θ ∧ₜ (d =ₜ natZeroT)
     let parts := addEqZero (andElim2 θ (d =ₜ natZeroT))
     let hEq : ant ⊢ₜ (a =ₜ b) := natLeAntisym (andElim1Ctx parts) (andElim2Ctx parts)
     ffElimCtx (impElim (entailsTrans (andElim1 _ _) h) hEq) (natEqBoolT a b =ₜ natZeroT))
    (let C := (θ ∘ Mor.fst) ∧ₜ ((d ∘ Mor.fst) =ₜ natSucT Mor.snd)
     let eqSub : (natEqBoolT a b ∘ Mor.fst) ≅ natCondT (d ∘ Mor.fst) (natNumT 1) natZeroT :=
       Proof.compCongL eqDef Mor.fst ⟫
       Protop.Proof.ass condNat (Mor.pair d (Mor.pair (natNumT 1) natZeroT)) Mor.fst ⟫
       Proof.compCongR condNat
         (Protop.Proof.pairComp d (Mor.pair (natNumT 1) natZeroT) Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.refl (d ∘ Mor.fst))
            (Protop.Proof.pairComp (natNumT 1) natZeroT Mor.fst ⟫
             Protop.Proof.pairCong (natNumSubst 1 Mor.fst) (natZeroSubst Mor.fst)))
     let hRes : C ⊢ₜ ((natEqBoolT a b ∘ Mor.fst) =ₜ natZeroT) :=
       eqTrans
         (entailsOfValid C (eqOfProof eqSub))
         (eqTrans
           (eqCong condNat (eqPairIntro (andElim2 _ _) (eqReflEntails C _)))
           (entailsOfValid C (eqOfProof (condNatSuc_cong Mor.snd (natNumT 1) natZeroT))))
     entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubstMap Mor.fst (natEqBoolT a b) natZeroT ⟫
       eqCongTerm (Protop.Proof.refl (natEqBoolT a b ∘ Mor.fst)) (natZeroSubst Mor.fst))) hRes)

def natEqBoolSpec {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid ((natEqBoolT a b =ₜ natNumT 1) ⇔ₜ (a =ₜ b)) :=
  let hFwd : (natEqBoolT a b =ₜ natNumT 1) ⊢ₜ (a =ₜ b) :=
    orElimCtx (entailsOfValid _ (natEqDecidable a b))
      (andElim2 _ (a =ₜ b))
      (let ant := (natEqBoolT a b =ₜ natNumT 1) ∧ₜ ¬ₜ (a =ₜ b)
       let h0 := natEqBoolFalseOfNe (andElim2 _ (¬ₜ (a =ₜ b)))
       let h10 : ant ⊢ₜ (natNumT 1 =ₜ natZeroT) :=
         eqTrans (eqSymm (andElim1 _ (¬ₜ (a =ₜ b)))) h0
       ffElimCtx (sucNeZero (eqTrans (entailsOfValid ant (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _))))) h10))
         (a =ₜ b))
  iffIntroValid hFwd (natEqBoolTrueOfEq (entailsRefl (a =ₜ b)))

theorem natLtIffNotLe_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLtIffNotLe a b).isPure = Bool.true := by prove_pure

theorem natLeTotality_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeTotality a b).isPure = Bool.true := by prove_pure

theorem natLtDecidable_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLtDecidable a b).isPure = Bool.true := by prove_pure

theorem natTrichotomy_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natTrichotomy a b).isPure = Bool.true := by prove_pure

theorem natLtIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ a)} (hh : h.isPure = Bool.true) :
    (natLtIrrefl h).isPure = Bool.true := by prove_pure

theorem natLtTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a <ₙ b)} {hbc : θ ⊢ₜ (b <ₙ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (natLtTrans hab hbc).isPure = Bool.true := by prove_pure

theorem natLtOfLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a ≤ₙ b)} {hbc : θ ⊢ₜ (b <ₙ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (natLtOfLeOfLt hab hbc).isPure = Bool.true := by prove_pure

theorem natLtOfLtOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a <ₙ b)} {hbc : θ ⊢ₜ (b ≤ₙ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (natLtOfLtOfLe hab hbc).isPure = Bool.true := by prove_pure

theorem natAddLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a ≤ₙ b)} {hcd : θ ⊢ₜ (c ≤ₙ d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (natAddLeMono hab hcd).isPure = Bool.true := by
  have _ := natAdd4SwapUniv_isPure
  have _ := @natProj4_1_isPure
  have _ := @natProj4_2_isPure
  have _ := @natProj4_3_isPure
  have _ := @natProj4_4_isPure
  prove_pure

theorem natAddLeCancelL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a +ₙ b) ≤ₙ (a +ₙ c))} (hh : h.isPure = Bool.true) :
    (natAddLeCancelL h).isPure = Bool.true := by prove_pure

theorem natAddLeCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a +ₙ c) ≤ₙ (b +ₙ c))} (hh : h.isPure = Bool.true) :
    (natAddLeCancelR h).isPure = Bool.true := by prove_pure

theorem natAddLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a <ₙ b)} {hcd : θ ⊢ₜ (c ≤ₙ d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (natAddLtMonoL hab hcd).isPure = Bool.true := by
  have _ := natAddLeMono_isPure h1 h2
  prove_pure

theorem natAddLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a ≤ₙ b)} {hcd : θ ⊢ₜ (c <ₙ d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (natAddLtMonoR hab hcd).isPure = Bool.true := by
  have _ := natAddLeMono_isPure h1 h2
  prove_pure

theorem natMulLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a ≤ₙ b)} {hcd : θ ⊢ₜ (c ≤ₙ d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (natMulLeMono hab hcd).isPure = Bool.true := by
  have _ := natMulAdd4Univ_isPure
  have _ := @natProj4_1_isPure
  have _ := @natProj4_2_isPure
  have _ := @natProj4_3_isPure
  have _ := @natProj4_4_isPure
  prove_pure

private theorem natPosToSucPredUniv_isPure : natPosToSucPredUniv.isPure = Bool.true := by
  prove_pure

theorem natPosToSucPred_isPure {Γ : Ob} {θ : Pred Γ} {c : Γ ⟶ Ob.nat}
    {hc : θ ⊢ₜ (natZeroT <ₙ c)} (hhc : hc.isPure = Bool.true) :
    (natPosToSucPred hc).isPure = Bool.true := by
  have _ := natPosToSucPredUniv_isPure
  have _ := @natLtSubst_isPure
  have _ := @natZeroSubst_isPure
  have _ := @natLtCong_isPure
  have _ := @impSubst_isPure
  have _ := @impCong_isPure
  prove_pure

theorem natMulLtMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hab : θ ⊢ₜ (a <ₙ b)} {hc : θ ⊢ₜ (natZeroT <ₙ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (natMulLtMono hab hc).isPure = Bool.true := by
  have _ := natPosToSucPred_isPure h2
  have _ := natMulLt3Univ_isPure
  have _ := @natProj3_1_isPure
  have _ := @natProj3_2_isPure
  have _ := @natProj3_3_isPure
  prove_pure

private theorem natMulLeCancelRUniv_isPure : natMulLeCancelRUniv.isPure = Bool.true := by
  have _ := @natMulLtMono_isPure
  have _ := @natLtToNotLe_isPure
  have _ := @natNotLeToLt_isPure
  prove_pure

theorem natMulLeCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hc : θ ⊢ₜ (natZeroT <ₙ c)} {hle : θ ⊢ₜ ((a *ₙ c) ≤ₙ (b *ₙ c))}
    (h1 : hc.isPure = Bool.true) (h2 : hle.isPure = Bool.true) :
    (natMulLeCancelR hc hle).isPure = Bool.true := by
  have _ := natMulLeCancelRUniv_isPure
  have _ := @natProj3_1_isPure
  have _ := @natProj3_2_isPure
  have _ := @natProj3_3_isPure
  have _ := @natZeroSubst_isPure
  have _ := @natLeSubst_isPure
  have _ := @natLtSubst_isPure
  have _ := @natLeCong_isPure
  have _ := @natLtCong_isPure
  have _ := @andSubst_isPure
  have _ := @andCong_isPure
  have _ := @impSubst_isPure
  have _ := @impCong_isPure
  prove_pure

theorem natMulCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    {hc : θ ⊢ₜ (natZeroT <ₙ c)} {heq : θ ⊢ₜ ((a *ₙ c) =ₜ (b *ₙ c))}
    (h1 : hc.isPure = Bool.true) (h2 : heq.isPure = Bool.true) :
    (natMulCancelR hc heq).isPure = Bool.true := by
  have _ := @natMulLeCancelR_isPure
  prove_pure

private theorem natMulPosOfPosUniv_isPure : natMulPosOfPosUniv.isPure = Bool.true := by
  have _ := @natMulLtMono_isPure
  prove_pure

theorem natMulPosOfPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {ha : θ ⊢ₜ (natZeroT <ₙ a)} {hb : θ ⊢ₜ (natZeroT <ₙ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (natMulPosOfPos ha hb).isPure = Bool.true := by
  have _ := natMulPosOfPosUniv_isPure
  have _ := @natZeroSubst_isPure
  have _ := @natLtSubst_isPure
  have _ := @natLtCong_isPure
  have _ := @andSubst_isPure
  have _ := @andCong_isPure
  have _ := @impSubst_isPure
  have _ := @impCong_isPure
  prove_pure

theorem natCaseOfLeSuc_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a ≤ₙ natSucT b)} (hh : h.isPure = Bool.true) :
    (natCaseOfLeSuc h).isPure = Bool.true := by prove_pure

theorem natAddSubOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a ≤ₙ b)} (hh : h.isPure = Bool.true) :
    (natAddSubOfLe h).isPure = Bool.true := by prove_pure

theorem natSubAddOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a ≤ₙ b)} (hh : h.isPure = Bool.true) :
    (natSubAddOfLe h).isPure = Bool.true := by prove_pure

theorem natEqBoolTrueOfEq_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a =ₜ b)} (hh : h.isPure = Bool.true) :
    (natEqBoolTrueOfEq h).isPure = Bool.true := by prove_pure

theorem natEqBoolFalseOfNe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ¬ₜ (a =ₜ b)} (hh : h.isPure = Bool.true) :
    (natEqBoolFalseOfNe h).isPure = Bool.true := by prove_pure

theorem natEqBoolSpec_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natEqBoolSpec a b).isPure = Bool.true := by
  have _ := @natEqBoolTrueOfEq_isPure
  have _ := @natEqBoolFalseOfNe_isPure
  prove_pure

-- ============================================================
-- 7. Powers of 2 and 3 (`pow2`, `pow3`, `pow8LePow9`)
-- ============================================================

def pow3 : Ob.nat ⟶ Ob.nat :=
  Mor.natRec (Mor.numeral 1) (mul ∘ Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id)

theorem pow3_isPure : pow3.isPure = Bool.true := by prove_pure

def natPow3T {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  pow3 ∘ n

theorem natPow3T_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (natPow3T n).isPure = Bool.true :=
  have _ := pow3_isPure
  by prove_pure

def pow3Zero_cong {Γ : Ob} :
    natPow3T (natZeroT (Γ := Γ)) ≅ natNumT 1 :=
  Protop.Proof.sym (Protop.Proof.ass pow3 Mor.zero (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.recZ (Mor.numeral 1) (mul ∘ Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id)) (Mor.bang Γ)

def pow3Suc_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    natPow3T (natSucT n) ≅ (natNumT 3 *ₙ natPow3T n) :=
  Protop.Proof.sym (Protop.Proof.ass pow3 Mor.suc n) ⟫
  Proof.compCongL (Protop.Proof.recS (Mor.numeral 1) (mul ∘ Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id)) n ⟫
  Protop.Proof.ass (mul ∘ Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id) pow3 n ⟫
  Protop.Proof.ass mul (Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id) (pow3 ∘ n) ⟫
  Proof.compCongR mul
    (Protop.Proof.pairComp (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id (pow3 ∘ n) ⟫
     Protop.Proof.pairCong (natNumSubst 3 (pow3 ∘ n)) (Protop.Proof.leftId (pow3 ∘ n)))

def pow2SucMul_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    natPow2T (natSucT n) ≅ (natNumT 2 *ₙ natPow2T n) :=
  pow2Suc_cong n ⟫
  natPoly1 (natPow2T n) (.add (.atom 0) (.atom 0)) (.mul (.num 2) (.atom 0))

theorem pow3Zero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (pow3Zero_cong (Γ := Γ)).isPure = Bool.true :=
  have _ := pow3_isPure
  by prove_pure

theorem pow3Suc_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (pow3Suc_cong n).isPure = Bool.true :=
  have _ := pow3_isPure
  by prove_pure

theorem pow2SucMul_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (pow2SucMul_cong n).isPure = Bool.true := by prove_pure

private def natTopZeroEq : (Mor.zero : Ob.top ⟶ Ob.nat) ≅ natZeroT :=
  Protop.Proof.sym (Protop.Proof.rightId Mor.zero) ⟫
  Proof.compCongR Mor.zero (Protop.Proof.term Mor.id (Mor.bang Ob.top))

private def natTopOneEq : (Mor.numeral 1 : Ob.top ⟶ Ob.nat) ≅ natNumT 1 :=
  Protop.Proof.sym (Protop.Proof.rightId (Mor.numeral 1)) ⟫
  Proof.compCongR (Mor.numeral 1) (Protop.Proof.term Mor.id (Mor.bang Ob.top))

private def pow2ZeroUniv : (pow2 ∘ Mor.zero) ≅ natNumT 1 :=
  Protop.Proof.recZ (Mor.numeral 1) (add ∘ Mor.pair Mor.id Mor.id) ⟫ natTopOneEq

private def pow2SucUniv : (pow2 ∘ Mor.suc) ≅ (pow2 +ₙ pow2) :=
  Protop.Proof.recS (Mor.numeral 1) (add ∘ Mor.pair Mor.id Mor.id) ⟫
  Protop.Proof.ass add (Mor.pair Mor.id Mor.id) pow2 ⟫
  Proof.compCongR add
    (Protop.Proof.pairComp Mor.id Mor.id pow2 ⟫
     Protop.Proof.pairCong (Protop.Proof.leftId pow2) (Protop.Proof.leftId pow2))

private theorem pow2Univ_isPure :
    (natTopZeroEq.isPure = Bool.true) ∧ (natTopOneEq.isPure = Bool.true) ∧
    (pow2ZeroUniv.isPure = Bool.true) ∧ (pow2SucUniv.isPure = Bool.true) := by
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

private def pow2PosUniv : Valid (natZeroT <ₙ pow2) := Protop.Proof.delay fun () =>
  let P : Pred Ob.nat := natZeroT <ₙ pow2
  let h0 : Valid (P ∘ Mor.zero) :=
    let h1 : Valid (natZeroT (Γ := Ob.top) <ₙ natSucT natZeroT) :=
      validOfTt (natZeroLtSuc (tt (Γ := Ob.top)) natZeroT)
    validCong
      (Protop.Proof.sym
        (natLtSubst Mor.zero natZeroT pow2 ⟫
         natLtCong (natZeroSubst Mor.zero) (pow2ZeroUniv ⟫ natNumSucc_cong 0)))
      h1
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    let h0Lt := natAddLtMonoL (entailsRefl P) (natZeroLe P pow2)
    let hStep : P ⊢ₜ (natZeroT <ₙ (pow2 +ₙ pow2)) :=
      entailsCong (Protop.Proof.refl P)
        (natLtCong (addZeroL_cong natZeroT) (Protop.Proof.refl (pow2 +ₙ pow2)))
        h0Lt
    let eqP : (P ∘ Mor.suc) ≅ (natZeroT <ₙ (pow2 +ₙ pow2)) :=
      natLtSubst Mor.suc natZeroT pow2 ⟫
      natLtCong (natZeroSubst Mor.suc) pow2SucUniv
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqP) hStep
  natIndClosed h0 hS

private theorem pow2PosUniv_isPure : pow2PosUniv.isPure = Bool.true := by prove_pure

def pow2Pos {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) : θ ⊢ₜ (natZeroT <ₙ natPow2T n) :=
  let eqP : ((natZeroT <ₙ pow2) ∘ n) ≅ (natZeroT <ₙ natPow2T n) :=
    natLtSubst n natZeroT pow2 ⟫
    natLtCong (natZeroSubst n) (Protop.Proof.refl (natPow2T n))
  entailsOfValid θ (validCong eqP (validSubst n pow2PosUniv))

theorem pow2Pos_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (pow2Pos θ n).isPure = Bool.true := by
  have _ := pow2PosUniv_isPure
  prove_pure

private def pow2GeSuccUniv : Valid (Mor.suc ≤ₙ pow2) := Protop.Proof.delay fun () =>
  let P : Pred Ob.nat := Mor.suc ≤ₙ pow2
  let h0 : Valid (P ∘ Mor.zero) :=
    validCong
      (Protop.Proof.sym
        (natLeSubst Mor.zero Mor.suc pow2 ⟫
         natLeCong natTopOneEq pow2ZeroUniv))
      (eqOfProof (monusSelf_cong (natNumT 1)))
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    let h1Le : P ⊢ₜ (natNumT (Γ := Ob.nat) 1 ≤ₙ (Mor.suc : Ob.nat ⟶ Ob.nat)) :=
      entailsCong (Protop.Proof.refl P)
        (natLeCong (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Ob.nat)))
          (Protop.Proof.rightId (Mor.suc : Ob.nat ⟶ Ob.nat)))
        (natZeroLtSuc P (Mor.id (X := Ob.nat)))
    let hSum : P ⊢ₜ ((natNumT 1 +ₙ Mor.suc) ≤ₙ (pow2 +ₙ pow2)) :=
      natAddLeMono (natLeTrans h1Le (entailsRefl P)) (entailsRefl P)
    let lhsEq : (Mor.suc ∘ Mor.suc) ≅ (natNumT 1 +ₙ (Mor.suc : Ob.nat ⟶ Ob.nat)) :=
      Proof.compCongR Mor.suc (Protop.Proof.sym (Protop.Proof.rightId Mor.suc)) ⟫
      (natPoly1 (Mor.id (X := Ob.nat)) (.suc (.suc (.atom 0))) (.add (.num 1) (.suc (.atom 0))) :
        natSucT (natSucT Mor.id) ≅ (natNumT 1 +ₙ natSucT Mor.id)) ⟫
      binCong add (Protop.Proof.refl (natNumT 1)) (Protop.Proof.rightId Mor.suc)
    let eqP : (P ∘ Mor.suc) ≅ ((natNumT 1 +ₙ Mor.suc) ≤ₙ (pow2 +ₙ pow2)) :=
      natLeSubst Mor.suc Mor.suc pow2 ⟫ natLeCong lhsEq pow2SucUniv
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqP) hSum
  natIndClosed h0 hS

private theorem pow2GeSuccUniv_isPure : pow2GeSuccUniv.isPure = Bool.true := by prove_pure

def pow2GeSucc {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) : θ ⊢ₜ (natSucT n ≤ₙ natPow2T n) :=
  let eqP : ((Mor.suc ≤ₙ pow2) ∘ n) ≅ (natSucT n ≤ₙ natPow2T n) :=
    natLeSubst n Mor.suc pow2
  entailsOfValid θ (validCong eqP (validSubst n pow2GeSuccUniv))

theorem pow2GeSucc_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (pow2GeSucc θ n).isPure = Bool.true := by
  have _ := pow2GeSuccUniv_isPure
  prove_pure

private def pow2AddUniv : Valid (natPow2T (Mor.fst +ₙ Mor.snd) =ₜ (natPow2T Mor.fst *ₙ natPow2T Mor.snd)) := Protop.Proof.delay fun () =>
  let φ : Pred (Ob.nat ×ₜ Ob.nat) :=
    natPow2T (Mor.snd +ₙ Mor.fst) =ₜ (natPow2T Mor.snd *ₙ natPow2T Mor.fst)
  let hz : Valid (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Ob.nat))) :=
    let p0 := Mor.pair (Mor.id (X := Ob.nat)) (natZeroT (Γ := Ob.nat))
    let eq : (φ ∘ p0) ≅ (natPow2T Mor.id =ₜ natPow2T Mor.id) :=
      eqSubstMap p0 _ _ ⟫
      eqCongTerm
        (Protop.Proof.ass pow2 (Mor.snd +ₙ Mor.fst) p0 ⟫
         Proof.compCongR pow2 (binComp add p0 Mor.snd Mor.fst ⟫
           binCong add (Protop.Proof.pair2 Mor.id natZeroT) (Protop.Proof.pair1 Mor.id natZeroT) ⟫
           addZeroL_cong Mor.id))
        (binComp mul p0 (natPow2T Mor.snd) (natPow2T Mor.fst) ⟫
         binCong mul
           (Protop.Proof.ass pow2 Mor.snd p0 ⟫ Proof.compCongR pow2 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ pow2Zero_cong)
           (Protop.Proof.ass pow2 Mor.fst p0 ⟫ Proof.compCongR pow2 (Protop.Proof.pair1 Mor.id natZeroT)) ⟫
         mulOneL_cong (natPow2T Mor.id))
    validCong (Protop.Proof.sym eq) (eqRefl (natPow2T Mor.id))
  let hS : φ ⊢ₜ (φ ∘ (Mor.id (X := Ob.nat) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Ob.nat) ×ₘ Mor.suc
    let hL : (natPow2T (Mor.snd +ₙ Mor.fst) ∘ m) ≅ (natPow2T (Mor.snd +ₙ Mor.fst) +ₙ natPow2T (Mor.snd +ₙ Mor.fst)) :=
      Protop.Proof.ass pow2 (Mor.snd +ₙ Mor.fst) m ⟫
      Proof.compCongR pow2
        (binComp add m Mor.snd Mor.fst ⟫
         binCong add (Proof.sndProdMap Mor.id Mor.suc) (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) ⟫
         addSucL_cong Mor.snd Mor.fst) ⟫
      pow2Suc_cong (Mor.snd +ₙ Mor.fst)
    let hR : ((natPow2T Mor.snd *ₙ natPow2T Mor.fst) ∘ m) ≅
        ((natPow2T Mor.snd *ₙ natPow2T Mor.fst) +ₙ (natPow2T Mor.snd *ₙ natPow2T Mor.fst)) :=
      binComp mul m (natPow2T Mor.snd) (natPow2T Mor.fst) ⟫
      binCong mul
        (Protop.Proof.ass pow2 Mor.snd m ⟫ Proof.compCongR pow2 (Proof.sndProdMap Mor.id Mor.suc) ⟫ pow2Suc_cong Mor.snd)
        (Protop.Proof.ass pow2 Mor.fst m ⟫ Proof.compCongR pow2 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)) ⟫
      mulDistribR_cong (natPow2T Mor.snd) (natPow2T Mor.snd) (natPow2T Mor.fst)
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm hL hR))
      (eqBinCong add (entailsRefl φ) (entailsRefl φ))
  let hAll := natIndValid hz hS
  let eqOut : (φ ∘ Mor.pair Mor.snd Mor.fst) ≅
      (natPow2T (Mor.fst +ₙ Mor.snd) =ₜ (natPow2T Mor.fst *ₙ natPow2T Mor.snd)) :=
    eqSubstMap (Mor.pair Mor.snd Mor.fst) _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass pow2 (Mor.snd +ₙ Mor.fst) (Mor.pair Mor.snd Mor.fst) ⟫
       Proof.compCongR pow2 (binComp add (Mor.pair Mor.snd Mor.fst) Mor.snd Mor.fst ⟫
         binCong add (Protop.Proof.pair2 Mor.snd Mor.fst) (Protop.Proof.pair1 Mor.snd Mor.fst)))
      (binComp mul (Mor.pair Mor.snd Mor.fst) (natPow2T Mor.snd) (natPow2T Mor.fst) ⟫
       binCong mul
         (Protop.Proof.ass pow2 Mor.snd (Mor.pair Mor.snd Mor.fst) ⟫ Proof.compCongR pow2 (Protop.Proof.pair2 Mor.snd Mor.fst))
         (Protop.Proof.ass pow2 Mor.fst (Mor.pair Mor.snd Mor.fst) ⟫ Proof.compCongR pow2 (Protop.Proof.pair1 Mor.snd Mor.fst)))
  validCong eqOut (validSubst (Mor.pair Mor.snd Mor.fst) hAll)

private theorem pow2AddUniv_isPure : pow2AddUniv.isPure = Bool.true := by prove_pure

def pow2Add_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    natPow2T (m +ₙ n) ≅ (natPow2T m *ₙ natPow2T n) :=
  let eqP : ((natPow2T (Mor.fst +ₙ Mor.snd) =ₜ (natPow2T Mor.fst *ₙ natPow2T Mor.snd)) ∘ Mor.pair m n) ≅
      (natPow2T (m +ₙ n) =ₜ (natPow2T m *ₙ natPow2T n)) :=
    eqSubstMap (Mor.pair m n) _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass pow2 (Mor.fst +ₙ Mor.snd) (Mor.pair m n) ⟫
       Proof.compCongR pow2 (binComp add (Mor.pair m n) Mor.fst Mor.snd ⟫
         binCong add (Protop.Proof.pair1 m n) (Protop.Proof.pair2 m n)))
      (binComp mul (Mor.pair m n) (natPow2T Mor.fst) (natPow2T Mor.snd) ⟫
       binCong mul
         (Protop.Proof.ass pow2 Mor.fst (Mor.pair m n) ⟫ Proof.compCongR pow2 (Protop.Proof.pair1 m n))
         (Protop.Proof.ass pow2 Mor.snd (Mor.pair m n) ⟫ Proof.compCongR pow2 (Protop.Proof.pair2 m n)))
  proofOfEq (validCong eqP (validSubst (Mor.pair m n) pow2AddUniv))

theorem pow2Add_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (pow2Add_cong m n).isPure = Bool.true := by
  have _ := pow2AddUniv_isPure
  prove_pure

def pow2Mono {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (m ≤ₙ n)) : θ ⊢ₜ (natPow2T m ≤ₙ natPow2T n) :=
  let hn := natAddSubOfLe h
  let hPos : θ ⊢ₜ (natNumT 1 ≤ₙ natPow2T (n -ₙ m)) :=
    entailsCong (Protop.Proof.refl θ)
      (natLeCong (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ))) (Protop.Proof.refl (natPow2T (n -ₙ m))))
      (pow2Pos θ (n -ₙ m))
  let hMul : θ ⊢ₜ ((natPow2T m *ₙ natNumT 1) ≤ₙ (natPow2T m *ₙ natPow2T (n -ₙ m))) :=
    natMulLeMono (natLeRefl θ (natPow2T m)) hPos
  let hSum : θ ⊢ₜ (natPow2T m ≤ₙ natPow2T (m +ₙ (n -ₙ m))) :=
    entailsCong (Protop.Proof.refl θ)
      (natLeCong (mulOneR_cong (natPow2T m)) (Protop.Proof.sym (pow2Add_cong m (n -ₙ m))))
      hMul
  eqTrans (eqBinCong monus (eqReflEntails θ (natPow2T m)) (eqCong pow2 (eqSymm hn))) hSum

theorem pow2Mono_isPure {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (m ≤ₙ n)} (hh : h.isPure = Bool.true) :
    (pow2Mono h).isPure = Bool.true := by
  have _ := @pow2Pos_isPure
  have _ := @pow2Add_cong_isPure
  prove_pure

private def pow3ZeroUniv : (pow3 ∘ Mor.zero) ≅ natNumT 1 :=
  Protop.Proof.recZ (Mor.numeral 1) (mul ∘ Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id) ⟫ natTopOneEq

private def pow3SucUniv : (pow3 ∘ Mor.suc) ≅ (natNumT 3 *ₙ pow3) :=
  Protop.Proof.recS (Mor.numeral 1) (mul ∘ Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id) ⟫
  Protop.Proof.ass mul (Mor.pair (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id) pow3 ⟫
  Proof.compCongR mul
    (Protop.Proof.pairComp (Mor.numeral 3 ∘ Mor.bang Ob.nat) Mor.id pow3 ⟫
     Protop.Proof.pairCong (natNumSubst 3 pow3) (Protop.Proof.leftId pow3))

private theorem pow3Univ_isPure : (pow3ZeroUniv.isPure = Bool.true) ∧ (pow3SucUniv.isPure = Bool.true) :=
  have _ := pow3_isPure
  ⟨by prove_pure, by prove_pure⟩

private def pow3PosUniv : Valid (natZeroT <ₙ pow3) := Protop.Proof.delay fun () =>
  let P : Pred Ob.nat := natZeroT <ₙ pow3
  let h0 : Valid (P ∘ Mor.zero) :=
    validCong
      (Protop.Proof.sym (natLtSubst Mor.zero natZeroT pow3 ⟫ natLtCong (natZeroSubst Mor.zero) (pow3ZeroUniv ⟫ natNumSucc_cong 0)))
      (validOfTt (natZeroLtSuc (tt (Γ := Ob.top)) natZeroT))
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    let h3Pos : P ⊢ₜ (natZeroT <ₙ natNumT (Γ := Ob.nat) 3) :=
      entailsCong (Protop.Proof.refl P)
        (natLtCong (Protop.Proof.refl (natZeroT (Γ := Ob.nat))) (Protop.Proof.sym (natNumSucc_cong 2)))
        (natZeroLtSuc P (natNumT (Γ := Ob.nat) 2))
    let step := natMulPosOfPos h3Pos (entailsRefl P)
    let eqP : (P ∘ Mor.suc) ≅ (natZeroT <ₙ (natNumT 3 *ₙ pow3)) :=
      natLtSubst Mor.suc natZeroT pow3 ⟫ natLtCong (natZeroSubst Mor.suc) pow3SucUniv
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqP) step
  natIndClosed h0 hS

private theorem pow3PosUniv_isPure : pow3PosUniv.isPure = Bool.true :=
  have _ := pow3_isPure
  have _ := pow3Univ_isPure
  by prove_pure

def pow3Pos {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) : θ ⊢ₜ (natZeroT <ₙ natPow3T n) :=
  let eqP : ((natZeroT <ₙ pow3) ∘ n) ≅ (natZeroT <ₙ natPow3T n) :=
    natLtSubst n natZeroT pow3 ⟫ natLtCong (natZeroSubst n) (Protop.Proof.refl (natPow3T n))
  entailsOfValid θ (validCong eqP (validSubst n pow3PosUniv))

theorem pow3Pos_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (pow3Pos θ n).isPure = Bool.true := by
  have _ := pow3PosUniv_isPure
  have _ := pow3_isPure
  prove_pure

private def pow8LePow9Univ :
    Valid ((pow2 *ₙ natPow2T (natNumT 2 *ₙ Mor.id)) ≤ₙ natPow3T (natNumT 2 *ₙ Mor.id)) := Protop.Proof.delay fun () =>
  let twoId : Ob.nat ⟶ Ob.nat := natNumT 2 *ₙ Mor.id
  let p2k : Ob.nat ⟶ Ob.nat := pow2 *ₙ natPow2T twoId
  let p3k : Ob.nat ⟶ Ob.nat := natPow3T twoId
  let P : Pred Ob.nat := p2k ≤ₙ p3k
  let h0 : Valid (P ∘ Mor.zero) :=
    let twoZero : (twoId ∘ Mor.zero) ≅ natZeroT :=
      binComp mul Mor.zero (natNumT 2) Mor.id ⟫
      binCong mul (natNumSubst 2 Mor.zero) (Protop.Proof.leftId Mor.zero ⟫ natTopZeroEq) ⟫
      mulZeroR_cong (natNumT 2)
    let eq0 : (P ∘ Mor.zero) ≅ (natNumT 1 ≤ₙ natNumT 1) :=
      natLeSubst Mor.zero p2k p3k ⟫
      natLeCong
        (binComp mul Mor.zero pow2 (natPow2T twoId) ⟫
         binCong mul pow2ZeroUniv
           (Protop.Proof.ass pow2 twoId Mor.zero ⟫ Proof.compCongR pow2 twoZero ⟫ pow2Zero_cong) ⟫
         mulOneR_cong (natNumT 1))
        (Protop.Proof.ass pow3 twoId Mor.zero ⟫ Proof.compCongR pow3 twoZero ⟫ pow3Zero_cong)
    validCong (Protop.Proof.sym eq0) (eqOfProof (monusSelf_cong (natNumT 1)))
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    let eq2Suc : (twoId ∘ Mor.suc) ≅ natSucT (natSucT twoId) :=
      binComp mul Mor.suc (natNumT 2) Mor.id ⟫
      binCong mul (natNumSubst 2 Mor.suc) (Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)) ⟫
      (natPoly1 (Mor.id (X := Ob.nat)) (.mul (.num 2) (.suc (.atom 0))) (.suc (.suc (.mul (.num 2) (.atom 0)))) :
        (natNumT 2 *ₙ natSucT Mor.id) ≅ natSucT (natSucT twoId))
    let lhsS : (p2k ∘ Mor.suc) ≅ (natNumT 8 *ₙ p2k) :=
      let eqPow2n1 : (natPow2T twoId ∘ Mor.suc) ≅ (natNumT 4 *ₙ natPow2T twoId) :=
        Protop.Proof.ass pow2 twoId Mor.suc ⟫
        Proof.compCongR pow2 eq2Suc ⟫
        pow2SucMul_cong (natSucT twoId) ⟫
        binCong mul (Protop.Proof.refl (natNumT 2)) (pow2SucMul_cong twoId) ⟫
        (natPoly1 (natPow2T twoId) (.mul (.num 2) (.mul (.num 2) (.atom 0))) (.mul (.num 4) (.atom 0)) :
          (natNumT 2 *ₙ (natNumT 2 *ₙ natPow2T twoId)) ≅ (natNumT 4 *ₙ natPow2T twoId))
      binComp mul Mor.suc pow2 (natPow2T twoId) ⟫
      binCong mul (pow2SucUniv ⟫ natPoly1 pow2 (.add (.atom 0) (.atom 0)) (.mul (.num 2) (.atom 0))) eqPow2n1 ⟫
      (natPoly2 pow2 (natPow2T twoId)
        (.mul (.mul (.num 2) (.atom 0)) (.mul (.num 4) (.atom 1)))
        (.mul (.num 8) (.mul (.atom 0) (.atom 1))) :
        ((natNumT 2 *ₙ pow2) *ₙ (natNumT 4 *ₙ natPow2T twoId)) ≅ (natNumT 8 *ₙ p2k))
    let rhsS : (p3k ∘ Mor.suc) ≅ (natNumT 9 *ₙ p3k) :=
      Protop.Proof.ass pow3 twoId Mor.suc ⟫
      Proof.compCongR pow3 eq2Suc ⟫
      pow3Suc_cong (natSucT twoId) ⟫
      binCong mul (Protop.Proof.refl (natNumT 3)) (pow3Suc_cong twoId) ⟫
      (natPoly1 p3k (.mul (.num 3) (.mul (.num 3) (.atom 0))) (.mul (.num 9) (.atom 0)) :
        (natNumT 3 *ₙ (natNumT 3 *ₙ p3k)) ≅ (natNumT 9 *ₙ p3k))
    let h89eq : (natNumT (Γ := Ob.nat) 8 +ₙ natNumT 1) ≅ natNumT 9 :=
      natPoly1 (natZeroT (Γ := Ob.nat)) (.add (.num 8) (.num 1)) (.num 9)
    let h8Le9 : P ⊢ₜ (natNumT 8 ≤ₙ natNumT 9) :=
      natLeOfAdd (natNumT 8) (natNumT 9) (natNumT 1) (entailsOfValid P (eqOfProof h89eq))
    let hStep := natMulLeMono h8Le9 (entailsRefl P)
    let eqOut : (P ∘ Mor.suc) ≅ ((natNumT 8 *ₙ p2k) ≤ₙ (natNumT 9 *ₙ p3k)) :=
      natLeSubst Mor.suc p2k p3k ⟫ natLeCong lhsS rhsS
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqOut) hStep
  natIndClosed h0 hS

private theorem pow8LePow9Univ_isPure : pow8LePow9Univ.isPure = Bool.true := by
  have _ := pow3_isPure
  have _ := pow2Univ_isPure
  have _ := pow3Univ_isPure
  have _ := @pow3Suc_cong_isPure
  have _ := @pow2SucMul_cong_isPure
  prove_pure

def pow8LePow9 {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((natPow2T n *ₙ natPow2T (natNumT 2 *ₙ n)) ≤ₙ natPow3T (natNumT 2 *ₙ n)) :=
  let eqP :
      (((pow2 *ₙ natPow2T (natNumT 2 *ₙ Mor.id)) ≤ₙ natPow3T (natNumT 2 *ₙ Mor.id)) ∘ n) ≅
      ((natPow2T n *ₙ natPow2T (natNumT 2 *ₙ n)) ≤ₙ natPow3T (natNumT 2 *ₙ n)) :=
    natLeSubst n _ _ ⟫
    natLeCong
      (binComp mul n pow2 (natPow2T (natNumT 2 *ₙ Mor.id)) ⟫
       binCong mul (Protop.Proof.refl (natPow2T n))
         (Protop.Proof.ass pow2 (natNumT 2 *ₙ Mor.id) n ⟫
          Proof.compCongR pow2 (binComp mul n (natNumT 2) Mor.id ⟫
            binCong mul (natNumSubst 2 n) (Protop.Proof.leftId n))))
      (Protop.Proof.ass pow3 (natNumT 2 *ₙ Mor.id) n ⟫
       Proof.compCongR pow3 (binComp mul n (natNumT 2) Mor.id ⟫
         binCong mul (natNumSubst 2 n) (Protop.Proof.leftId n)))
  entailsOfValid θ (validCong eqP (validSubst n pow8LePow9Univ))

theorem pow8LePow9_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (pow8LePow9 θ n).isPure = Bool.true := by
  have _ := pow8LePow9Univ_isPure
  have _ := pow3_isPure
  prove_pure

-- ============================================================
-- 8. Euclidean Division (`divModSucc`, `natDiv`, `natMod`) and `isqrt`
-- ============================================================

def divModSuccZero_cong {Γ : Ob} (d' : Γ ⟶ Ob.nat) :
    natDivModSuccT natZeroT d' ≅ Mor.pair natZeroT natZeroT :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let zCurry : Ob.top ⟶ (pairNat ^ₜ Ob.nat) :=
    Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  let Γ' := (pairNat ^ₜ Ob.nat) ×ₜ Ob.nat
  let q : Γ' ⟶ Ob.nat := Mor.fst ∘ Mor.eval
  let r : Γ' ⟶ Ob.nat := Mor.snd ∘ Mor.eval
  let atWrap : Γ' ⟶ Ob.nat := monus ∘ Mor.pair Mor.snd r
  let nextQ : Γ' ⟶ Ob.nat := condNat ∘ Mor.pair atWrap (Mor.pair (Mor.suc ∘ q) q)
  let nextR : Γ' ⟶ Ob.nat :=
    condNat ∘ Mor.pair atWrap (Mor.pair (Mor.zero ∘ Mor.bang Γ') (Mor.suc ∘ r))
  let sCurry : (pairNat ^ₜ Ob.nat) ⟶ (pairNat ^ₜ Ob.nat) := Mor.curry (Mor.pair nextQ nextR)
  Protop.Proof.ass Mor.eval (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd) (Mor.pair natZeroT d') ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (divModSuccCurried ∘ Mor.fst) Mor.snd (Mor.pair natZeroT d') ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass divModSuccCurried Mor.fst (Mor.pair natZeroT d') ⟫
        Proof.compCongR divModSuccCurried (Protop.Proof.pair1 natZeroT d') ⟫
        Protop.Proof.sym (Protop.Proof.ass divModSuccCurried Mor.zero (Mor.bang Γ)) ⟫
        Proof.compCongL (Protop.Proof.recZ zCurry sCurry) (Mor.bang Γ))
       (Protop.Proof.pair2 natZeroT d')) ⟫
  Protop.Proof.betaExp (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.bang Γ) d' ⟫
  Protop.Proof.ass (Mor.pair Mor.zero Mor.zero) (Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.pair (Mor.bang Γ) d') ⟫
  Proof.compCongR (Mor.pair Mor.zero Mor.zero) (Proof.bangComp (Mor.pair (Mor.bang Γ) d')) ⟫
  Protop.Proof.pairComp Mor.zero Mor.zero (Mor.bang Γ)

def divModSuccSuc_cong {Γ : Ob} (a d' : Γ ⟶ Ob.nat) :
    natDivModSuccT (natSucT a) d' ≅
      let dm := natDivModSuccT a d'
      let q := Mor.fst ∘ dm
      let r := Mor.snd ∘ dm
      Mor.pair (natCondT (d' -ₙ r) (natSucT q) q) (natCondT (d' -ₙ r) natZeroT (natSucT r)) :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let zCurry : Ob.top ⟶ (pairNat ^ₜ Ob.nat) :=
    Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  let Γ' := (pairNat ^ₜ Ob.nat) ×ₜ Ob.nat
  let q' : Γ' ⟶ Ob.nat := Mor.fst ∘ Mor.eval
  let r' : Γ' ⟶ Ob.nat := Mor.snd ∘ Mor.eval
  let atWrap : Γ' ⟶ Ob.nat := monus ∘ Mor.pair Mor.snd r'
  let nextQ : Γ' ⟶ Ob.nat := condNat ∘ Mor.pair atWrap (Mor.pair (Mor.suc ∘ q') q')
  let nextR : Γ' ⟶ Ob.nat :=
    condNat ∘ Mor.pair atWrap (Mor.pair (Mor.zero ∘ Mor.bang Γ') (Mor.suc ∘ r'))
  let sCurry : (pairNat ^ₜ Ob.nat) ⟶ (pairNat ^ₜ Ob.nat) := Mor.curry (Mor.pair nextQ nextR)
  let p := Mor.pair (divModSuccCurried ∘ a) d'
  let pairAD : p ≅ (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd ∘ Mor.pair a d') :=
    Protop.Proof.pairCong
      (Proof.compCongR divModSuccCurried (Protop.Proof.sym (Protop.Proof.pair1 a d')) ⟫
       Protop.Proof.sym (Protop.Proof.ass divModSuccCurried Mor.fst (Mor.pair a d')))
      (Protop.Proof.sym (Protop.Proof.pair2 a d')) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp (divModSuccCurried ∘ Mor.fst) Mor.snd (Mor.pair a d'))
  let hEval : (Mor.eval ∘ p) ≅ natDivModSuccT a d' :=
    Proof.compCongR Mor.eval pairAD ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.eval (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd) (Mor.pair a d'))
  let hq : (q' ∘ p) ≅ (Mor.fst ∘ natDivModSuccT a d') :=
    Protop.Proof.ass Mor.fst Mor.eval p ⟫ Proof.compCongR Mor.fst hEval
  let hr : (r' ∘ p) ≅ (Mor.snd ∘ natDivModSuccT a d') :=
    Protop.Proof.ass Mor.snd Mor.eval p ⟫ Proof.compCongR Mor.snd hEval
  let hd : (Mor.snd ∘ p) ≅ d' := Protop.Proof.pair2 (divModSuccCurried ∘ a) d'
  let hw : (atWrap ∘ p) ≅ (d' -ₙ (Mor.snd ∘ natDivModSuccT a d')) :=
    binComp monus p Mor.snd r' ⟫ binCong monus hd hr
  Protop.Proof.ass Mor.eval (Mor.pair (divModSuccCurried ∘ Mor.fst) Mor.snd) (Mor.pair (natSucT a) d') ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (divModSuccCurried ∘ Mor.fst) Mor.snd (Mor.pair (natSucT a) d') ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass divModSuccCurried Mor.fst (Mor.pair (natSucT a) d') ⟫
        Proof.compCongR divModSuccCurried (Protop.Proof.pair1 (natSucT a) d') ⟫
        Protop.Proof.sym (Protop.Proof.ass divModSuccCurried Mor.suc a) ⟫
        Proof.compCongL (Protop.Proof.recS zCurry sCurry) a ⟫
        Protop.Proof.ass sCurry divModSuccCurried a)
       (Protop.Proof.pair2 (natSucT a) d')) ⟫
  Protop.Proof.betaExp (Mor.pair nextQ nextR) (divModSuccCurried ∘ a) d' ⟫
  Protop.Proof.pairComp nextQ nextR p ⟫
  Protop.Proof.pairCong
    (Protop.Proof.ass condNat (Mor.pair atWrap (Mor.pair (Mor.suc ∘ q') q')) p ⟫
     Proof.compCongR condNat
       (Protop.Proof.pairComp atWrap (Mor.pair (Mor.suc ∘ q') q') p ⟫
        Protop.Proof.pairCong hw
          (Protop.Proof.pairComp (Mor.suc ∘ q') q' p ⟫
           Protop.Proof.pairCong (Protop.Proof.ass Mor.suc q' p ⟫ Proof.compCongR Mor.suc hq) hq)))
    (Protop.Proof.ass condNat (Mor.pair atWrap (Mor.pair (Mor.zero ∘ Mor.bang Γ') (Mor.suc ∘ r'))) p ⟫
     Proof.compCongR condNat
       (Protop.Proof.pairComp atWrap (Mor.pair (Mor.zero ∘ Mor.bang Γ') (Mor.suc ∘ r')) p ⟫
        Protop.Proof.pairCong hw
          (Protop.Proof.pairComp (Mor.zero ∘ Mor.bang Γ') (Mor.suc ∘ r') p ⟫
           Protop.Proof.pairCong
             (Protop.Proof.ass Mor.zero (Mor.bang Γ') p ⟫ Proof.compCongR Mor.zero (Proof.bangComp p))
             (Protop.Proof.ass Mor.suc r' p ⟫ Proof.compCongR Mor.suc hr))))

theorem divModSuccZero_cong_isPure {Γ : Ob} {d' : Γ ⟶ Ob.nat} (hd' : d'.isPure = Bool.true) :
    (divModSuccZero_cong d').isPure = Bool.true := by
  have _ := divModSuccCurried_isPure
  prove_pure

theorem divModSuccSuc_cong_isPure {Γ : Ob} {a d' : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (divModSuccSuc_cong a d').isPure = Bool.true := by
  have _ := divModSuccCurried_isPure
  prove_pure

private def divModSuccSpecUniv :
    Valid (let dm := natDivModSuccT Mor.fst Mor.snd
           let q := Mor.fst ∘ dm
           let r := Mor.snd ∘ dm
           (Mor.fst =ₜ ((q *ₙ natSucT Mor.snd) +ₙ r)) ∧ₜ (r <ₙ natSucT Mor.snd)) := Protop.Proof.delay fun () =>
  -- Context (Ob.nat ×ₜ Ob.nat): d' := Mor.fst (fixed parameter), a := Mor.snd (induction variable)
  let ctx := Ob.nat ×ₜ Ob.nat
  let d' : ctx ⟶ Ob.nat := Mor.fst
  let a : ctx ⟶ Ob.nat := Mor.snd
  let dm := natDivModSuccT a d'
  let q : ctx ⟶ Ob.nat := Mor.fst ∘ dm
  let r : ctx ⟶ Ob.nat := Mor.snd ∘ dm
  let φ : Pred ctx := (a =ₜ ((q *ₙ natSucT d') +ₙ r)) ∧ₜ (r <ₙ natSucT d')
  let p0 := Mor.pair (Mor.id (X := Ob.nat)) (natZeroT (Γ := Ob.nat))
  let dm0 : (dm ∘ p0) ≅ Mor.pair natZeroT natZeroT :=
    Protop.Proof.ass divModSucc (Mor.pair a d') p0 ⟫
    Proof.compCongR divModSucc (Protop.Proof.pairComp a d' p0 ⟫
      Protop.Proof.pairCong (Protop.Proof.pair2 Mor.id natZeroT) (Protop.Proof.pair1 Mor.id natZeroT)) ⟫
    divModSuccZero_cong Mor.id
  let hq0 : (q ∘ p0) ≅ natZeroT :=
    Protop.Proof.ass Mor.fst dm p0 ⟫ Proof.compCongR Mor.fst dm0 ⟫ Protop.Proof.pair1 natZeroT natZeroT
  let hr0 : (r ∘ p0) ≅ natZeroT :=
    Protop.Proof.ass Mor.snd dm p0 ⟫ Proof.compCongR Mor.snd dm0 ⟫ Protop.Proof.pair2 natZeroT natZeroT
  let hz : Valid (φ ∘ p0) :=
    let eq0 : (φ ∘ p0) ≅
        ((natZeroT =ₜ ((natZeroT *ₙ natSucT Mor.id) +ₙ natZeroT)) ∧ₜ (natZeroT <ₙ natSucT Mor.id)) :=
      andSubst p0 _ _ ⟫
      andCong
        (eqSubstMap p0 a ((q *ₙ natSucT d') +ₙ r) ⟫
         eqCongTerm (Protop.Proof.pair2 Mor.id natZeroT)
           (binComp add p0 (q *ₙ natSucT d') r ⟫
            binCong add
              (binComp mul p0 q (natSucT d') ⟫
               binCong mul hq0 (Protop.Proof.ass Mor.suc d' p0 ⟫
                 Proof.compCongR Mor.suc (Protop.Proof.pair1 Mor.id natZeroT)))
              hr0))
        (natLtSubst p0 r (natSucT d') ⟫
         natLtCong hr0 (Protop.Proof.ass Mor.suc d' p0 ⟫
           Proof.compCongR Mor.suc (Protop.Proof.pair1 Mor.id natZeroT)))
    let hLeft : Valid (natZeroT =ₜ ((natZeroT *ₙ natSucT (Mor.id (X := Ob.nat))) +ₙ natZeroT)) :=
      eqOfProof (Protop.Proof.sym (addZeroR_cong (natZeroT *ₙ natSucT Mor.id) ⟫ mulZeroL_cong (natSucT Mor.id)))
    let hRight : Valid (natZeroT <ₙ natSucT (Mor.id (X := Ob.nat))) :=
      validOfTt (natZeroLtSuc (tt (Γ := Ob.nat)) Mor.id)
    validCong (Protop.Proof.sym eq0) (andIntroValid hLeft hRight)
  let hS : φ ⊢ₜ (φ ∘ (Mor.id (X := Ob.nat) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Ob.nat) ×ₘ Mor.suc
    let dmS := natDivModSuccT (natSucT a) d'
    let w := d' -ₙ r
    let qNext := natCondT w (natSucT q) q
    let rNext := natCondT w natZeroT (natSucT r)
    let dmEq : (dm ∘ m) ≅ Mor.pair qNext rNext :=
      Protop.Proof.ass divModSucc (Mor.pair a d') m ⟫
      Proof.compCongR divModSucc (Protop.Proof.pairComp a d' m ⟫
        Protop.Proof.pairCong (Proof.sndProdMap Mor.id Mor.suc)
          (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)) ⟫
      divModSuccSuc_cong a d'
    let hqM : (q ∘ m) ≅ qNext :=
      Protop.Proof.ass Mor.fst dm m ⟫ Proof.compCongR Mor.fst dmEq ⟫ Protop.Proof.pair1 qNext rNext
    let hrM : (r ∘ m) ≅ rNext :=
      Protop.Proof.ass Mor.snd dm m ⟫ Proof.compCongR Mor.snd dmEq ⟫ Protop.Proof.pair2 qNext rNext
    let hd'M : (d' ∘ m) ≅ d' := Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst
    let goalPred : Pred ctx :=
      (natSucT a =ₜ ((qNext *ₙ natSucT d') +ₙ rNext)) ∧ₜ (rNext <ₙ natSucT d')
    let eqGoal : (φ ∘ m) ≅ goalPred :=
      andSubst m _ _ ⟫
      andCong
        (eqSubstMap m a ((q *ₙ natSucT d') +ₙ r) ⟫
         eqCongTerm (Proof.sndProdMap Mor.id Mor.suc)
           (binComp add m (q *ₙ natSucT d') r ⟫
            binCong add
              (binComp mul m q (natSucT d') ⟫
               binCong mul hqM (Protop.Proof.ass Mor.suc d' m ⟫ Proof.compCongR Mor.suc hd'M))
              hrM))
        (natLtSubst m r (natSucT d') ⟫
         natLtCong hrM (Protop.Proof.ass Mor.suc d' m ⟫ Proof.compCongR Mor.suc hd'M))
    let hStep : φ ⊢ₜ goalPred :=
      natCaseAt w
        (let C0 := φ ∧ₜ (w =ₜ natZeroT)
         let ih0 := entailsTrans (andElim1 φ (w =ₜ natZeroT)) (andElim1 _ _)
         let hrLt := entailsTrans (andElim1 φ (w =ₜ natZeroT)) (andElim2 _ _)
         let hrLe : C0 ⊢ₜ (r ≤ₙ d') :=
           eqTrans (entailsOfValid C0 (eqOfProof (Protop.Proof.sym (monusSucSuc_cong r d')))) hrLt
         let hEqrd : C0 ⊢ₜ (r =ₜ d') := natLeAntisym hrLe (andElim2 φ (w =ₜ natZeroT))
         let hq0 : C0 ⊢ₜ (qNext =ₜ natSucT q) :=
           eqTrans
             (eqCong condNat (eqPairIntro (andElim2 φ (w =ₜ natZeroT)) (eqReflEntails C0 (Mor.pair (natSucT q) q))))
             (entailsOfValid C0 (eqOfProof (condNatZero_cong (natSucT q) q)))
         let hr0 : C0 ⊢ₜ (rNext =ₜ natZeroT) :=
           eqTrans
             (eqCong condNat (eqPairIntro (andElim2 φ (w =ₜ natZeroT)) (eqReflEntails C0 (Mor.pair natZeroT (natSucT r)))))
             (entailsOfValid C0 (eqOfProof (condNatZero_cong natZeroT (natSucT r))))
         let hMain : C0 ⊢ₜ (natSucT a =ₜ ((natSucT q *ₙ natSucT d') +ₙ natZeroT)) :=
           eqTrans (eqCong Mor.suc ih0)
             (eqTrans
               (eqCong Mor.suc (eqBinCong add (eqReflEntails C0 (q *ₙ natSucT d')) hEqrd))
               (entailsOfValid C0 (eqOfProof
                 (natPoly2 q d'
                   (.suc (.add (.mul (.atom 0) (.suc (.atom 1))) (.atom 1)))
                   (.add (.mul (.suc (.atom 0)) (.suc (.atom 1))) (.lit 0))))))
         let hEqFin : C0 ⊢ₜ (natSucT a =ₜ ((qNext *ₙ natSucT d') +ₙ rNext)) :=
           eqTrans hMain (eqBinCong add (eqBinCong mul (eqSymm hq0) (eqReflEntails C0 (natSucT d'))) (eqSymm hr0))
         let hLtFin : C0 ⊢ₜ (rNext <ₙ natSucT d') :=
           eqTrans (eqBinCong monus (eqCong Mor.suc hr0) (eqReflEntails C0 (natSucT d'))) (natZeroLtSuc C0 d')
         andIntro hEqFin hLtFin)
        (let C1 := (φ ∘ Mor.fst) ∧ₜ ((w ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let d1 := d' ∘ Mor.fst
         let a1 := a ∘ Mor.fst
         let r1 := r ∘ Mor.fst
         let q1 := q ∘ Mor.fst
         let w1 := w ∘ Mor.fst
         let qNext1 := qNext ∘ Mor.fst
         let rNext1 := rNext ∘ Mor.fst
         let ih1 : C1 ⊢ₜ (a1 =ₜ ((q1 *ₙ natSucT d1) +ₙ r1)) :=
           let eqIh := eqSubstMap Mor.fst a ((q *ₙ natSucT d') +ₙ r) ⟫
             eqCongTerm (Protop.Proof.refl a1)
               (binComp add Mor.fst (q *ₙ natSucT d') r ⟫
                binCong add (binComp mul Mor.fst q (natSucT d') ⟫
                  binCong mul (Protop.Proof.refl q1) (Protop.Proof.ass Mor.suc d' Mor.fst))
                  (Protop.Proof.refl r1))
           entailsCong (Protop.Proof.refl C1) eqIh
             (entailsTrans (andElim1 (φ ∘ Mor.fst) _) (entailsSubst Mor.fst (andElim1 _ (r <ₙ natSucT d'))))
         let hwEq : C1 ⊢ₜ ((d1 -ₙ r1) =ₜ natSucT Mor.snd) :=
           eqTrans
             (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (binComp monus Mor.fst d' r))))
             (andElim2 (φ ∘ Mor.fst) _)
         let hNotLe : C1 ⊢ₜ ¬ₜ (d1 ≤ₙ r1) :=
           notIntro (sucNeZero (eqTrans (eqSymm (entailsTrans (andElim1 _ _) hwEq)) (andElim2 C1 (d1 ≤ₙ r1))))
         let hrLt : C1 ⊢ₜ (r1 <ₙ d1) := natNotLeToLt hNotLe
         let hrSucLt : C1 ⊢ₜ (natSucT r1 <ₙ natSucT d1) :=
           eqTrans (entailsOfValid C1 (eqOfProof (monusSucSuc_cong (natSucT r1) d1))) hrLt
         let hq1 : C1 ⊢ₜ (qNext1 =ₜ q1) :=
           let eqSub : qNext1 ≅ natCondT w1 (natSucT q1) q1 :=
             Protop.Proof.ass condNat (Mor.pair w (Mor.pair (natSucT q) q)) Mor.fst ⟫
             Proof.compCongR condNat
               (Protop.Proof.pairComp w (Mor.pair (natSucT q) q) Mor.fst ⟫
                Protop.Proof.pairCong (Protop.Proof.refl w1)
                  (Protop.Proof.pairComp (natSucT q) q Mor.fst ⟫
                   Protop.Proof.pairCong (Protop.Proof.ass Mor.suc q Mor.fst) (Protop.Proof.refl q1)))
           eqTrans (entailsOfValid C1 (eqOfProof eqSub))
             (eqTrans
               (eqCong condNat (eqPairIntro (andElim2 _ _) (eqReflEntails C1 (Mor.pair (natSucT q1) q1))))
               (entailsOfValid C1 (eqOfProof (condNatSuc_cong Mor.snd (natSucT q1) q1))))
         let hr1 : C1 ⊢ₜ (rNext1 =ₜ natSucT r1) :=
           let eqSub : rNext1 ≅ natCondT w1 natZeroT (natSucT r1) :=
             Protop.Proof.ass condNat (Mor.pair w (Mor.pair natZeroT (natSucT r))) Mor.fst ⟫
             Proof.compCongR condNat
               (Protop.Proof.pairComp w (Mor.pair natZeroT (natSucT r)) Mor.fst ⟫
                Protop.Proof.pairCong (Protop.Proof.refl w1)
                  (Protop.Proof.pairComp natZeroT (natSucT r) Mor.fst ⟫
                   Protop.Proof.pairCong (natZeroSubst Mor.fst) (Protop.Proof.ass Mor.suc r Mor.fst)))
           eqTrans (entailsOfValid C1 (eqOfProof eqSub))
             (eqTrans
               (eqCong condNat (eqPairIntro (andElim2 _ _) (eqReflEntails C1 (Mor.pair natZeroT (natSucT r1)))))
               (entailsOfValid C1 (eqOfProof (condNatSuc_cong Mor.snd natZeroT (natSucT r1)))))
         let hEq1 : C1 ⊢ₜ (natSucT a1 =ₜ ((qNext1 *ₙ natSucT d1) +ₙ rNext1)) :=
           eqTrans (eqCong Mor.suc ih1)
             (eqTrans
               (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (addSucR_cong (q1 *ₙ natSucT d1) r1))))
               (eqBinCong add
                 (eqBinCong mul (eqSymm hq1) (eqReflEntails C1 (natSucT d1)))
                 (eqSymm hr1)))
         let hLt1 : C1 ⊢ₜ (rNext1 <ₙ natSucT d1) :=
           eqTrans (eqBinCong monus (eqCong Mor.suc hr1) (eqReflEntails C1 (natSucT d1))) hrSucLt
         let eqBack : (goalPred ∘ Mor.fst) ≅
             ((natSucT a1 =ₜ ((qNext1 *ₙ natSucT d1) +ₙ rNext1)) ∧ₜ (rNext1 <ₙ natSucT d1)) :=
           andSubst Mor.fst _ _ ⟫
           andCong
             (eqSubstMap Mor.fst (natSucT a) ((qNext *ₙ natSucT d') +ₙ rNext) ⟫
              eqCongTerm (Protop.Proof.ass Mor.suc a Mor.fst)
                (binComp add Mor.fst (qNext *ₙ natSucT d') rNext ⟫
                 binCong add (binComp mul Mor.fst qNext (natSucT d') ⟫
                   binCong mul (Protop.Proof.refl qNext1) (Protop.Proof.ass Mor.suc d' Mor.fst))
                   (Protop.Proof.refl rNext1)))
             (natLtSubst Mor.fst rNext (natSucT d') ⟫
              natLtCong (Protop.Proof.refl rNext1) (Protop.Proof.ass Mor.suc d' Mor.fst))
         entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqBack) (andIntro hEq1 hLt1))
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym eqGoal) hStep
  let hAll := natIndValid hz hS
  let eqSwap : (φ ∘ Mor.pair Mor.snd Mor.fst) ≅
      (let dm' := natDivModSuccT Mor.fst Mor.snd
       let q' := Mor.fst ∘ dm'
       let r' := Mor.snd ∘ dm'
       (Mor.fst =ₜ ((q' *ₙ natSucT Mor.snd) +ₙ r')) ∧ₜ (r' <ₙ natSucT Mor.snd)) :=
    andSubst (Mor.pair Mor.snd Mor.fst) _ _ ⟫
    andCong
      (eqSubstMap (Mor.pair Mor.snd Mor.fst) a ((q *ₙ natSucT d') +ₙ r) ⟫
       eqCongTerm (Protop.Proof.pair2 Mor.snd Mor.fst)
         (binComp add (Mor.pair Mor.snd Mor.fst) (q *ₙ natSucT d') r ⟫
          binCong add
            (binComp mul (Mor.pair Mor.snd Mor.fst) q (natSucT d') ⟫
             binCong mul
               (Protop.Proof.ass Mor.fst dm (Mor.pair Mor.snd Mor.fst) ⟫
                Proof.compCongR Mor.fst (Protop.Proof.ass divModSucc (Mor.pair a d') (Mor.pair Mor.snd Mor.fst) ⟫
                  Proof.compCongR divModSucc (Protop.Proof.pairComp a d' (Mor.pair Mor.snd Mor.fst) ⟫
                    Protop.Proof.pairCong (Protop.Proof.pair2 Mor.snd Mor.fst) (Protop.Proof.pair1 Mor.snd Mor.fst))))
               (Protop.Proof.ass Mor.suc d' (Mor.pair Mor.snd Mor.fst) ⟫
                Proof.compCongR Mor.suc (Protop.Proof.pair1 Mor.snd Mor.fst)))
            (Protop.Proof.ass Mor.snd dm (Mor.pair Mor.snd Mor.fst) ⟫
             Proof.compCongR Mor.snd (Protop.Proof.ass divModSucc (Mor.pair a d') (Mor.pair Mor.snd Mor.fst) ⟫
               Proof.compCongR divModSucc (Protop.Proof.pairComp a d' (Mor.pair Mor.snd Mor.fst) ⟫
                 Protop.Proof.pairCong (Protop.Proof.pair2 Mor.snd Mor.fst) (Protop.Proof.pair1 Mor.snd Mor.fst))))))
      (natLtSubst (Mor.pair Mor.snd Mor.fst) r (natSucT d') ⟫
       natLtCong
         (Protop.Proof.ass Mor.snd dm (Mor.pair Mor.snd Mor.fst) ⟫
          Proof.compCongR Mor.snd (Protop.Proof.ass divModSucc (Mor.pair a d') (Mor.pair Mor.snd Mor.fst) ⟫
            Proof.compCongR divModSucc (Protop.Proof.pairComp a d' (Mor.pair Mor.snd Mor.fst) ⟫
              Protop.Proof.pairCong (Protop.Proof.pair2 Mor.snd Mor.fst) (Protop.Proof.pair1 Mor.snd Mor.fst))))
         (Protop.Proof.ass Mor.suc d' (Mor.pair Mor.snd Mor.fst) ⟫
          Proof.compCongR Mor.suc (Protop.Proof.pair1 Mor.snd Mor.fst)))
  validCong eqSwap (validSubst (Mor.pair Mor.snd Mor.fst) hAll)

private theorem divModSuccSpecUniv_isPure : divModSuccSpecUniv.isPure = Bool.true := by
  have _ := divModSucc_isPure
  have _ := @divModSuccZero_cong_isPure
  have _ := @divModSuccSuc_cong_isPure
  prove_pure

def divModSuccSpec {Γ : Ob} (θ : Pred Γ) (a d' : Γ ⟶ Ob.nat) :
    θ ⊢ₜ
      (let dm := natDivModSuccT a d'
       let q := Mor.fst ∘ dm
       let r := Mor.snd ∘ dm
       (a =ₜ ((q *ₙ natSucT d') +ₙ r)) ∧ₜ (r <ₙ natSucT d')) :=
  let subEq :
      ((let dm' := natDivModSuccT Mor.fst Mor.snd
        let q' := Mor.fst ∘ dm'
        let r' := Mor.snd ∘ dm'
        (Mor.fst =ₜ ((q' *ₙ natSucT Mor.snd) +ₙ r')) ∧ₜ (r' <ₙ natSucT Mor.snd)) ∘ Mor.pair a d') ≅
      (let dm := natDivModSuccT a d'
       let q := Mor.fst ∘ dm
       let r := Mor.snd ∘ dm
       (a =ₜ ((q *ₙ natSucT d') +ₙ r)) ∧ₜ (r <ₙ natSucT d')) :=
    let dmU := natDivModSuccT (Γ := Ob.nat ×ₜ Ob.nat) Mor.fst Mor.snd
    let dmEq : (dmU ∘ Mor.pair a d') ≅ natDivModSuccT a d' :=
      Protop.Proof.ass divModSucc (Mor.pair Mor.fst Mor.snd) (Mor.pair a d') ⟫
      Proof.compCongR divModSucc (Proof.compCongL Proof.pairEta (Mor.pair a d') ⟫ Protop.Proof.leftId (Mor.pair a d'))
    andSubst (Mor.pair a d') _ _ ⟫
    andCong
      (eqSubstMap (Mor.pair a d') Mor.fst (((Mor.fst ∘ dmU) *ₙ natSucT Mor.snd) +ₙ (Mor.snd ∘ dmU)) ⟫
       eqCongTerm (Protop.Proof.pair1 a d')
         (binComp add (Mor.pair a d') ((Mor.fst ∘ dmU) *ₙ natSucT Mor.snd) (Mor.snd ∘ dmU) ⟫
          binCong add
            (binComp mul (Mor.pair a d') (Mor.fst ∘ dmU) (natSucT Mor.snd) ⟫
             binCong mul (Protop.Proof.ass Mor.fst dmU (Mor.pair a d') ⟫ Proof.compCongR Mor.fst dmEq)
               (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair a d') ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 a d')))
            (Protop.Proof.ass Mor.snd dmU (Mor.pair a d') ⟫ Proof.compCongR Mor.snd dmEq)))
      (natLtSubst (Mor.pair a d') (Mor.snd ∘ dmU) (natSucT Mor.snd) ⟫
       natLtCong (Protop.Proof.ass Mor.snd dmU (Mor.pair a d') ⟫ Proof.compCongR Mor.snd dmEq)
         (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair a d') ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 a d')))
  entailsOfValid θ (validCong subEq (validSubst (Mor.pair a d') divModSuccSpecUniv))

theorem divModSuccSpec_isPure {Γ : Ob} {θ : Pred Γ} {a d' : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (divModSuccSpec θ a d').isPure = Bool.true := by
  have _ := divModSuccSpecUniv_isPure
  have _ := divModSucc_isPure
  prove_pure

private def divModPairSub {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    natDivModSuccT a (natPredT b) ≅
      ((divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)) ∘ Mor.pair a b) :=
  Proof.compCongR divModSucc
    (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.pair1 a b))
      (Proof.compCongR predRaw (Protop.Proof.sym (Protop.Proof.pair2 a b)) ⟫
       Protop.Proof.sym (Protop.Proof.ass predRaw Mor.snd (Mor.pair a b))) ⟫
     Protop.Proof.sym (Protop.Proof.pairComp Mor.fst (predRaw ∘ Mor.snd) (Mor.pair a b))) ⟫
  Protop.Proof.sym (Protop.Proof.ass divModSucc (Mor.pair Mor.fst (predRaw ∘ Mor.snd)) (Mor.pair a b))

private theorem divModPairSub_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (divModPairSub a b).isPure = Bool.true := by
  have _ := divModSucc_isPure
  prove_pure

private def natDivEqQ {Γ : Ob} {θ : Pred Γ} (a b : Γ ⟶ Ob.nat)
    (hbSuc : θ ⊢ₜ (natSucT (natPredT b) =ₜ b)) :
    θ ⊢ₜ (natDivT a b =ₜ (Mor.fst ∘ natDivModSuccT a (natPredT b))) :=
  let d' := natPredT b
  let dm := natDivModSuccT a d'
  let q := Mor.fst ∘ dm
  let hdmSub := divModPairSub a b
  let hdivDef : natDivT a b ≅ natCondT b natZeroT q :=
    Protop.Proof.ass condNat
      (Mor.pair Mor.snd (Mor.pair (Mor.zero ∘ Mor.bang (Ob.nat ×ₜ Ob.nat))
        (Mor.fst ∘ (divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)))))
      (Mor.pair a b) ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ (Mor.pair a b) ⟫
       Protop.Proof.pairCong (Protop.Proof.pair2 a b)
         (Protop.Proof.pairComp _ _ (Mor.pair a b) ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass Mor.zero (Mor.bang (Ob.nat ×ₜ Ob.nat)) (Mor.pair a b) ⟫
             Proof.compCongR Mor.zero (Proof.bangComp (Mor.pair a b)))
            (Protop.Proof.ass Mor.fst (divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)) (Mor.pair a b) ⟫
             Proof.compCongR Mor.fst (Protop.Proof.sym hdmSub))))
  eqTrans (entailsOfValid θ (eqOfProof hdivDef))
    (eqTrans
      (eqCong condNat (eqPairIntro (eqSymm hbSuc) (eqReflEntails θ (Mor.pair natZeroT q))))
      (entailsOfValid θ (eqOfProof (condNatSuc_cong d' natZeroT q))))

private theorem natDivEqQ_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {hbSuc : θ ⊢ₜ (natSucT (natPredT b) =ₜ b)}
    (ha : a.isPure = Bool.true) (hhb : hbSuc.isPure = Bool.true) :
    (natDivEqQ a b hbSuc).isPure = Bool.true := by
  have _ := natDiv_isPure; have _ := divModSucc_isPure; have _ := @divModPairSub_isPure
  prove_pure

private def natModEqR {Γ : Ob} {θ : Pred Γ} (a b : Γ ⟶ Ob.nat)
    (hbSuc : θ ⊢ₜ (natSucT (natPredT b) =ₜ b)) :
    θ ⊢ₜ (natModT a b =ₜ (Mor.snd ∘ natDivModSuccT a (natPredT b))) :=
  let d' := natPredT b
  let dm := natDivModSuccT a d'
  let r := Mor.snd ∘ dm
  let hdmSub := divModPairSub a b
  let hmodDef : natModT a b ≅ natCondT b a r :=
    Protop.Proof.ass condNat
      (Mor.pair Mor.snd (Mor.pair Mor.fst
        (Mor.snd ∘ (divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)))))
      (Mor.pair a b) ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ (Mor.pair a b) ⟫
       Protop.Proof.pairCong (Protop.Proof.pair2 a b)
         (Protop.Proof.pairComp _ _ (Mor.pair a b) ⟫
          Protop.Proof.pairCong (Protop.Proof.pair1 a b)
            (Protop.Proof.ass Mor.snd (divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)) (Mor.pair a b) ⟫
             Proof.compCongR Mor.snd (Protop.Proof.sym hdmSub))))
  eqTrans (entailsOfValid θ (eqOfProof hmodDef))
    (eqTrans
      (eqCong condNat (eqPairIntro (eqSymm hbSuc) (eqReflEntails θ (Mor.pair a r))))
      (entailsOfValid θ (eqOfProof (condNatSuc_cong d' a r))))

private theorem natModEqR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {hbSuc : θ ⊢ₜ (natSucT (natPredT b) =ₜ b)}
    (ha : a.isPure = Bool.true) (hhb : hbSuc.isPure = Bool.true) :
    (natModEqR a b hbSuc).isPure = Bool.true := by
  have _ := natMod_isPure; have _ := divModSucc_isPure; have _ := @divModPairSub_isPure
  prove_pure

def natDivModSpec {Γ : Ob} {θ : Pred Γ} (a b : Γ ⟶ Ob.nat)
    (hb : θ ⊢ₜ (natZeroT <ₙ b)) :
    θ ⊢ₜ ((a =ₜ ((natDivT a b *ₙ b) +ₙ natModT a b)) ∧ₜ (natModT a b <ₙ b)) :=
  let hEq : θ ⊢ₜ (a =ₜ ((natDivT a b *ₙ b) +ₙ natModT a b)) :=
    natEqEraseDelay fun () =>
      let d' := natPredT b
      let hSpec := divModSuccSpec θ a d'
      let hbSuc := natPosToSucPred hb
      let hDiv := natDivEqQ a b hbSuc
      let hMod := natModEqR a b hbSuc
      eqTrans (andElim1Ctx hSpec)
        (eqBinCong add (eqBinCong mul (eqSymm hDiv) hbSuc) (eqSymm hMod))
  let hLt : θ ⊢ₜ (natModT a b <ₙ b) :=
    natEqEraseDelay fun () =>
      let d' := natPredT b
      let hSpec := divModSuccSpec θ a d'
      let hbSuc := natPosToSucPred hb
      let hMod := natModEqR a b hbSuc
      eqTrans (eqBinCong monus (eqCong Mor.suc hMod) (eqSymm hbSuc)) (andElim2Ctx hSpec)
  andIntro hEq hLt

theorem natDivModSpec_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) {hb : θ ⊢ₜ (natZeroT <ₙ b)} (hhb : hb.isPure = Bool.true) :
    (natDivModSpec a b hb).isPure = Bool.true := by
  have _ := natDiv_isPure
  have _ := natMod_isPure
  have _ := divModSucc_isPure
  have _ := @divModSuccSpec_isPure
  have _ := @natDivEqQ_isPure
  have _ := @natModEqR_isPure
  have _ := @natEqEraseDelay_isPure
  prove_pure

private def divModLeHelper {Γ : Ob} {θ : Pred Γ} {q₁ r₁ q₂ r₂ b : Γ ⟶ Ob.nat}
    (hEq : θ ⊢ₜ (((q₁ *ₙ b) +ₙ r₁) =ₜ ((q₂ *ₙ b) +ₙ r₂)))
    (hr₂ : θ ⊢ₜ (r₂ <ₙ b)) : θ ⊢ₜ (q₁ ≤ₙ q₂) :=
  orElimCtx (entailsOfValid θ (natLeDecidable q₁ q₂))
    (andElim2 θ (q₁ ≤ₙ q₂))
    (let ant := θ ∧ₜ (¬ₜ (q₁ ≤ₙ q₂))
     let hq2Lt1 : ant ⊢ₜ (q₂ <ₙ q₁) := natNotLeToLt (andElim2 θ (¬ₜ (q₁ ≤ₙ q₂)))
     let hMul1 : ant ⊢ₜ ((natSucT q₂ *ₙ b) ≤ₙ (q₁ *ₙ b)) :=
       natMulLeMono hq2Lt1 (natLeRefl ant b)
     let hSum1 : ant ⊢ₜ (((q₂ *ₙ b) +ₙ b) ≤ₙ ((q₁ *ₙ b) +ₙ r₁)) :=
       eqTrans
         (entailsOfValid ant (eqOfProof (binCong monus (Protop.Proof.sym (addZeroR_cong (natSucT q₂ *ₙ b) ⟫ mulSucL_cong q₂ b)) (Protop.Proof.refl _))))
         (natAddLeMono hMul1 (natZeroLe ant r₁))
     let hLt : ant ⊢ₜ (((q₂ *ₙ b) +ₙ r₂) <ₙ ((q₁ *ₙ b) +ₙ r₁)) :=
       natLtOfLtOfLe (natAddLtMonoR (natLeRefl ant (q₂ *ₙ b)) (entailsTrans (andElim1 _ _) hr₂)) hSum1
     let hSelf : ant ⊢ₜ (((q₁ *ₙ b) +ₙ r₁) <ₙ ((q₁ *ₙ b) +ₙ r₁)) :=
       eqTrans (eqBinCong monus (eqCong Mor.suc (entailsTrans (andElim1 _ _) hEq)) (eqReflEntails ant _)) hLt
     ffElimCtx (natLtIrrefl hSelf) (q₁ ≤ₙ q₂))

private theorem divModLeHelper_isPure {Γ : Ob} {θ : Pred Γ} {q₁ r₁ q₂ r₂ b : Γ ⟶ Ob.nat}
    {hEq : θ ⊢ₜ (((q₁ *ₙ b) +ₙ r₁) =ₜ ((q₂ *ₙ b) +ₙ r₂))}
    {hr₂ : θ ⊢ₜ (r₂ <ₙ b)}
    (h1 : hEq.isPure = Bool.true) (h2 : hr₂.isPure = Bool.true) :
    (divModLeHelper hEq hr₂).isPure = Bool.true := by prove_pure

def divModUnique {Γ : Ob} {θ : Pred Γ} {q₁ r₁ q₂ r₂ b : Γ ⟶ Ob.nat}
    (hEq : θ ⊢ₜ (((q₁ *ₙ b) +ₙ r₁) =ₜ ((q₂ *ₙ b) +ₙ r₂)))
    (hr₁ : θ ⊢ₜ (r₁ <ₙ b)) (hr₂ : θ ⊢ₜ (r₂ <ₙ b)) :
    θ ⊢ₜ ((q₁ =ₜ q₂) ∧ₜ (r₁ =ₜ r₂)) :=
  let h12 := divModLeHelper hEq hr₂
  let h21 := divModLeHelper (eqSymm hEq) hr₁
  let hq : θ ⊢ₜ (q₁ =ₜ q₂) := natLeAntisym h12 h21
  let hSum : θ ⊢ₜ (((q₁ *ₙ b) +ₙ r₁) =ₜ ((q₁ *ₙ b) +ₙ r₂)) :=
    eqTrans hEq (eqBinCong add (eqBinCong mul (eqSymm hq) (eqReflEntails θ b)) (eqReflEntails θ r₂))
  andIntro hq (addCancelL hSum)

theorem divModUnique_isPure {Γ : Ob} {θ : Pred Γ} {q₁ r₁ q₂ r₂ b : Γ ⟶ Ob.nat}
    {hEq : θ ⊢ₜ (((q₁ *ₙ b) +ₙ r₁) =ₜ ((q₂ *ₙ b) +ₙ r₂))}
    {hr₁ : θ ⊢ₜ (r₁ <ₙ b)} {hr₂ : θ ⊢ₜ (r₂ <ₙ b)}
    (h1 : hEq.isPure = Bool.true) (h2 : hr₁.isPure = Bool.true) (h3 : hr₂.isPure = Bool.true) :
    (divModUnique hEq hr₁ hr₂).isPure = Bool.true := by
  have _ := @divModLeHelper_isPure
  prove_pure

private def fstSqrtPairEq : (Mor.fst ∘ sqrtPair) ≅ Mor.id :=
  let f := Mor.fst ∘ sqrtPair
  let hz : (f ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.ass Mor.fst sqrtPair Mor.zero ⟫
    Proof.compCongR Mor.fst (Protop.Proof.recZ (Mor.pair Mor.zero Mor.zero) stepSqrt) ⟫
    Protop.Proof.pair1 Mor.zero Mor.zero
  let hs : (f ∘ Mor.suc) ≅ (Mor.suc ∘ f) :=
    let r1 := Mor.suc ∘ Mor.snd
    let tooBig := monus ∘ Mor.pair (mul ∘ Mor.pair r1 r1) (Mor.suc ∘ Mor.fst)
    let nextR := condNat ∘ Mor.pair tooBig (Mor.pair r1 Mor.snd)
    Protop.Proof.ass Mor.fst sqrtPair Mor.suc ⟫
    Proof.compCongR Mor.fst (Protop.Proof.recS (Mor.pair Mor.zero Mor.zero) stepSqrt) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst stepSqrt sqrtPair) ⟫
    Proof.compCongL (Protop.Proof.pair1 (Mor.suc ∘ Mor.fst) nextR) sqrtPair ⟫
    Protop.Proof.ass Mor.suc Mor.fst sqrtPair
  let hIdZ : (Mor.id (X := Ob.nat) ∘ Mor.zero) ≅ Mor.zero := Protop.Proof.leftId Mor.zero
  let hIdS : (Mor.id (X := Ob.nat) ∘ Mor.suc) ≅ (Mor.suc ∘ Mor.id) :=
    Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)
  Protop.Proof.recUnique Mor.zero Mor.suc f hz hs ⟫
  Protop.Proof.sym (Protop.Proof.recUnique Mor.zero Mor.suc Mor.id hIdZ hIdS)

private theorem fstSqrtPairEq_isPure : fstSqrtPairEq.isPure = Bool.true := by
  have _ := stepSqrt_isPure
  have _ := sqrtPair_isPure
  prove_pure

def natSqrtZero_cong {Γ : Ob} : natSqrtT (natZeroT (Γ := Γ)) ≅ natZeroT :=
  Protop.Proof.ass Mor.snd sqrtPair (Mor.zero ∘ Mor.bang Γ) ⟫
  Proof.compCongR Mor.snd
    (Protop.Proof.sym (Protop.Proof.ass sqrtPair Mor.zero (Mor.bang Γ)) ⟫
     Proof.compCongL (Protop.Proof.recZ (Mor.pair Mor.zero Mor.zero) stepSqrt) (Mor.bang Γ)) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair Mor.zero Mor.zero) (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair2 Mor.zero Mor.zero) (Mor.bang Γ)

def natSqrtSuc_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    natSqrtT (natSucT n) ≅
      let r := natSqrtT n
      let r1 := natSucT r
      let k1 := natSucT n
      natCondT ((r1 *ₙ r1) -ₙ k1) r1 r :=
  let sp := sqrtPair ∘ n
  let r := natSqrtT n
  let r1 := natSucT r
  let k1 := natSucT n
  let k1Step : ((Mor.suc ∘ Mor.fst) ∘ sp) ≅ k1 :=
    Protop.Proof.ass Mor.suc Mor.fst sp ⟫
    Proof.compCongR Mor.suc
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst sqrtPair n) ⟫
       Proof.compCongL fstSqrtPairEq n ⟫
       Protop.Proof.leftId n)
  let rStep : (Mor.snd ∘ sp) ≅ r :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd sqrtPair n)
  let r1Step : ((Mor.suc ∘ Mor.snd) ∘ sp) ≅ r1 :=
    Protop.Proof.ass Mor.suc Mor.snd sp ⟫ Proof.compCongR Mor.suc rStep
  let tooBigStep :
      ((monus ∘ Mor.pair (mul ∘ Mor.pair (Mor.suc ∘ Mor.snd) (Mor.suc ∘ Mor.snd)) (Mor.suc ∘ Mor.fst)) ∘ sp) ≅
      ((r1 *ₙ r1) -ₙ k1) :=
    binComp monus sp _ (Mor.suc ∘ Mor.fst) ⟫
    binCong monus (binComp mul sp (Mor.suc ∘ Mor.snd) (Mor.suc ∘ Mor.snd) ⟫ binCong mul r1Step r1Step) k1Step
  Protop.Proof.ass Mor.snd sqrtPair (Mor.suc ∘ n) ⟫
  Proof.compCongR Mor.snd
    (Protop.Proof.sym (Protop.Proof.ass sqrtPair Mor.suc n) ⟫
     Proof.compCongL (Protop.Proof.recS (Mor.pair Mor.zero Mor.zero) stepSqrt) n ⟫
     Protop.Proof.ass stepSqrt sqrtPair n) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd stepSqrt sp) ⟫
  Proof.compCongL (Protop.Proof.pair2 (Mor.suc ∘ Mor.fst)
    (condNat ∘ Mor.pair (monus ∘ Mor.pair (mul ∘ Mor.pair (Mor.suc ∘ Mor.snd) (Mor.suc ∘ Mor.snd)) (Mor.suc ∘ Mor.fst))
      (Mor.pair (Mor.suc ∘ Mor.snd) Mor.snd))) sp ⟫
  Protop.Proof.ass condNat _ sp ⟫
  Proof.compCongR condNat
    (Protop.Proof.pairComp _ _ sp ⟫
     Protop.Proof.pairCong tooBigStep (Protop.Proof.pairComp (Mor.suc ∘ Mor.snd) Mor.snd sp ⟫
       Protop.Proof.pairCong r1Step rStep))

theorem natSqrtZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (natSqrtZero_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := stepSqrt_isPure
  have _ := sqrtPair_isPure
  prove_pure

theorem natSqrtSuc_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (natSqrtSuc_cong n).isPure = Bool.true := by
  have _ := fstSqrtPairEq_isPure
  have _ := stepSqrt_isPure
  have _ := sqrtPair_isPure
  prove_pure

private def isqrtSpecUniv :
    Valid (((isqrt *ₙ isqrt) ≤ₙ Mor.id) ∧ₜ (Mor.id <ₙ (natSucT isqrt *ₙ natSucT isqrt))) := Protop.Proof.delay fun () =>
  let P : Pred Ob.nat := ((isqrt *ₙ isqrt) ≤ₙ Mor.id) ∧ₜ (Mor.id <ₙ (natSucT isqrt *ₙ natSucT isqrt))
  let h0 : Valid (P ∘ Mor.zero) :=
    let eq0 : (P ∘ Mor.zero) ≅
        (((natZeroT *ₙ natZeroT) ≤ₙ natZeroT) ∧ₜ (natZeroT <ₙ (natSucT natZeroT *ₙ natSucT natZeroT))) :=
      andSubst Mor.zero _ _ ⟫
      andCong
        (natLeSubst Mor.zero (isqrt *ₙ isqrt) Mor.id ⟫
         natLeCong (binComp mul Mor.zero isqrt isqrt ⟫
           binCong mul (Proof.compCongR isqrt natTopZeroEq ⟫ natSqrtZero_cong)
             (Proof.compCongR isqrt natTopZeroEq ⟫ natSqrtZero_cong))
           (Protop.Proof.leftId Mor.zero ⟫ natTopZeroEq))
        (natLtSubst Mor.zero Mor.id (natSucT isqrt *ₙ natSucT isqrt) ⟫
         natLtCong (Protop.Proof.leftId Mor.zero ⟫ natTopZeroEq)
           (binComp mul Mor.zero (natSucT isqrt) (natSucT isqrt) ⟫
            binCong mul
              (Protop.Proof.ass Mor.suc isqrt Mor.zero ⟫
               Proof.compCongR Mor.suc (Proof.compCongR isqrt natTopZeroEq ⟫ natSqrtZero_cong))
              (Protop.Proof.ass Mor.suc isqrt Mor.zero ⟫
               Proof.compCongR Mor.suc (Proof.compCongR isqrt natTopZeroEq ⟫ natSqrtZero_cong))))
    let hL : Valid ((natZeroT (Γ := Ob.top) *ₙ natZeroT) ≤ₙ natZeroT) :=
      eqOfProof (binCong monus (mulZeroL_cong natZeroT) (Protop.Proof.refl natZeroT) ⟫ monusZeroL_cong natZeroT)
    let hR : Valid (natZeroT (Γ := Ob.top) <ₙ (natSucT natZeroT *ₙ natSucT natZeroT)) :=
      validCong (natLtCong (Protop.Proof.refl natZeroT) (Protop.Proof.sym (mulOneSucL_cong (natSucT natZeroT))))
        (validOfTt (natZeroLtSuc (tt (Γ := Ob.top)) natZeroT))
    validCong (Protop.Proof.sym eq0) (andIntroValid hL hR)
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    let k1 : Ob.nat ⟶ Ob.nat := Mor.suc
    let r1 : Ob.nat ⟶ Ob.nat := natSucT isqrt
    let tooBig : Ob.nat ⟶ Ob.nat := (r1 *ₙ r1) -ₙ k1
    let nextR : Ob.nat ⟶ Ob.nat := natCondT tooBig r1 isqrt
    let sqrtSuc : (isqrt ∘ Mor.suc) ≅ nextR :=
      Proof.compCongR isqrt (Protop.Proof.sym (Protop.Proof.rightId Mor.suc)) ⟫
      natSqrtSuc_cong (Mor.id (X := Ob.nat)) ⟫
      Proof.compCongR condNat
        (Protop.Proof.pairCong
          (binCong monus (binCong mul (Proof.compCongR Mor.suc (Protop.Proof.rightId isqrt))
            (Proof.compCongR Mor.suc (Protop.Proof.rightId isqrt)))
            (Protop.Proof.rightId Mor.suc))
          (Protop.Proof.pairCong (Proof.compCongR Mor.suc (Protop.Proof.rightId isqrt))
            (Protop.Proof.rightId isqrt)))
    let eqOut : (P ∘ Mor.suc) ≅
        (((nextR *ₙ nextR) ≤ₙ k1) ∧ₜ (k1 <ₙ (natSucT nextR *ₙ natSucT nextR))) :=
      andSubst Mor.suc _ _ ⟫
      andCong
        (natLeSubst Mor.suc (isqrt *ₙ isqrt) Mor.id ⟫
         natLeCong (binComp mul Mor.suc isqrt isqrt ⟫ binCong mul sqrtSuc sqrtSuc) (Protop.Proof.leftId Mor.suc))
        (natLtSubst Mor.suc Mor.id (r1 *ₙ r1) ⟫
         natLtCong (Protop.Proof.leftId Mor.suc)
           (binComp mul Mor.suc r1 r1 ⟫
            binCong mul (Protop.Proof.ass Mor.suc isqrt Mor.suc ⟫ Proof.compCongR Mor.suc sqrtSuc)
              (Protop.Proof.ass Mor.suc isqrt Mor.suc ⟫ Proof.compCongR Mor.suc sqrtSuc)))
    let hBody : P ⊢ₜ (((nextR *ₙ nextR) ≤ₙ k1) ∧ₜ (k1 <ₙ (natSucT nextR *ₙ natSucT nextR))) :=
      natCaseAt tooBig
        (let C0 := P ∧ₜ (tooBig =ₜ natZeroT)
         let hNext : C0 ⊢ₜ (nextR =ₜ r1) :=
           eqTrans
             (eqCong condNat (eqPairIntro (andElim2 P (tooBig =ₜ natZeroT)) (eqReflEntails C0 (Mor.pair r1 isqrt))))
             (entailsOfValid C0 (eqOfProof (condNatZero_cong r1 isqrt)))
         let hSqLe : C0 ⊢ₜ ((nextR *ₙ nextR) ≤ₙ k1) :=
           eqTrans (eqBinCong monus (eqBinCong mul hNext hNext) (eqReflEntails C0 k1))
             (andElim2 P (tooBig =ₜ natZeroT))
         let hIhLt : C0 ⊢ₜ (k1 ≤ₙ (r1 *ₙ r1)) :=
           let ihLt := entailsTrans (andElim1 P (tooBig =ₜ natZeroT)) (andElim2 _ (Mor.id <ₙ (r1 *ₙ r1)))
           eqTrans (entailsOfValid C0 (eqOfProof (binCong monus (Protop.Proof.sym (Protop.Proof.rightId Mor.suc)) (Protop.Proof.refl (r1 *ₙ r1))))) ihLt
         let hSqStrict : C0 ⊢ₜ ((r1 *ₙ r1) <ₙ (natSucT r1 *ₙ natSucT r1)) :=
           let wit := r1 +ₙ r1
           let hEq : C0 ⊢ₜ ((natSucT (r1 *ₙ r1) +ₙ wit) =ₜ (natSucT r1 *ₙ natSucT r1)) :=
             entailsOfValid C0 (eqOfProof (natPoly1 r1
               (.add (.suc (.mul (.atom 0) (.atom 0))) (.add (.atom 0) (.atom 0)))
               (.mul (.suc (.atom 0)) (.suc (.atom 0)))))
           natLeOfAdd (natSucT (r1 *ₙ r1)) (natSucT r1 *ₙ natSucT r1) wit hEq
         let hSqLt : C0 ⊢ₜ (k1 <ₙ (natSucT nextR *ₙ natSucT nextR)) :=
           natLtOfLeOfLt hIhLt
             (eqTrans (eqBinCong monus (eqReflEntails C0 (natSucT (r1 *ₙ r1)))
               (eqBinCong mul (eqCong Mor.suc hNext) (eqCong Mor.suc hNext))) hSqStrict)
         andIntro hSqLe hSqLt)
        (let C1 := (P ∘ Mor.fst) ∧ₜ ((tooBig ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let nextR1 := nextR ∘ Mor.fst
         let r1F := r1 ∘ Mor.fst
         let isqrt1 := isqrt ∘ Mor.fst
         let k1F := k1 ∘ Mor.fst
         let hNext : C1 ⊢ₜ (nextR1 =ₜ isqrt1) :=
           let eqSub : nextR1 ≅ natCondT (tooBig ∘ Mor.fst) r1F isqrt1 :=
             Protop.Proof.ass condNat (Mor.pair tooBig (Mor.pair r1 isqrt)) Mor.fst ⟫
             Proof.compCongR condNat
               (Protop.Proof.pairComp tooBig (Mor.pair r1 isqrt) Mor.fst ⟫
                Protop.Proof.pairCong (Protop.Proof.refl (tooBig ∘ Mor.fst))
                  (Protop.Proof.pairComp r1 isqrt Mor.fst))
           eqTrans (entailsOfValid C1 (eqOfProof eqSub))
             (eqTrans (eqCong condNat (eqPairIntro (andElim2 _ _) (eqReflEntails C1 _)))
               (entailsOfValid C1 (eqOfProof (condNatSuc_cong Mor.snd r1F isqrt1))))
         let hIhLe : C1 ⊢ₜ ((isqrt1 *ₙ isqrt1) ≤ₙ Mor.fst) :=
           let eqSub : (((isqrt *ₙ isqrt) ≤ₙ Mor.id) ∘ Mor.fst) ≅ ((isqrt1 *ₙ isqrt1) ≤ₙ Mor.fst) :=
             natLeSubst Mor.fst (isqrt *ₙ isqrt) Mor.id ⟫
             natLeCong (binComp mul Mor.fst isqrt isqrt) (Protop.Proof.leftId Mor.fst)
           entailsCong (Protop.Proof.refl C1) eqSub
             (entailsTrans (andElim1 (P ∘ Mor.fst) _) (entailsSubst Mor.fst (andElim1 _ _)))
         let hLeK1 : C1 ⊢ₜ ((Mor.fst : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat) ≤ₙ k1F) :=
           natLeSelfSuc C1 Mor.fst
         let hSqLe1 : C1 ⊢ₜ ((nextR1 *ₙ nextR1) ≤ₙ k1F) :=
           eqTrans
             (eqBinCong monus (eqBinCong mul hNext hNext) (eqReflEntails C1 k1F))
             (natLeTrans hIhLe hLeK1)
         let hNotLe : C1 ⊢ₜ ¬ₜ ((r1F *ₙ r1F) ≤ₙ k1F) :=
           let eqTooBig : (tooBig ∘ Mor.fst) ≅ ((r1F *ₙ r1F) -ₙ k1F) :=
             binComp monus Mor.fst (r1 *ₙ r1) k1 ⟫ binCong monus (binComp mul Mor.fst r1 r1) (Protop.Proof.refl k1F)
           notIntro
             (let ant := C1 ∧ₜ ((r1F *ₙ r1F) ≤ₙ k1F)
              let h1 := eqTrans (eqSymm (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl C1)
                (eqCongTerm eqTooBig (Protop.Proof.refl (natSucT Mor.snd))) (andElim2 _ _)))) (andElim2 C1 _)
              sucNeZero h1)
         let hNextToR1 : C1 ⊢ₜ (natSucT nextR1 =ₜ r1F) :=
           eqTrans (eqCong Mor.suc hNext)
             (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc isqrt Mor.fst))))
         let hLt1 : C1 ⊢ₜ (k1F <ₙ (natSucT nextR1 *ₙ natSucT nextR1)) :=
           eqTrans
             (eqBinCong monus (eqReflEntails C1 (natSucT k1F))
               (eqBinCong mul hNextToR1 hNextToR1))
             (natNotLeToLt hNotLe)
         let eqBack : ((((nextR *ₙ nextR) ≤ₙ k1) ∧ₜ (k1 <ₙ (natSucT nextR *ₙ natSucT nextR))) ∘ Mor.fst) ≅
             (((nextR1 *ₙ nextR1) ≤ₙ k1F) ∧ₜ (k1F <ₙ (natSucT nextR1 *ₙ natSucT nextR1))) :=
           andSubst Mor.fst _ _ ⟫
           andCong
             (natLeSubst Mor.fst (nextR *ₙ nextR) k1 ⟫ natLeCong (binComp mul Mor.fst nextR nextR) (Protop.Proof.refl k1F))
             (natLtSubst Mor.fst k1 (natSucT nextR *ₙ natSucT nextR) ⟫
              natLtCong (Protop.Proof.refl k1F) (binComp mul Mor.fst (natSucT nextR) (natSucT nextR) ⟫
                binCong mul (Protop.Proof.ass Mor.suc nextR Mor.fst) (Protop.Proof.ass Mor.suc nextR Mor.fst)))
         entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqBack) (andIntro hSqLe1 hLt1))
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqOut) hBody
  natIndClosed h0 hS

private theorem isqrtSpecUniv_isPure : isqrtSpecUniv.isPure = Bool.true := by
  have _ := isqrt_isPure
  have _ := @natSqrtZero_cong_isPure
  have _ := @natSqrtSuc_cong_isPure
  prove_pure

def isqrtSpec {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (((natSqrtT n *ₙ natSqrtT n) ≤ₙ n) ∧ₜ (n <ₙ (natSucT (natSqrtT n) *ₙ natSucT (natSqrtT n)))) :=
  let eqP : ((((isqrt *ₙ isqrt) ≤ₙ Mor.id) ∧ₜ (Mor.id <ₙ (natSucT isqrt *ₙ natSucT isqrt))) ∘ n) ≅
      (((natSqrtT n *ₙ natSqrtT n) ≤ₙ n) ∧ₜ (n <ₙ (natSucT (natSqrtT n) *ₙ natSucT (natSqrtT n)))) :=
    andSubst n _ _ ⟫
    andCong
      (natLeSubst n (isqrt *ₙ isqrt) Mor.id ⟫ natLeCong (binComp mul n isqrt isqrt) (Protop.Proof.leftId n))
      (natLtSubst n Mor.id (natSucT isqrt *ₙ natSucT isqrt) ⟫
       natLtCong (Protop.Proof.leftId n)
         (binComp mul n (natSucT isqrt) (natSucT isqrt) ⟫
          binCong mul (Protop.Proof.ass Mor.suc isqrt n) (Protop.Proof.ass Mor.suc isqrt n)))
  entailsOfValid θ (validCong eqP (validSubst n isqrtSpecUniv))

theorem isqrtSpec_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (isqrtSpec θ n).isPure = Bool.true := by
  have _ := isqrtSpecUniv_isPure
  have _ := isqrt_isPure
  prove_pure

-- ============================================================
-- 9. Polymorphic `natCase`, Squares, Strong Induction, `2 * q² ≠ p²`
-- ============================================================

def natCaseZ (X : Ob) : Ob.top ⟶ (X ^ₜ (X ×ₜ X)) :=
  Mor.curry ((Mor.fst (X := X) (Y := X)) ∘ (Mor.snd (X := Ob.top) (Y := X ×ₜ X)))

def natCaseS (X : Ob) : (X ^ₜ (X ×ₜ X)) ⟶ (X ^ₜ (X ×ₜ X)) :=
  Mor.curry ((Mor.snd (X := X) (Y := X)) ∘ (Mor.snd (X := X ^ₜ (X ×ₜ X)) (Y := X ×ₜ X)))

def natCaseCurried (X : Ob) : Ob.nat ⟶ (X ^ₜ (X ×ₜ X)) :=
  Mor.natRec (natCaseZ X) (natCaseS X)

def natCaseMor (X : Ob) : (Ob.nat ×ₜ (X ×ₜ X)) ⟶ X :=
  Mor.eval ∘ Mor.pair ((natCaseCurried X ∘ natToBool) ∘ Mor.fst) Mor.snd

def natCaseT {Γ X : Ob} (n : Γ ⟶ Ob.nat) (z s : Γ ⟶ X) : Γ ⟶ X :=
  natCaseMor X ∘ Mor.pair n (Mor.pair z s)

theorem natCaseZ_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (natCaseZ X).isPure = Bool.true := by prove_pure

theorem natCaseS_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (natCaseS X).isPure = Bool.true := by prove_pure

theorem natCaseCurried_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (natCaseCurried X).isPure = Bool.true := by
  have _ := natCaseZ_isPure hx
  have _ := natCaseS_isPure hx
  prove_pure

theorem natCaseMor_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (natCaseMor X).isPure = Bool.true := by
  have _ := natCaseCurried_isPure hx
  have _ := natToBool_isPure
  prove_pure

theorem natCaseT_isPure {Γ X : Ob} {n : Γ ⟶ Ob.nat} {z s : Γ ⟶ X}
    (hn : n.isPure = Bool.true) (hz : z.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (natCaseT n z s).isPure = Bool.true := by
  have _ := @natCaseMor_isPure
  prove_pure

def natCaseZero_cong {Γ X : Ob} (z s : Γ ⟶ X) :
    natCaseT natZeroT z s ≅ z :=
  let zCurry := natCaseZ X
  let sCurry := natCaseS X
  Protop.Proof.ass Mor.eval (Mor.pair ((natCaseCurried X ∘ natToBool) ∘ Mor.fst) Mor.snd) (Mor.pair natZeroT (Mor.pair z s)) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp ((natCaseCurried X ∘ natToBool) ∘ Mor.fst) Mor.snd (Mor.pair natZeroT (Mor.pair z s)) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass (natCaseCurried X ∘ natToBool) Mor.fst (Mor.pair natZeroT (Mor.pair z s)) ⟫
        Proof.compCongR (natCaseCurried X ∘ natToBool) (Protop.Proof.pair1 natZeroT (Mor.pair z s)) ⟫
        Protop.Proof.ass (natCaseCurried X) natToBool (natZeroT (Γ := Γ)) ⟫
        Proof.compCongR (natCaseCurried X) (natToBoolZero_cong (Γ := Γ)) ⟫
        Protop.Proof.sym (Protop.Proof.ass (natCaseCurried X) Mor.zero (Mor.bang Γ)) ⟫
        Proof.compCongL (Protop.Proof.recZ zCurry sCurry) (Mor.bang Γ))
       (Protop.Proof.pair2 natZeroT (Mor.pair z s))) ⟫
  Protop.Proof.betaExp ((Mor.fst (X := X) (Y := X)) ∘ (Mor.snd (X := Ob.top) (Y := X ×ₜ X))) (Mor.bang Γ) (Mor.pair z s) ⟫
  Protop.Proof.ass Mor.fst Mor.snd (Mor.pair (Mor.bang Γ) (Mor.pair z s)) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair2 (Mor.bang Γ) (Mor.pair z s)) ⟫
  Protop.Proof.pair1 z s

def natCaseSuc_cong {Γ X : Ob} (n : Γ ⟶ Ob.nat) (z s : Γ ⟶ X) :
    natCaseT (natSucT n) z s ≅ s :=
  let zCurry := natCaseZ X
  let sCurry := natCaseS X
  Protop.Proof.ass Mor.eval (Mor.pair ((natCaseCurried X ∘ natToBool) ∘ Mor.fst) Mor.snd) (Mor.pair (natSucT n) (Mor.pair z s)) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp ((natCaseCurried X ∘ natToBool) ∘ Mor.fst) Mor.snd (Mor.pair (natSucT n) (Mor.pair z s)) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass (natCaseCurried X ∘ natToBool) Mor.fst (Mor.pair (natSucT n) (Mor.pair z s)) ⟫
        Proof.compCongR (natCaseCurried X ∘ natToBool) (Protop.Proof.pair1 (natSucT n) (Mor.pair z s)) ⟫
        Protop.Proof.ass (natCaseCurried X) natToBool (natSucT n) ⟫
        Proof.compCongR (natCaseCurried X)
          (natToBoolSuc_cong n ⟫ Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ)) ⟫
        Protop.Proof.sym (Protop.Proof.ass (natCaseCurried X) Mor.suc (natZeroT (Γ := Γ))) ⟫
        Proof.compCongL (Protop.Proof.recS zCurry sCurry) (natZeroT (Γ := Γ)) ⟫
        Protop.Proof.ass sCurry (natCaseCurried X) (natZeroT (Γ := Γ)))
       (Protop.Proof.pair2 (natSucT n) (Mor.pair z s))) ⟫
  Protop.Proof.betaExp ((Mor.snd (X := X) (Y := X)) ∘ (Mor.snd (X := X ^ₜ (X ×ₜ X)) (Y := X ×ₜ X))) (natCaseCurried X ∘ (natZeroT (Γ := Γ))) (Mor.pair z s) ⟫
  Protop.Proof.ass Mor.snd Mor.snd (Mor.pair (natCaseCurried X ∘ (natZeroT (Γ := Γ))) (Mor.pair z s)) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair2 (natCaseCurried X ∘ (natZeroT (Γ := Γ))) (Mor.pair z s)) ⟫
  Protop.Proof.pair2 z s

theorem natCaseZero_cong_isPure {Γ X : Ob} {z s : Γ ⟶ X}
    (hz : z.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (natCaseZero_cong z s).isPure = Bool.true := by
  have _ := @natCaseZ_isPure
  have _ := @natCaseS_isPure
  have _ := @natCaseCurried_isPure
  have _ := @natCaseMor_isPure
  have _ := natToBool_isPure
  have _ := @natToBoolZero_cong_isPure
  prove_pure

theorem natCaseSuc_cong_isPure {Γ X : Ob} {n : Γ ⟶ Ob.nat} {z s : Γ ⟶ X}
    (hn : n.isPure = Bool.true) (hz : z.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (natCaseSuc_cong n z s).isPure = Bool.true := by
  have _ := @natCaseZ_isPure
  have _ := @natCaseS_isPure
  have _ := @natCaseCurried_isPure
  have _ := @natCaseMor_isPure
  have _ := natToBool_isPure
  have _ := @natToBoolSuc_cong_isPure
  prove_pure

def sqLtOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ b)) : θ ⊢ₜ ((a *ₙ a) <ₙ (b *ₙ b)) :=
  let u := b -ₙ natSucT a
  let hWit : θ ⊢ₜ ((natSucT a +ₙ u) =ₜ b) := natLeAddWitness h
  let wit := (a +ₙ a) +ₙ (u *ₙ ((a +ₙ a) +ₙ natSucT (natSucT u)))
  let hPoly : θ ⊢ₜ ((natSucT (a *ₙ a) +ₙ wit) =ₜ ((natSucT a +ₙ u) *ₙ (natSucT a +ₙ u))) :=
    entailsOfValid θ (eqOfProof (natPoly2 a u
      (.add (.suc (.mul (.atom 0) (.atom 0)))
        (.add (.add (.atom 0) (.atom 0))
          (.mul (.atom 1) (.add (.add (.atom 0) (.atom 0)) (.suc (.suc (.atom 1)))))))
      (.mul (.add (.suc (.atom 0)) (.atom 1)) (.add (.suc (.atom 0)) (.atom 1)))))
  let hEq : θ ⊢ₜ ((natSucT (a *ₙ a) +ₙ wit) =ₜ (b *ₙ b)) :=
    eqTrans hPoly (eqBinCong mul hWit hWit)
  natLeOfAdd (natSucT (a *ₙ a)) (b *ₙ b) wit hEq

def ltOfSqLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a *ₙ a) <ₙ (b *ₙ b))) : θ ⊢ₜ (a <ₙ b) :=
  natNotLeToLt
    (notIntro
      (natLtIrrefl
        (natLtOfLtOfLe (entailsTrans (andElim1 θ (b ≤ₙ a)) h)
          (natMulLeMono (andElim2 θ (b ≤ₙ a)) (andElim2 θ (b ≤ₙ a))))))

def sqLeIff {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    Valid (((a *ₙ a) ≤ₙ (b *ₙ b)) ⇔ₜ (a ≤ₙ b)) :=
  let hFwd : ((a *ₙ a) ≤ₙ (b *ₙ b)) ⊢ₜ (a ≤ₙ b) :=
    orElimCtx (entailsOfValid _ (natLeDecidable a b))
      (andElim2 _ (a ≤ₙ b))
      (let ant := ((a *ₙ a) ≤ₙ (b *ₙ b)) ∧ₜ ¬ₜ (a ≤ₙ b)
       let hbLt : ant ⊢ₜ (b <ₙ a) := natNotLeToLt (andElim2 _ (¬ₜ (a ≤ₙ b)))
       let hSqLt : ant ⊢ₜ ((b *ₙ b) <ₙ (a *ₙ a)) := sqLtOfLt hbLt
       ffElimCtx (natLtIrrefl (natLtOfLeOfLt (andElim1 _ _) hSqLt)) (a ≤ₙ b))
  let hBwd : (a ≤ₙ b) ⊢ₜ ((a *ₙ a) ≤ₙ (b *ₙ b)) :=
    natMulLeMono (entailsRefl (a ≤ₙ b)) (entailsRefl (a ≤ₙ b))
  iffIntroValid hFwd hBwd

theorem sqLtOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ b)} (hh : h.isPure = Bool.true) :
    (sqLtOfLt h).isPure = Bool.true := by prove_pure

theorem ltOfSqLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a *ₙ a) <ₙ (b *ₙ b))} (hh : h.isPure = Bool.true) :
    (ltOfSqLt h).isPure = Bool.true := by prove_pure

theorem sqLeIff_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (sqLeIff a b).isPure = Bool.true := by
  have _ := @sqLtOfLt_isPure
  prove_pure

def natStrongIndHyp {Γ : Ob} (P : Pred (Γ ×ₜ Ob.nat)) : Pred (Γ ×ₜ Ob.nat) :=
  forallₜ (((Mor.snd : (Γ ×ₜ Ob.nat) ×ₜ Ob.nat ⟶ Ob.nat) <ₙ (Mor.snd ∘ Mor.fst)) ⇒ₜ
    (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd))

theorem natStrongIndHyp_isPure {Γ : Ob} {P : Pred (Γ ×ₜ Ob.nat)}
    (hP : P.isPure = Bool.true) :
    (natStrongIndHyp P).isPure = Bool.true := by prove_pure

def natStrongInd {Γ : Ob} (P : Pred (Γ ×ₜ Ob.nat))
    (hStep : natStrongIndHyp P ⊢ₜ P) :
    Valid P :=
  let ctx := Γ ×ₜ Ob.nat
  let Q : Pred ctx := natStrongIndHyp P
  let p0 : Γ ⟶ ctx := Mor.pair Mor.id natZeroT
  let hz : Valid (Q ∘ p0) :=
    let k0 : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let body0 : Pred (Γ ×ₜ Ob.nat) := (k0 <ₙ natZeroT) ⇒ₜ P
    let eq0 : (Q ∘ p0) ≅ forallₜ body0 :=
      forallSubst p0 _ ⟫
      forallCong
        (impSubst (p0 ×ₘ Mor.id) _ _ ⟫
         impCong
           (natLtSubst (p0 ×ₘ Mor.id) Mor.snd (Mor.snd ∘ Mor.fst) ⟫
            natLtCong (Proof.sndProdMap p0 Mor.id ⟫ Protop.Proof.leftId Mor.snd)
              (Protop.Proof.ass Mor.snd Mor.fst (p0 ×ₘ Mor.id) ⟫
               Proof.compCongR Mor.snd (Proof.fstProdMap p0 Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass Mor.snd p0 Mor.fst) ⟫
               Proof.compCongL (Protop.Proof.pair2 Mor.id natZeroT) Mor.fst ⟫
               natZeroSubst Mor.fst))
           (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (p0 ×ₘ Mor.id) ⟫
            Proof.compCongR P
              (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (p0 ×ₘ Mor.id) ⟫
               Protop.Proof.pairCong
                 (Protop.Proof.ass Mor.fst Mor.fst (p0 ×ₘ Mor.id) ⟫
                  Proof.compCongR Mor.fst (Proof.fstProdMap p0 Mor.id) ⟫
                  Protop.Proof.sym (Protop.Proof.ass Mor.fst p0 Mor.fst) ⟫
                  Proof.compCongL (Protop.Proof.pair1 Mor.id natZeroT) Mor.fst ⟫
                  Protop.Proof.leftId Mor.fst)
                 (Proof.sndProdMap p0 Mor.id ⟫ Protop.Proof.leftId Mor.snd) ⟫
               Proof.pairEta) ⟫
            Protop.Proof.rightId P))
    let hBody0 : Valid body0 :=
      impIntroValid
        (let hEqZ : (k0 <ₙ natZeroT) ⊢ₜ (natSucT k0 =ₜ natZeroT) :=
           eqTrans (entailsOfValid _ (eqOfProof (Protop.Proof.sym (monusZeroR_cong (natSucT k0)))))
             (entailsRefl (k0 <ₙ natZeroT))
         ffElimCtx (sucNeZero hEqZ) P)
    validCong (Protop.Proof.sym eq0) (forallIntroValid hBody0)
  let hS : Q ⊢ₜ (Q ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let m := Mor.id (X := Γ) ×ₘ Mor.suc
    let k1 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let n1 : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let γ1 : (ctx ×ₜ Ob.nat) ⟶ Γ := Mor.fst ∘ Mor.fst
    let pk1 : Pred (ctx ×ₜ Ob.nat) := P ∘ Mor.pair γ1 k1
    let bodyS : Pred (ctx ×ₜ Ob.nat) := (k1 <ₙ natSucT n1) ⇒ₜ pk1
    let eqS : (Q ∘ m) ≅ forallₜ bodyS :=
      forallSubst m _ ⟫
      forallCong
        (impSubst (m ×ₘ Mor.id) _ _ ⟫
         impCong
           (natLtSubst (m ×ₘ Mor.id) Mor.snd (Mor.snd ∘ Mor.fst) ⟫
            natLtCong (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd)
              (Protop.Proof.ass Mor.snd Mor.fst (m ×ₘ Mor.id) ⟫
               Proof.compCongR Mor.snd (Proof.fstProdMap m Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass Mor.snd m Mor.fst) ⟫
               Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst ⟫
               Protop.Proof.ass Mor.suc Mor.snd Mor.fst))
           (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (m ×ₘ Mor.id) ⟫
            Proof.compCongR P
              (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (m ×ₘ Mor.id) ⟫
               Protop.Proof.pairCong
                 (Protop.Proof.ass Mor.fst Mor.fst (m ×ₘ Mor.id) ⟫
                  Proof.compCongR Mor.fst (Proof.fstProdMap m Mor.id) ⟫
                  Protop.Proof.sym (Protop.Proof.ass Mor.fst m Mor.fst) ⟫
                  Proof.compCongL (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) Mor.fst)
                 (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
    let hBody : (Q ∘ Mor.fst) ⊢ₜ bodyS :=
      impIntro
        (let C := (Q ∘ Mor.fst) ∧ₜ (k1 <ₙ natSucT n1)
         let hkLeN : C ⊢ₜ (k1 ≤ₙ n1) :=
           eqTrans
             (entailsOfValid C (eqOfProof (Protop.Proof.sym (monusSucSuc_cong k1 n1))))
             (andElim2 (Q ∘ Mor.fst) (k1 <ₙ natSucT n1))
         orElimCtx (entailsOfValid C (natEqDecidable k1 n1))
           (let Ceq := C ∧ₜ (k1 =ₜ n1)
            let hPn : Ceq ⊢ₜ (P ∘ Mor.fst) :=
              entailsTrans (andElim1 C (k1 =ₜ n1))
                (entailsTrans (andElim1 (Q ∘ Mor.fst) (k1 <ₙ natSucT n1)) (entailsSubst Mor.fst hStep))
            let Psub : Pred ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) := P ∘ Mor.pair (γ1 ∘ Mor.fst) Mor.snd
            let hFstPair : (Mor.fst : (ctx ×ₜ Ob.nat) ⟶ ctx) ≅ Mor.pair γ1 n1 :=
              Protop.Proof.sym (Protop.Proof.leftId (Mor.fst : (ctx ×ₜ Ob.nat) ⟶ ctx)) ⟫
              Proof.compCongL (Protop.Proof.sym Proof.pairEta) (Mor.fst : (ctx ×ₜ Ob.nat) ⟶ ctx) ⟫
              Protop.Proof.pairComp (Mor.fst : ctx ⟶ Γ) (Mor.snd : ctx ⟶ Ob.nat) Mor.fst
            let hPnSub : Ceq ⊢ₜ (Psub ∘ Mor.pair Mor.id n1) :=
              let eqN : (Psub ∘ Mor.pair Mor.id n1) ≅ (P ∘ Mor.fst) :=
                Protop.Proof.ass P (Mor.pair (γ1 ∘ Mor.fst) Mor.snd) (Mor.pair Mor.id n1) ⟫
                Proof.compCongR P
                  (Protop.Proof.pairComp (γ1 ∘ Mor.fst) Mor.snd (Mor.pair Mor.id n1) ⟫
                   Protop.Proof.pairCong
                     (Protop.Proof.ass γ1 Mor.fst (Mor.pair Mor.id n1) ⟫
                      Proof.compCongR γ1 (Protop.Proof.pair1 Mor.id n1) ⟫
                      Protop.Proof.rightId γ1)
                     (Protop.Proof.pair2 Mor.id n1) ⟫
                   Protop.Proof.sym hFstPair)
              entailsCong (Protop.Proof.refl Ceq) (Protop.Proof.sym eqN) hPn
            let hPkSub : Ceq ⊢ₜ (Psub ∘ Mor.pair Mor.id k1) :=
              eqSubstPred Psub (eqSymm (andElim2 C (k1 =ₜ n1))) hPnSub
            let eqK : (Psub ∘ Mor.pair Mor.id k1) ≅ pk1 :=
              Protop.Proof.ass P (Mor.pair (γ1 ∘ Mor.fst) Mor.snd) (Mor.pair Mor.id k1) ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp (γ1 ∘ Mor.fst) Mor.snd (Mor.pair Mor.id k1) ⟫
                 Protop.Proof.pairCong
                   (Protop.Proof.ass γ1 Mor.fst (Mor.pair Mor.id k1) ⟫
                    Proof.compCongR γ1 (Protop.Proof.pair1 Mor.id k1) ⟫
                    Protop.Proof.rightId γ1)
                   (Protop.Proof.pair2 Mor.id k1))
            entailsCong (Protop.Proof.refl Ceq) eqK hPkSub)
           (let Cne := C ∧ₜ (¬ₜ (k1 =ₜ n1))
            let hNotNLeK : Cne ⊢ₜ ¬ₜ (n1 ≤ₙ k1) :=
              notIntro
                (notElim
                  (entailsTrans (andElim1 _ _) (andElim2 C (¬ₜ (k1 =ₜ n1))))
                  (natLeAntisym (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hkLeN))
                    (andElim2 Cne (n1 ≤ₙ k1)))
                  ff)
            let hkLtN : Cne ⊢ₜ (k1 <ₙ n1) := natNotLeToLt hNotNLeK
            let hQ1 : Cne ⊢ₜ (Q ∘ Mor.fst) :=
              entailsTrans (andElim1 C (¬ₜ (k1 =ₜ n1))) (andElim1 (Q ∘ Mor.fst) (k1 <ₙ natSucT n1))
            let hQSub : Cne ⊢ₜ forallₜ (((Mor.snd : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (n1 ∘ Mor.fst)) ⇒ₜ
                (P ∘ Mor.pair (γ1 ∘ Mor.fst) Mor.snd)) :=
              -- Substitute `Mor.pair γ1 k1` directly via `forallElim` on `(Q ∘ Mor.fst)`? Wait: `Q` is `forallₜ (...)` at `ctx`.
              -- Use `entailsCong` with `forallSubst Mor.fst` to expose `forallₜ` in `ctx ×ₜ Ob.nat`!
              let eqQ1 : (Q ∘ Mor.fst) ≅
                  forallₜ (((Mor.snd : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (n1 ∘ Mor.fst)) ⇒ₜ
                    (P ∘ Mor.pair (γ1 ∘ Mor.fst) Mor.snd)) :=
                forallSubst Mor.fst _ ⟫
                forallCong
                  (impSubst (Mor.fst ×ₘ Mor.id) _ _ ⟫
                   impCong
                     (natLtSubst (Mor.fst ×ₘ Mor.id) Mor.snd (Mor.snd ∘ Mor.fst) ⟫
                      natLtCong (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                        (Protop.Proof.ass Mor.snd Mor.fst (Mor.fst ×ₘ Mor.id) ⟫
                         Proof.compCongR Mor.snd (Proof.fstProdMap Mor.fst Mor.id) ⟫
                         Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
                     (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.fst ×ₘ Mor.id) ⟫
                      Proof.compCongR P
                        (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (Mor.fst ×ₘ Mor.id) ⟫
                         Protop.Proof.pairCong
                           (Protop.Proof.ass Mor.fst Mor.fst (Mor.fst ×ₘ Mor.id) ⟫
                            Proof.compCongR Mor.fst (Proof.fstProdMap Mor.fst Mor.id) ⟫
                            Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
                           (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
              entailsCong (Protop.Proof.refl Cne) eqQ1 hQ1
            let hInst := forallElim hQSub k1
            let eqInst : ((((Mor.snd : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (n1 ∘ Mor.fst)) ⇒ₜ
                (P ∘ Mor.pair (γ1 ∘ Mor.fst) Mor.snd)) ∘ Mor.pair Mor.id k1) ≅
                ((k1 <ₙ n1) ⇒ₜ pk1) :=
              impSubst (Mor.pair Mor.id k1) _ _ ⟫
              impCong
                (natLtSubst (Mor.pair Mor.id k1) Mor.snd (n1 ∘ Mor.fst) ⟫
                 natLtCong (Protop.Proof.pair2 Mor.id k1)
                   (Protop.Proof.ass n1 Mor.fst (Mor.pair Mor.id k1) ⟫
                    Proof.compCongR n1 (Protop.Proof.pair1 Mor.id k1) ⟫
                    Protop.Proof.rightId n1))
                (Protop.Proof.ass P (Mor.pair (γ1 ∘ Mor.fst) Mor.snd) (Mor.pair Mor.id k1) ⟫
                 Proof.compCongR P
                   (Protop.Proof.pairComp (γ1 ∘ Mor.fst) Mor.snd (Mor.pair Mor.id k1) ⟫
                    Protop.Proof.pairCong
                      (Protop.Proof.ass γ1 Mor.fst (Mor.pair Mor.id k1) ⟫
                       Proof.compCongR γ1 (Protop.Proof.pair1 Mor.id k1) ⟫
                       Protop.Proof.rightId γ1)
                      (Protop.Proof.pair2 Mor.id k1)))
            impElim (entailsCong (Protop.Proof.refl Cne) eqInst hInst) hkLtN))
    entailsCong (Protop.Proof.refl Q) (Protop.Proof.sym eqS) (forallIntro hBody)
  let hQ : Valid Q := natIndValid hz hS
  let hQSuc : Valid (Q ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) := validSubst (Mor.id ×ₘ Mor.suc) hQ
  let eqSub : (Q ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) ≅
      forallₜ (((Mor.snd : (ctx ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (natSucT (Mor.snd : ctx ⟶ Ob.nat) ∘ Mor.fst)) ⇒ₜ
        (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) :=
    forallSubst (Mor.id ×ₘ Mor.suc) _ ⟫
    forallCong
      (impSubst ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) _ _ ⟫
       impCong
         (natLtSubst ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) Mor.snd (Mor.snd ∘ Mor.fst) ⟫
          natLtCong (Proof.sndProdMap (Mor.id ×ₘ Mor.suc) Mor.id ⟫ Protop.Proof.leftId Mor.snd)
            (Protop.Proof.ass Mor.snd Mor.fst ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) ⟫
             Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.id ×ₘ Mor.suc) Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.id ×ₘ Mor.suc) Mor.fst) ⟫
             Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst))
         (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) ⟫
          Proof.compCongR P
            (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) ⟫
             Protop.Proof.pairCong
               (Protop.Proof.ass Mor.fst Mor.fst ((Mor.id ×ₘ Mor.suc) ×ₘ Mor.id) ⟫
                Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.id ×ₘ Mor.suc) Mor.id) ⟫
                Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.id ×ₘ Mor.suc) Mor.fst) ⟫
                Proof.compCongL (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) Mor.fst)
               (Proof.sndProdMap (Mor.id ×ₘ Mor.suc) Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
  let hInst : Valid
      ((((Mor.snd : (ctx ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (natSucT (Mor.snd : ctx ⟶ Ob.nat) ∘ Mor.fst)) ⇒ₜ
         (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ Mor.pair Mor.id (Mor.snd : ctx ⟶ Ob.nat)) :=
    forallElimValid (validCong eqSub hQSuc) Mor.snd
  let eqFin :
      ((((Mor.snd : (ctx ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (natSucT (Mor.snd : ctx ⟶ Ob.nat) ∘ Mor.fst)) ⇒ₜ
         (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ Mor.pair Mor.id (Mor.snd : ctx ⟶ Ob.nat)) ≅
      (((Mor.snd : ctx ⟶ Ob.nat) <ₙ natSucT (Mor.snd : ctx ⟶ Ob.nat)) ⇒ₜ P) :=
    impSubst (Mor.pair Mor.id Mor.snd) _ _ ⟫
    impCong
      (natLtSubst (Mor.pair Mor.id Mor.snd) Mor.snd (natSucT Mor.snd ∘ Mor.fst) ⟫
       natLtCong (Protop.Proof.pair2 Mor.id Mor.snd)
         (Protop.Proof.ass (natSucT Mor.snd) Mor.fst (Mor.pair Mor.id Mor.snd) ⟫
          Proof.compCongR (natSucT Mor.snd) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
          Protop.Proof.rightId (natSucT Mor.snd)))
      (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.pair Mor.id Mor.snd) ⟫
       Proof.compCongR P
         (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (Mor.pair Mor.id Mor.snd) ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass Mor.fst Mor.fst (Mor.pair Mor.id Mor.snd) ⟫
             Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
             Protop.Proof.rightId Mor.fst)
            (Protop.Proof.pair2 Mor.id Mor.snd) ⟫
          Proof.pairEta) ⟫
       Protop.Proof.rightId P)
  impElimValid (validCong eqFin hInst) (validOfTt (natLtSelfSuc (tt (Γ := ctx)) Mor.snd))

theorem natStrongInd_isPure {Γ : Ob} {P : Pred (Γ ×ₜ Ob.nat)}
    {hStep : natStrongIndHyp P ⊢ₜ P} (hh : hStep.isPure = Bool.true) :
    (natStrongInd P hStep).isPure = Bool.true := by
  have _ := Proof.dom_isPure hh
  have _ := @natStrongIndHyp_isPure
  prove_pure

private def natNumOne_cong {Γ : Ob} : natNumT (Γ := Γ) 1 ≅ natSucT natZeroT :=
  Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ)

private def natNumTwo_cong {Γ : Ob} : natNumT (Γ := Γ) 2 ≅ natSucT (natNumT 1) :=
  Protop.Proof.ass Mor.suc (Mor.suc ∘ Mor.zero) (Mor.bang Γ)

private def natNumTwoSucSuc_cong {Γ : Ob} : natNumT (Γ := Γ) 2 ≅ natSucT (natSucT natZeroT) :=
  natNumTwo_cong ⟫ Proof.compCongR Mor.suc natNumOne_cong

private theorem natNumTwoSucSuc_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (natNumTwoSucSuc_cong (Γ := Γ)).isPure = Bool.true := by prove_pure

private def twoMulSqNeSqUniv :
    Valid (forallₜ (((natZeroT <ₙ ((Mor.snd : (Ob.top ×ₜ Ob.nat) ⟶ Ob.nat) ∘ (Mor.fst : ((Ob.top ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ (Ob.top ×ₜ Ob.nat)))) ∧ₜ
      ((natNumT 2 *ₙ (((Mor.snd : (Ob.top ×ₜ Ob.nat) ⟶ Ob.nat) ∘ (Mor.fst : ((Ob.top ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ (Ob.top ×ₜ Ob.nat))) *ₙ
        ((Mor.snd : (Ob.top ×ₜ Ob.nat) ⟶ Ob.nat) ∘ (Mor.fst : ((Ob.top ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ (Ob.top ×ₜ Ob.nat))))) =ₜ
       (Mor.snd *ₙ Mor.snd))) ⇒ₜ
      (natNumT 1 =ₜ natZeroT))) := Protop.Proof.delay fun () =>
  let ctx := Ob.top ×ₜ Ob.nat
  let P : Pred ctx :=
    forallₜ (((natZeroT <ₙ (Mor.snd ∘ Mor.fst)) ∧ₜ
      ((natNumT 2 *ₙ ((Mor.snd ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
      (natNumT 1 =ₜ natZeroT))
  let hStep : natStrongIndHyp P ⊢ₜ P :=
    let C := (natStrongIndHyp P ∘ Mor.fst) ∧ₜ
      ((natZeroT <ₙ (Mor.snd ∘ Mor.fst)) ∧ₜ
        ((natNumT 2 *ₙ ((Mor.snd ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd)))
    let ih : (ctx ×ₜ Ob.nat) ⟶ Ob.omega := natStrongIndHyp P ∘ Mor.fst
    let q : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let p : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let hih : C ⊢ₜ ih := andElim1 _ _
    let hqPos : C ⊢ₜ (natZeroT <ₙ q) := entailsTrans (andElim2 _ _) (andElim1 _ _)
    let hEq : C ⊢ₜ ((natNumT 2 *ₙ (q *ₙ q)) =ₜ (p *ₙ p)) := entailsTrans (andElim2 _ _) (andElim2 _ _)
    let two := natNumT (Γ := ctx ×ₜ Ob.nat) 2
    let hTwoPos : C ⊢ₜ (natZeroT <ₙ two) :=
      eqTrans (entailsOfValid C (eqOfProof (binCong monus (Protop.Proof.refl _) natNumTwo_cong)))
        (natZeroLtSuc C (natNumT 1))
    let hDivSpec := natDivModSpec p two hTwoPos
    let k := natDivT p two
    let r := natModT p two
    let hpDiv : C ⊢ₜ (p =ₜ ((k *ₙ two) +ₙ r)) := andElim1Ctx hDivSpec
    let hrLt : C ⊢ₜ (r <ₙ two) := andElim2Ctx hDivSpec
    let hContra : C ⊢ₜ (natNumT 1 =ₜ natZeroT) :=
      natCaseAt r
        (let C0 := C ∧ₜ (r =ₜ natZeroT)
         let hp2k : C0 ⊢ₜ (p =ₜ (k *ₙ two)) :=
           eqTrans (entailsTrans (andElim1 _ _) hpDiv)
             (eqTrans (eqBinCong add (eqReflEntails C0 (k *ₙ two)) (andElim2 _ (r =ₜ natZeroT)))
               (addZeroR C0 (k *ₙ two)))
         let twoS := natSucT (natSucT natZeroT (Γ := ctx ×ₜ Ob.nat))
         let hTwoS : C0 ⊢ₜ (two =ₜ twoS) := entailsOfValid C0 (eqOfProof natNumTwoSucSuc_cong)
         let hSq1 : C0 ⊢ₜ ((two *ₙ (q *ₙ q)) =ₜ (two *ₙ (two *ₙ (k *ₙ k)))) :=
           eqTrans (entailsTrans (andElim1 _ _) hEq)
             (eqTrans (eqBinCong mul hp2k hp2k)
               (eqTrans (eqBinCong mul (eqBinCong mul (eqReflEntails C0 k) hTwoS) (eqBinCong mul (eqReflEntails C0 k) hTwoS))
                 (eqTrans (entailsOfValid C0 (eqOfProof (natPoly1 k
                   (.mul (.mul (.atom 0) (.suc (.suc (.lit 0)))) (.mul (.atom 0) (.suc (.suc (.lit 0)))))
                   (.mul (.suc (.suc (.lit 0))) (.mul (.suc (.suc (.lit 0))) (.mul (.atom 0) (.atom 0)))))))
                   (eqSymm (eqBinCong mul hTwoS (eqBinCong mul hTwoS (eqReflEntails C0 (k *ₙ k))))))))
         let hSqComm : C0 ⊢ₜ (((q *ₙ q) *ₙ two) =ₜ ((two *ₙ (k *ₙ k)) *ₙ two)) :=
           eqTrans (mulComm C0 (q *ₙ q) two)
             (eqTrans hSq1 (mulComm C0 two (two *ₙ (k *ₙ k))))
         let hq2 : C0 ⊢ₜ ((q *ₙ q) =ₜ (two *ₙ (k *ₙ k))) :=
           natMulCancelR (entailsTrans (andElim1 _ _) hTwoPos) hSqComm
         let hqPos0 : C0 ⊢ₜ (natZeroT <ₙ q) := entailsTrans (andElim1 _ _) hqPos
         let hqSqPos : C0 ⊢ₜ (natZeroT <ₙ (q *ₙ q)) := natMulPosOfPos hqPos0 hqPos0
         let hkPos : C0 ⊢ₜ (natZeroT <ₙ k) :=
           natNotLeToLt
             (notIntro
               (let ant := C0 ∧ₜ (k ≤ₙ natZeroT)
                let hk0 : ant ⊢ₜ (k =ₜ natZeroT) := natLeAntisym (andElim2 _ _) (natZeroLe ant k)
                let hqZero : ant ⊢ₜ ((q *ₙ q) =ₜ natZeroT) :=
                  eqTrans (entailsTrans (andElim1 _ _) hq2)
                    (eqTrans (eqBinCong mul (entailsOfValid ant (eqOfProof natNumTwoSucSuc_cong)) (eqBinCong mul hk0 hk0))
                      (entailsOfValid ant (eqOfProof (natPoly1 (natZeroT (Γ := ctx ×ₜ Ob.nat))
                        (.mul (.suc (.suc (.lit 0))) (.mul (.lit 0) (.lit 0))) (.lit 0)))))
                let hLtZ : ant ⊢ₜ (natZeroT <ₙ natZeroT) :=
                  eqTrans (eqBinCong monus (eqReflEntails ant (natSucT natZeroT)) (eqSymm hqZero))
                    (entailsTrans (andElim1 _ _) hqSqPos)
                natLtIrrefl hLtZ))
         let hkSqPos : C0 ⊢ₜ (natZeroT <ₙ (k *ₙ k)) := natMulPosOfPos hkPos hkPos
         let hkSqLt : C0 ⊢ₜ ((k *ₙ k) <ₙ (q *ₙ q)) :=
           let hAdd : C0 ⊢ₜ ((k *ₙ k) <ₙ ((k *ₙ k) +ₙ (k *ₙ k))) :=
             let hEqAdd : C0 ⊢ₜ ((natZeroT +ₙ (k *ₙ k)) <ₙ ((k *ₙ k) +ₙ (k *ₙ k))) :=
               natAddLtMonoL hkSqPos (natLeRefl C0 (k *ₙ k))
             eqTrans (entailsOfValid C0 (eqOfProof (binCong monus (Proof.compCongR Mor.suc (Protop.Proof.sym (addZeroL_cong (k *ₙ k)))) (Protop.Proof.refl _))))
               hEqAdd
           eqTrans
             (eqBinCong monus (eqReflEntails C0 (natSucT (k *ₙ k)))
               (eqTrans hq2
                 (eqTrans (eqBinCong mul hTwoS (eqReflEntails C0 (k *ₙ k)))
                   (entailsOfValid C0 (eqOfProof (Protop.Proof.sym (natPoly1 k
                     (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0)))
                     (.mul (.suc (.suc (.lit 0))) (.mul (.atom 0) (.atom 0))))))))))
             hAdd
         let hkLtQ : C0 ⊢ₜ (k <ₙ q) := ltOfSqLt hkSqLt
         let hIh1 : C0 ⊢ₜ (natStrongIndHyp P ∘ Mor.fst) := entailsTrans (andElim1 _ _) hih
         let eqIh : ((natStrongIndHyp P) ∘ Mor.fst) ≅
             forallₜ (((Mor.snd : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (q ∘ Mor.fst)) ⇒ₜ
               (P ∘ Mor.pair ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.snd)) :=
           forallSubst Mor.fst _ ⟫
           forallCong
             (impSubst (Mor.fst ×ₘ Mor.id) _ _ ⟫
              impCong
                (natLtSubst (Mor.fst ×ₘ Mor.id) Mor.snd (Mor.snd ∘ Mor.fst) ⟫
                 natLtCong (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                   (Protop.Proof.ass Mor.snd Mor.fst (Mor.fst ×ₘ Mor.id) ⟫
                    Proof.compCongR Mor.snd (Proof.fstProdMap Mor.fst Mor.id) ⟫
                    Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
                (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.fst ×ₘ Mor.id) ⟫
                 Proof.compCongR P
                   (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (Mor.fst ×ₘ Mor.id) ⟫
                    Protop.Proof.pairCong
                      (Protop.Proof.ass Mor.fst Mor.fst (Mor.fst ×ₘ Mor.id) ⟫
                       Proof.compCongR Mor.fst (Proof.fstProdMap Mor.fst Mor.id) ⟫
                       Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
                      (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
         let hPkInst := forallElim (entailsCong (Protop.Proof.refl C0) eqIh hIh1) k
         let eqInstK : ((((Mor.snd : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (q ∘ Mor.fst)) ⇒ₜ
             (P ∘ Mor.pair ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.snd)) ∘ Mor.pair Mor.id k) ≅
             ((k <ₙ q) ⇒ₜ (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) k)) :=
           impSubst (Mor.pair Mor.id k) _ _ ⟫
           impCong
             (natLtSubst (Mor.pair Mor.id k) Mor.snd (q ∘ Mor.fst) ⟫
              natLtCong (Protop.Proof.pair2 Mor.id k)
                (Protop.Proof.ass q Mor.fst (Mor.pair Mor.id k) ⟫
                 Proof.compCongR q (Protop.Proof.pair1 Mor.id k) ⟫
                 Protop.Proof.rightId q))
             (Protop.Proof.ass P (Mor.pair ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.snd) (Mor.pair Mor.id k) ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.pair Mor.id k) ⟫
                 Protop.Proof.pairCong
                   (Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst (Mor.pair Mor.id k) ⟫
                    Proof.compCongR (Mor.fst ∘ Mor.fst) (Protop.Proof.pair1 Mor.id k) ⟫
                    Protop.Proof.rightId (Mor.fst ∘ Mor.fst))
                   (Protop.Proof.pair2 Mor.id k)))
         let hPk : C0 ⊢ₜ (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) k) :=
           impElim (entailsCong (Protop.Proof.refl C0) eqInstK hPkInst) hkLtQ
         let eqPk : (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) k) ≅
             forallₜ (((natZeroT <ₙ (k ∘ Mor.fst)) ∧ₜ
               ((natNumT 2 *ₙ ((k ∘ Mor.fst) *ₙ (k ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
               (natNumT 1 =ₜ natZeroT)) :=
           forallSubst (Mor.pair (Mor.fst ∘ Mor.fst) k) _ ⟫
           forallCong
             (impSubst (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) _ _ ⟫
              impCong
                (andSubst (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) _ _ ⟫
                 andCong
                   (natLtSubst (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) natZeroT (Mor.snd ∘ Mor.fst) ⟫
                    natLtCong (natZeroSubst _)
                      (Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) ⟫
                       Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair (Mor.fst ∘ Mor.fst) k) Mor.id) ⟫
                       Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.fst ∘ Mor.fst) k) Mor.fst) ⟫
                       Proof.compCongL (Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) k) Mor.fst))
                   (eqSubstMap (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) _ _ ⟫
                    eqCongTerm
                      (binComp mul (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) (natNumT 2) ((Mor.snd ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) ⟫
                       binCong mul (natNumSubst 2 _)
                         (binComp mul _ (Mor.snd ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
                          binCong mul
                            (Protop.Proof.ass Mor.snd Mor.fst _ ⟫
                             Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair (Mor.fst ∘ Mor.fst) k) Mor.id) ⟫
                             Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.fst ∘ Mor.fst) k) Mor.fst) ⟫
                             Proof.compCongL (Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) k) Mor.fst)
                            (Protop.Proof.ass Mor.snd Mor.fst _ ⟫
                             Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair (Mor.fst ∘ Mor.fst) k) Mor.id) ⟫
                             Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.fst ∘ Mor.fst) k) Mor.fst) ⟫
                             Proof.compCongL (Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) k) Mor.fst)))
                      (binComp mul _ Mor.snd Mor.snd ⟫
                       binCong mul (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                         (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
                (eqSubstMap (Mor.pair (Mor.fst ∘ Mor.fst) k ×ₘ Mor.id) (natNumT 1) natZeroT ⟫
                 eqCongTerm (natNumSubst 1 _) (natZeroSubst _)))
         let hFinalInst := forallElim (entailsCong (Protop.Proof.refl C0) eqPk hPk) q
         let eqFinal : ((((natZeroT <ₙ (k ∘ Mor.fst)) ∧ₜ
               ((natNumT 2 *ₙ ((k ∘ Mor.fst) *ₙ (k ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
               (natNumT 1 =ₜ natZeroT)) ∘ Mor.pair Mor.id q) ≅
             (((natZeroT <ₙ k) ∧ₜ ((two *ₙ (k *ₙ k)) =ₜ (q *ₙ q))) ⇒ₜ (natNumT 1 =ₜ natZeroT)) :=
           impSubst (Mor.pair Mor.id q) _ _ ⟫
           impCong
             (andSubst (Mor.pair Mor.id q) _ _ ⟫
              andCong
                (natLtSubst (Mor.pair Mor.id q) natZeroT (k ∘ Mor.fst) ⟫
                 natLtCong (natZeroSubst _)
                   (Protop.Proof.ass k Mor.fst (Mor.pair Mor.id q) ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId k))
                (eqSubstMap (Mor.pair Mor.id q) _ _ ⟫
                 eqCongTerm
                   (binComp mul (Mor.pair Mor.id q) (natNumT 2) ((k ∘ Mor.fst) *ₙ (k ∘ Mor.fst)) ⟫
                    binCong mul (natNumSubst 2 _)
                      (binComp mul _ (k ∘ Mor.fst) (k ∘ Mor.fst) ⟫
                       binCong mul
                         (Protop.Proof.ass k Mor.fst (Mor.pair Mor.id q) ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId k)
                         (Protop.Proof.ass k Mor.fst (Mor.pair Mor.id q) ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId k)))
                   (binComp mul _ Mor.snd Mor.snd ⟫
                    binCong mul (Protop.Proof.pair2 Mor.id q) (Protop.Proof.pair2 Mor.id q))))
             (eqSubstMap (Mor.pair Mor.id q) (natNumT 1) natZeroT ⟫
              eqCongTerm (natNumSubst 1 _) (natZeroSubst _))
         impElim (entailsCong (Protop.Proof.refl C0) eqFinal hFinalInst) (andIntro hkPos (eqSymm hq2)))
        (let C1 := (C ∘ Mor.fst) ∧ₜ ((r ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let r0 : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let p1 := p ∘ Mor.fst
         let q1 := q ∘ Mor.fst
         let k1 := k ∘ Mor.fst
         let two1 := two ∘ Mor.fst
         let r1 := r ∘ Mor.fst
         let hr1Lt : C1 ⊢ₜ (r1 <ₙ two1) :=
           entailsCong (Protop.Proof.refl C1) (natLtSubst Mor.fst r two)
             (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hrLt))
         let hr0LeZ : C1 ⊢ₜ (r0 ≤ₙ natZeroT) :=
           let hsucLt : C1 ⊢ₜ (natSucT r0 <ₙ natSucT (natNumT 1)) :=
             eqTrans (eqBinCong monus (eqCong Mor.suc (eqSymm (andElim2 _ _)))
               (eqSymm (entailsOfValid C1 (eqOfProof (natNumSubst 2 Mor.fst ⟫ natNumTwo_cong))))) hr1Lt
           eqTrans
             (entailsOfValid C1 (eqOfProof
               (Protop.Proof.sym (monusSucSuc_cong r0 natZeroT) ⟫
                binCong monus (Protop.Proof.refl (natSucT r0)) (Protop.Proof.sym natNumOne_cong) ⟫
                Protop.Proof.sym (monusSucSuc_cong (natSucT r0) (natNumT 1)))))
             hsucLt
         let hr0EqZ : C1 ⊢ₜ (r0 =ₜ natZeroT) := natLeAntisym hr0LeZ (natZeroLe C1 r0)
         let hr1One : C1 ⊢ₜ (r1 =ₜ natNumT 1) :=
           eqTrans (andElim2 _ _)
             (eqTrans (eqCong Mor.suc hr0EqZ) (entailsOfValid C1 (eqOfProof (Protop.Proof.sym natNumOne_cong))))
         let hpEq1 : C1 ⊢ₜ (p1 =ₜ ((k1 *ₙ two1) +ₙ natNumT 1)) :=
           let hpSub : C1 ⊢ₜ (p1 =ₜ ((k1 *ₙ two1) +ₙ r1)) :=
             entailsCong (Protop.Proof.refl C1)
               (eqSubstMap Mor.fst p ((k *ₙ two) +ₙ r) ⟫
                eqCongTerm (Protop.Proof.refl p1)
                  (binComp add Mor.fst (k *ₙ two) r ⟫
                   binCong add (binComp mul Mor.fst k two) (Protop.Proof.refl r1)))
               (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hpDiv))
           eqTrans hpSub (eqBinCong add (eqReflEntails C1 (k1 *ₙ two1)) hr1One)
         let hSqEq1 : C1 ⊢ₜ ((two1 *ₙ (q1 *ₙ q1)) =ₜ (p1 *ₙ p1)) :=
           entailsCong (Protop.Proof.refl C1)
             (eqSubstMap Mor.fst (two *ₙ (q *ₙ q)) (p *ₙ p) ⟫
              eqCongTerm (binComp mul Mor.fst two (q *ₙ q) ⟫ binCong mul (Protop.Proof.refl two1) (binComp mul Mor.fst q q))
                (binComp mul Mor.fst p p))
             (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hEq))
         let hTwo1S : two1 ≅ natSucT (natSucT natZeroT) :=
           natNumSubst 2 Mor.fst ⟫ natNumTwoSucSuc_cong
         let hDivEq : C1 ⊢ₜ ((((q1 *ₙ q1) *ₙ two1) +ₙ natZeroT) =ₜ ((((natNumT 2 *ₙ (k1 *ₙ k1)) +ₙ (natNumT 2 *ₙ k1)) *ₙ two1) +ₙ natNumT 1)) :=
           eqTrans (entailsOfValid C1 (eqOfProof (natPoly2 q1 two1
             (.add (.mul (.mul (.atom 0) (.atom 0)) (.atom 1)) (.lit 0))
             (.mul (.atom 1) (.mul (.atom 0) (.atom 0))))))
             (eqTrans hSqEq1
               (eqTrans (eqBinCong mul hpEq1 hpEq1)
                 (entailsOfValid C1 (eqOfProof
                   (binCong mul
                     (binCong add (binCong mul (Proof.refl k1) hTwo1S) natNumOne_cong)
                     (binCong add (binCong mul (Proof.refl k1) hTwo1S) natNumOne_cong) ⟫
                    natPoly1 k1
                      (.mul (.add (.mul (.atom 0) (.suc (.suc (.lit 0)))) (.suc (.lit 0)))
                            (.add (.mul (.atom 0) (.suc (.suc (.lit 0)))) (.suc (.lit 0))))
                      (.add (.mul (.add (.mul (.suc (.suc (.lit 0))) (.mul (.atom 0) (.atom 0)))
                                        (.mul (.suc (.suc (.lit 0))) (.atom 0)))
                                  (.suc (.suc (.lit 0))))
                            (.suc (.lit 0))) ⟫
                    binCong add
                      (binCong mul
                        (binCong add
                          (binCong mul (Protop.Proof.sym natNumTwoSucSuc_cong) (Proof.refl _))
                          (binCong mul (Protop.Proof.sym natNumTwoSucSuc_cong) (Proof.refl _)))
                        (Protop.Proof.sym hTwo1S))
                      (Protop.Proof.sym natNumOne_cong))))))
         let hRem0 : C1 ⊢ₜ (natZeroT <ₙ two1) :=
           eqTrans (eqBinCong monus (eqReflEntails C1 (natSucT natZeroT))
             (entailsOfValid C1 (eqOfProof (natNumSubst 2 Mor.fst ⟫ natNumTwo_cong))))
             (natZeroLtSuc C1 (natNumT 1))
         let hRem1 : C1 ⊢ₜ (natNumT 1 <ₙ two1) :=
           eqTrans (eqBinCong monus (eqCong Mor.suc (entailsOfValid C1 (eqOfProof natNumOne_cong)))
             (entailsOfValid C1 (eqOfProof (natNumSubst 2 Mor.fst ⟫ natNumTwoSucSuc_cong))))
             (entailsOfValid C1 (eqOfProof (monusSucSuc_cong (natSucT natZeroT) (natSucT natZeroT) ⟫ monusSelf_cong (natSucT natZeroT))))
         let hZEqO : C1 ⊢ₜ (natZeroT =ₜ natNumT 1) := andElim2Ctx (divModUnique hDivEq hRem0 hRem1)
         entailsCong (Protop.Proof.refl C1)
           (Protop.Proof.sym (eqSubstMap Mor.fst (natNumT 1) natZeroT ⟫ eqCongTerm (natNumSubst 1 Mor.fst) (natZeroSubst Mor.fst)))
           (eqSymm hZEqO))
    forallIntro (impIntro hContra)
  natStrongInd P hStep

private theorem twoMulSqNeSqUniv_isPure : twoMulSqNeSqUniv.isPure = Bool.true := by
  have _ := @natStrongInd_isPure
  have _ := @natDivModSpec_isPure
  have _ := @divModUnique_isPure
  have _ := @ltOfSqLt_isPure
  have _ := @natNumTwoSucSuc_cong_isPure
  have _ := natDiv_isPure
  have _ := natMod_isPure
  prove_pure

def twoMulSqNeSq {Γ : Ob} (θ : Pred Γ) (p q : Γ ⟶ Ob.nat)
    (hq : θ ⊢ₜ (natZeroT <ₙ q)) :
    θ ⊢ₜ ¬ₜ ((natNumT 2 *ₙ (q *ₙ q)) =ₜ (p *ₙ p)) :=
  let sub1 : Valid (forallₜ (((natZeroT <ₙ (q ∘ Mor.fst)) ∧ₜ
      ((natNumT 2 *ₙ ((q ∘ Mor.fst) *ₙ (q ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
      (natNumT 1 =ₜ natZeroT))) :=
    let eqSub :
        ((forallₜ (((natZeroT <ₙ (Mor.snd ∘ Mor.fst)) ∧ₜ
          ((natNumT 2 *ₙ ((Mor.snd ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
          (natNumT 1 =ₜ natZeroT))) ∘ Mor.pair (Mor.bang Γ) q) ≅
        forallₜ (((natZeroT <ₙ (q ∘ Mor.fst)) ∧ₜ
          ((natNumT 2 *ₙ ((q ∘ Mor.fst) *ₙ (q ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
          (natNumT 1 =ₜ natZeroT)) :=
      forallSubst (Mor.pair (Mor.bang Γ) q) _ ⟫
      forallCong
        (impSubst (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) _ _ ⟫
         impCong
           (andSubst (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) _ _ ⟫
            andCong
              (natLtSubst (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) natZeroT (Mor.snd ∘ Mor.fst) ⟫
               natLtCong (natZeroSubst _)
                 (Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) ⟫
                  Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair (Mor.bang Γ) q) Mor.id) ⟫
                  Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.bang Γ) q) Mor.fst) ⟫
                  Proof.compCongL (Protop.Proof.pair2 (Mor.bang Γ) q) Mor.fst))
              (eqSubstMap (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) _ _ ⟫
               eqCongTerm
                 (binComp mul (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) (natNumT 2) ((Mor.snd ∘ Mor.fst) *ₙ (Mor.snd ∘ Mor.fst)) ⟫
                  binCong mul (natNumSubst 2 _)
                    (binComp mul _ (Mor.snd ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
                     binCong mul
                       (Protop.Proof.ass Mor.snd Mor.fst _ ⟫
                        Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair (Mor.bang Γ) q) Mor.id) ⟫
                        Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.bang Γ) q) Mor.fst) ⟫
                        Proof.compCongL (Protop.Proof.pair2 (Mor.bang Γ) q) Mor.fst)
                       (Protop.Proof.ass Mor.snd Mor.fst _ ⟫
                        Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair (Mor.bang Γ) q) Mor.id) ⟫
                        Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.bang Γ) q) Mor.fst) ⟫
                        Proof.compCongL (Protop.Proof.pair2 (Mor.bang Γ) q) Mor.fst)))
                 (binComp mul _ Mor.snd Mor.snd ⟫
                  binCong mul (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                    (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
           (eqSubstMap (Mor.pair (Mor.bang Γ) q ×ₘ Mor.id) (natNumT 1) natZeroT ⟫
            eqCongTerm (natNumSubst 1 _) (natZeroSubst _)))
    validCong eqSub (validSubst (Mor.pair (Mor.bang Γ) q) twoMulSqNeSqUniv)
  let inst := forallElimValid sub1 p
  let eqInst :
      ((((natZeroT <ₙ (q ∘ Mor.fst)) ∧ₜ
        ((natNumT 2 *ₙ ((q ∘ Mor.fst) *ₙ (q ∘ Mor.fst))) =ₜ (Mor.snd *ₙ Mor.snd))) ⇒ₜ
        (natNumT 1 =ₜ natZeroT)) ∘ Mor.pair Mor.id p) ≅
      (((natZeroT <ₙ q) ∧ₜ ((natNumT 2 *ₙ (q *ₙ q)) =ₜ (p *ₙ p))) ⇒ₜ (natNumT 1 =ₜ natZeroT)) :=
    impSubst (Mor.pair Mor.id p) _ _ ⟫
    impCong
      (andSubst (Mor.pair Mor.id p) _ _ ⟫
       andCong
         (natLtSubst (Mor.pair Mor.id p) natZeroT (q ∘ Mor.fst) ⟫
          natLtCong (natZeroSubst _)
            (Protop.Proof.ass q Mor.fst (Mor.pair Mor.id p) ⟫ Proof.compCongR q (Protop.Proof.pair1 Mor.id p) ⟫ Protop.Proof.rightId q))
         (eqSubstMap (Mor.pair Mor.id p) _ _ ⟫
          eqCongTerm
            (binComp mul (Mor.pair Mor.id p) (natNumT 2) ((q ∘ Mor.fst) *ₙ (q ∘ Mor.fst)) ⟫
             binCong mul (natNumSubst 2 _)
               (binComp mul _ (q ∘ Mor.fst) (q ∘ Mor.fst) ⟫
                binCong mul
                  (Protop.Proof.ass q Mor.fst (Mor.pair Mor.id p) ⟫ Proof.compCongR q (Protop.Proof.pair1 Mor.id p) ⟫ Protop.Proof.rightId q)
                  (Protop.Proof.ass q Mor.fst (Mor.pair Mor.id p) ⟫ Proof.compCongR q (Protop.Proof.pair1 Mor.id p) ⟫ Protop.Proof.rightId q)))
            (binComp mul _ Mor.snd Mor.snd ⟫ binCong mul (Protop.Proof.pair2 Mor.id p) (Protop.Proof.pair2 Mor.id p))))
      (eqSubstMap (Mor.pair Mor.id p) (natNumT 1) natZeroT ⟫
       eqCongTerm (natNumSubst 1 _) (natZeroSubst _))
  let hImp : Valid (((natZeroT <ₙ q) ∧ₜ ((natNumT 2 *ₙ (q *ₙ q)) =ₜ (p *ₙ p))) ⇒ₜ (natNumT 1 =ₜ natZeroT)) :=
    validCong eqInst inst
  notIntro
    (sucNeZero
      (eqTrans (entailsOfValid _ (eqOfProof (Protop.Proof.sym natNumOne_cong)))
        (impElim (entailsOfValid (θ ∧ₜ ((natNumT 2 *ₙ (q *ₙ q)) =ₜ (p *ₙ p))) hImp)
          (andIntro (entailsTrans (andElim1 _ _) hq) (andElim2 _ _)))))

theorem twoMulSqNeSq_isPure {Γ : Ob} {θ : Pred Γ} {p q : Γ ⟶ Ob.nat}
    {hq : θ ⊢ₜ (natZeroT <ₙ q)} (hhq : hq.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (twoMulSqNeSq θ p q hq).isPure = Bool.true := by
  have _ := twoMulSqNeSqUniv_isPure
  prove_pure

end Protop.Analysis
