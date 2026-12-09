import Protop.Purity
import Protop.Combinators
import Protop.Internal.Core
import Protop.Internal.Logic

set_option relaxedAutoImplicit false

namespace Protop.AC

open Protop
open Protop.Internal

-- ============================================================
-- 1. Countable Choice (AC_ℕ) Primitive Wrappers
-- ============================================================

def secLhs {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat)) :
    (E ^ₜ Ob.nat) ⟶ ((Γ ×ₜ Ob.nat) ^ₜ Ob.nat) :=
  Mor.curry (p ∘ Mor.eval)

def secRhs (Γ : Ob) : Γ ⟶ ((Γ ×ₜ Ob.nat) ^ₜ Ob.nat) :=
  Mor.curry (Mor.id (X := Γ ×ₜ Ob.nat))

def secOb {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat)) : Ob :=
  Ob.fib (secLhs p) (secRhs Γ)

def secProj {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat)) : secOb p ⟶ Γ :=
  Mor.pi2 (secLhs p) (secRhs Γ)

def secFun {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat)) : secOb p ⟶ (E ^ₜ Ob.nat) :=
  Mor.pi1 (secLhs p) (secRhs Γ)

def secComm {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat)) :
    (secLhs p ∘ secFun p) ≅ (secRhs Γ ∘ secProj p) :=
  Protop.Proof.pi1Pi2 (secLhs p) (secRhs Γ)

def Proof.acNat {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat))
    (hSurj : Valid (Mor.im p)) : Valid (Mor.im (secProj p)) :=
  { rawT   := Thunk.mk fun () => .acNat E.raw Γ.raw p.raw hSurj.raw
    wf     := WfProof.acNat p.wf hSurj.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () =>
      VM.compileProofAcNatStep E.kind Γ.perOpsT p.shapeT p.exprT hSurj.exprT
    hExprT := by
      change (VM.compileProofAcNatStep E.kind Γ.perOpsT p.shapeT p.exprT hSurj.exprT).stripThunks = _
      rw [E.hKind]
      exact VM.compileProofAcNatStep_eq true E.raw Γ.raw p.raw hSurj.raw
        Γ.hPerOps p.hShape p.hExprT hSurj.hExprT
    exprF  := Thunk.mk fun () =>
      VM.compileProofAcNatStep E.kind Γ.perOpsT p.shapeT p.exprT hSurj.exprT
    hExprF := by
      change (VM.compileProofAcNatStep E.kind Γ.perOpsT p.shapeT p.exprT hSurj.exprT).stripThunks = _
      rw [E.hKind]
      exact VM.compileProofAcNatStep_eq false E.raw Γ.raw p.raw hSurj.raw
        Γ.hPerOps p.hShape p.hExprT hSurj.hExprT }

def imElimValid {E B : Ob} {p : E ⟶ B} {ψ : Pred B}
    (hSurj : Valid (Mor.im p)) (hBody : Valid (ψ ∘ p)) : Valid ψ :=
  validOfEntails hSurj (Protop.Proof.imElim p ψ hBody)

-- ============================================================
-- 2. Internal Countable Choice (AC_ℕ) Logic Principle
-- ============================================================

def acNatBody {Γ Y : Ob} (R : Pred ((Γ ×ₜ Ob.nat) ×ₜ Y)) :
    Pred (Γ ×ₜ (Y ^ₜ Ob.nat)) :=
  forallₜ (Γ := Γ ×ₜ (Y ^ₜ Ob.nat)) (X := Ob.nat)
    (R ∘ Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)
      (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))

def acNatLogicValid {Γ Y : Ob} (R : Pred ((Γ ×ₜ Ob.nat) ×ₜ Y))
    (hTot : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (existsₜ (X := Y) R))) :
    Valid (existsₜ (X := Y ^ₜ Ob.nat) (acNatBody R)) :=
  let E := Comp R
  let inc : E ⟶ ((Γ ×ₜ Ob.nat) ×ₜ Y) := compInc R
  let p : E ⟶ (Γ ×ₜ Ob.nat) := Mor.fst ∘ inc
  let hEx : Valid (existsₜ (Γ := Γ ×ₜ Ob.nat) (X := Y) R) :=
    let h1 : Valid (forallₜ (X := Ob.nat) (existsₜ (X := Y) R) ∘ Mor.fst (Y := Ob.nat)) :=
      validSubst Mor.fst hTot
    let h2 : Valid (forallₜ (Γ := Γ ×ₜ Ob.nat) (X := Ob.nat)
        (existsₜ (X := Y) R ∘ (Mor.fst (Y := Ob.nat) ×ₘ Mor.id))) :=
      validCong (forallSubst Mor.fst (existsₜ R)) h1
    let hEl := forallElimValid h2 (Mor.snd (X := Γ) (Y := Ob.nat))
    let eqId : (((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id) ∘
        Mor.pair Mor.id (Mor.snd (X := Γ) (Y := Ob.nat))) : (Γ ×ₜ Ob.nat) ⟶ (Γ ×ₜ Ob.nat)) ≅ Mor.id :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫
      Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫
      Proof.pairEta
    validCong
      (Protop.Proof.ass (existsₜ R) (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
       Proof.compCongR (existsₜ R) eqId ⟫
       Protop.Proof.rightId (existsₜ R))
      hEl
  let hAc : Valid (Mor.im (secProj p)) := Proof.acNat p hEx
  let S := secOb p
  let q : S ⟶ Γ := secProj p
  let u : S ⟶ (E ^ₜ Ob.nat) := secFun p
  let eEval : (S ×ₜ Ob.nat) ⟶ E := Mor.eval ∘ Mor.pair (u ∘ Mor.fst) Mor.snd
  let gBody : (S ×ₜ Ob.nat) ⟶ Y := (Mor.snd ∘ inc) ∘ eEval
  let f : S ⟶ (Y ^ₜ Ob.nat) := Mor.curry gBody
  let pEq : (p ∘ eEval) ≅ Mor.pair (q ∘ Mor.fst) Mor.snd :=
    let pBetaL : (Mor.eval ∘ Mor.pair (secLhs p ∘ (u ∘ Mor.fst)) Mor.snd) ≅ (p ∘ eEval) :=
      Protop.Proof.betaExp (p ∘ Mor.eval) (u ∘ Mor.fst) Mor.snd ⟫
      Protop.Proof.ass p Mor.eval (Mor.pair (u ∘ Mor.fst) Mor.snd)
    let pSwap : Mor.pair (secLhs p ∘ (u ∘ Mor.fst)) Mor.snd ≅
        Mor.pair (secRhs Γ ∘ (q ∘ Mor.fst)) Mor.snd :=
      Protop.Proof.pairCong
        (Protop.Proof.sym (Protop.Proof.ass (secLhs p) u Mor.fst) ⟫
         Proof.compCongL (secComm p) Mor.fst ⟫
         Protop.Proof.ass (secRhs Γ) q Mor.fst)
        (Protop.Proof.refl Mor.snd)
    let pBetaR : (Mor.eval ∘ Mor.pair (secRhs Γ ∘ (q ∘ Mor.fst)) Mor.snd) ≅
        Mor.pair (q ∘ Mor.fst) Mor.snd :=
      Protop.Proof.betaExp (Mor.id (X := Γ ×ₜ Ob.nat)) (q ∘ Mor.fst) Mor.snd ⟫
      Protop.Proof.leftId (Mor.pair (q ∘ Mor.fst) Mor.snd)
    Protop.Proof.sym pBetaL ⟫ Proof.compCongR Mor.eval pSwap ⟫ pBetaR
  let evalF : (Mor.eval ∘ Mor.pair (f ∘ Mor.fst) Mor.snd) ≅ gBody :=
    Protop.Proof.betaExp gBody (Mor.fst (Y := Ob.nat)) (Mor.snd (X := S)) ⟫
    Proof.compCongR gBody Proof.pairEta ⟫
    Protop.Proof.rightId gBody
  let hIncPair : (inc ∘ eEval) ≅
      Mor.pair (Mor.pair (q ∘ Mor.fst) Mor.snd) (Mor.eval ∘ Mor.pair (f ∘ Mor.fst) Mor.snd) :=
    Protop.Proof.sym (Protop.Proof.leftId (inc ∘ eEval)) ⟫
    Proof.compCongL (Protop.Proof.sym Proof.pairEta) (inc ∘ eEval) ⟫
    Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ eEval) ⟫
    Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst inc eEval) ⟫ pEq)
      (Protop.Proof.sym (Protop.Proof.ass Mor.snd inc eEval) ⟫ Protop.Proof.sym evalF)
  let hPoint : Valid (R ∘ Mor.pair (Mor.pair (q ∘ Mor.fst) Mor.snd)
      (Mor.eval ∘ Mor.pair (f ∘ Mor.fst) Mor.snd)) :=
    Proof.compCongR R (Protop.Proof.sym hIncPair) ⟫
    Protop.Proof.sym (Protop.Proof.ass R inc eEval) ⟫
    Proof.compCongL (compIncValid R) eEval ⟫
    Protop.Proof.ass Mor.true (Mor.bang E) eEval ⟫
    Proof.compCongR Mor.true (Proof.bangComp eEval)
  let σBody : (S ×ₜ Ob.nat) ⟶ ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) :=
    ((Mor.pair q f) ×ₘ (Mor.id (X := Ob.nat)))
  let eqFst1 : ((Mor.fst ∘ Mor.fst : ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ Γ) ∘ σBody) ≅
      (q ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst σBody ⟫
    Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.pair q f) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair q f) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair1 q f) Mor.fst
  let eqSnd1 : ((Mor.snd ∘ Mor.fst : ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ (Y ^ₜ Ob.nat)) ∘ σBody) ≅
      (f ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst σBody ⟫
    Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair q f) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair q f) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair2 q f) Mor.fst
  let eqSnd2 : (Mor.snd ∘ σBody) ≅ Mor.snd :=
    Proof.sndProdMap (Mor.pair q f) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqBodySubst : ((acNatBody R ∘ Mor.pair q f) : Pred S) ≅
      forallₜ (Γ := S) (X := Ob.nat)
        (R ∘ Mor.pair (Mor.pair (q ∘ Mor.fst) Mor.snd) (Mor.eval ∘ Mor.pair (f ∘ Mor.fst) Mor.snd)) :=
    forallSubst (Mor.pair q f) _ ⟫ forallCong
      (Protop.Proof.ass R _ σBody ⟫ Proof.compCongR R
        (Protop.Proof.pairComp _ _ σBody ⟫ Protop.Proof.pairCong
          (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd σBody ⟫ Protop.Proof.pairCong eqFst1 eqSnd2)
          (Protop.Proof.ass Mor.eval _ σBody ⟫ Proof.compCongR Mor.eval
            (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd σBody ⟫ Protop.Proof.pairCong eqSnd1 eqSnd2))))
  let hChoice : Valid (acNatBody R ∘ Mor.pair q f) :=
    validCong (Protop.Proof.sym eqBodySubst) (forallIntroValid hPoint)
  let hExSec : Valid (existsₜ (X := Y ^ₜ Ob.nat) (acNatBody R) ∘ q) :=
    existsIntroValidAt q f hChoice
  imElimValid hAc hExSec

def acNatLogic {Γ Y : Ob} {θ : Pred Γ} (R : Pred ((Γ ×ₜ Ob.nat) ×ₜ Y))
    (hTot : θ ⊢ₜ forallₜ (X := Ob.nat) (existsₜ (X := Y) R)) :
    θ ⊢ₜ existsₜ (X := Y ^ₜ Ob.nat) (acNatBody R) :=
  let i := compInc θ
  let m0 := i ×ₘ (Mor.id (X := Ob.nat))
  let m1 := m0 ×ₘ (Mor.id (X := Y))
  let hTotSub : Valid (forallₜ (Γ := Comp θ) (X := Ob.nat) (existsₜ (X := Y) (R ∘ m1))) :=
    validCong
      (forallSubst i (existsₜ R) ⟫ forallCong (existsSubst m0 R))
      hTot
  let hValid := acNatLogicValid (R ∘ m1) hTotSub
  let mExp := i ×ₘ (Mor.id (X := Y ^ₜ Ob.nat))
  let mBody := mExp ×ₘ (Mor.id (X := Ob.nat))
  let eqFst1 : ((Mor.fst ∘ Mor.fst : ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ Γ) ∘ mBody) ≅
      (i ∘ (Mor.fst ∘ Mor.fst)) :=
    Protop.Proof.ass Mor.fst Mor.fst mBody ⟫
    Proof.compCongR Mor.fst (Proof.fstProdMap mExp Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst mExp Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap i (Mor.id (X := Y ^ₜ Ob.nat))) Mor.fst ⟫
    Protop.Proof.ass i Mor.fst Mor.fst
  let eqSnd1 : ((Mor.snd ∘ Mor.fst : ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ (Y ^ₜ Ob.nat)) ∘ mBody) ≅
      (Mor.snd ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst mBody ⟫
    Proof.compCongR Mor.snd (Proof.fstProdMap mExp Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd mExp Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap i (Mor.id (X := Y ^ₜ Ob.nat)) ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
  let eqSnd2 : (Mor.snd ∘ mBody) ≅ Mor.snd :=
    Proof.sndProdMap mExp Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqPair1 : (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd ∘ mBody) ≅
      (m0 ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) :=
    Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd mBody ⟫
    Protop.Proof.pairCong eqFst1 eqSnd2 ⟫
    Protop.Proof.sym (Proof.prodMapPair i Mor.id (Mor.fst ∘ Mor.fst) Mor.snd ⟫
      Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.leftId Mor.snd))
  let eqPair2 : ((Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ mBody) ≅
      (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) :=
    Protop.Proof.ass Mor.eval _ mBody ⟫ Proof.compCongR Mor.eval
      (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd mBody ⟫ Protop.Proof.pairCong eqSnd1 eqSnd2)
  let uC : ((Comp θ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ (Comp θ ×ₜ Ob.nat) :=
    Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd
  let vC : ((Comp θ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ Y :=
    Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd
  let uΓ : ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ (Γ ×ₜ Ob.nat) :=
    Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd
  let vΓ : ((Γ ×ₜ (Y ^ₜ Ob.nat)) ×ₜ Ob.nat) ⟶ Y :=
    Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd
  let eqFull : existsₜ (X := Y ^ₜ Ob.nat) (acNatBody (R ∘ m1)) ≅
      (existsₜ (X := Y ^ₜ Ob.nat) (acNatBody R) ∘ i) :=
    existsCong (forallCong
      (Protop.Proof.ass R m1 (Mor.pair uC vC) ⟫ Proof.compCongR R
        (Proof.prodMapPair m0 (Mor.id (X := Y)) uC vC ⟫
         Protop.Proof.pairCong (Protop.Proof.sym eqPair1) (Protop.Proof.leftId vC ⟫ Protop.Proof.sym eqPair2) ⟫
         Protop.Proof.sym (Protop.Proof.pairComp uΓ vΓ mBody)) ⟫
       Protop.Proof.sym (Protop.Proof.ass R (Mor.pair uΓ vΓ) mBody))) ⟫
    Protop.Proof.sym (existsSubst i (acNatBody R) ⟫ existsCong (forallSubst mExp _))
  validCong eqFull hValid

-- ============================================================
-- 3. O(1) Structural Impurity Propagation Library (0 Axioms)
-- ============================================================

private theorem bool_and_left_ac : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right_ac : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem not_true_is_false : ∀ {b : Bool}, (b = true → False) → b = false
  | false, _ => rfl
  | true, h => False.elim (h rfl)

theorem Proof.acNat_not_pure {E Γ : Ob} (p : E ⟶ (Γ ×ₜ Ob.nat)) (hSurj : Valid (Mor.im p)) :
    (Proof.acNat p hSurj).isPure = false :=
  rfl

-- Primitive extractors (zero axioms)

theorem Proof.sym_isPure_elim {X Y : Ob} {f g : X ⟶ Y} {p : f ≅ g}
    (h : (Protop.Proof.sym p).isPure = true) : p.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && f.raw.isPure && g.raw.isPure && p.raw.isPure) = true at h
  exact bool_and_right_ac h

theorem Proof.trans_isPure_elimL {X Y : Ob} {f g k : X ⟶ Y} {p : f ≅ g} {q : g ≅ k}
    (h : (p ⟫ q).isPure = true) : p.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && f.raw.isPure && g.raw.isPure && k.raw.isPure &&
      p.raw.isPure && q.raw.isPure) = true at h
  exact bool_and_right_ac (bool_and_left_ac h)

theorem Proof.trans_isPure_elimR {X Y : Ob} {f g k : X ⟶ Y} {p : f ≅ g} {q : g ≅ k}
    (h : (p ⟫ q).isPure = true) : q.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && f.raw.isPure && g.raw.isPure && k.raw.isPure &&
      p.raw.isPure && q.raw.isPure) = true at h
  exact bool_and_right_ac h

theorem Proof.cong_isPure_elimL {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Y}
    {p : f₁ ≅ f₂} {q : g₁ ≅ g₂} (h : (Protop.Proof.cong p q).isPure = true) : p.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && Z.raw.isPure &&
      f₁.raw.isPure && f₂.raw.isPure && g₁.raw.isPure && g₂.raw.isPure &&
      p.raw.isPure && q.raw.isPure) = true at h
  exact bool_and_right_ac (bool_and_left_ac h)

theorem Proof.cong_isPure_elimR {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Y}
    {p : f₁ ≅ f₂} {q : g₁ ≅ g₂} (h : (Protop.Proof.cong p q).isPure = true) : q.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && Z.raw.isPure &&
      f₁.raw.isPure && f₂.raw.isPure && g₁.raw.isPure && g₂.raw.isPure &&
      p.raw.isPure && q.raw.isPure) = true at h
  exact bool_and_right_ac h

theorem Proof.compCongL_isPure_elim {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {p : f₁ ≅ f₂} {g : X ⟶ Y}
    (h : (Proof.compCongL p g).isPure = true) : p.isPure = true :=
  Proof.cong_isPure_elimL h

theorem Proof.compCongR_isPure_elim {X Y Z : Ob} {f : Y ⟶ Z} {g₁ g₂ : X ⟶ Y} {p : g₁ ≅ g₂}
    (h : (Proof.compCongR f p).isPure = true) : p.isPure = true :=
  Proof.cong_isPure_elimR h

theorem Proof.ass_isPure_elimH {X Y Z U : Ob} {f : Z ⟶ U} {g : Y ⟶ Z} {k : X ⟶ Y}
    (h : (Protop.Proof.ass f g k).isPure = true) : k.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && Z.raw.isPure && U.raw.isPure &&
      f.raw.isPure && g.raw.isPure && k.raw.isPure) = true at h
  exact bool_and_right_ac h

theorem Proof.fibUnique_isPure_elimP1 {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {a b : Z ⟶ Ob.fib f g}
    {p₁ : (Mor.pi1 f g ∘ a) ≅ (Mor.pi1 f g ∘ b)}
    {p₂ : (Mor.pi2 f g ∘ a) ≅ (Mor.pi2 f g ∘ b)}
    (h : (Protop.Proof.fibUnique p₁ p₂).isPure = true) : p₁.isPure = true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && Z.raw.isPure &&
      f.raw.isPure && g.raw.isPure && a.raw.isPure && b.raw.isPure &&
      p₁.raw.isPure && p₂.raw.isPure) = true at h
  exact bool_and_right_ac (bool_and_left_ac h)

theorem Proof.pairCong_isPure_elim1 {Z X Y : Ob} {u₁ u₂ : Z ⟶ X} {v₁ v₂ : Z ⟶ Y}
    {pu : u₁ ≅ u₂} {pv : v₁ ≅ v₂}
    (h : (Protop.Proof.pairCong pu pv).isPure = true) : pu.isPure = true :=
  Proof.trans_isPure_elimL (Proof.trans_isPure_elimR (Proof.fibUnique_isPure_elimP1 h))

theorem Mor.omegaOf_isPure_elimP {X Y Z : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    {g : Z ⟶ Y} {p : (Mor.chi mono ∘ g) ≅ (Mor.true ∘ Mor.bang Z)}
    (h : (Mor.omegaOf mono g p).isPure = true) : p.isPure = true :=
  Mor.fib_p_isPure (Mor.comp_rhs_isPure h)

theorem compLift_isPure_elimU {Δ Γ : Ob} {φ : Pred Γ} {u : Δ ⟶ Γ} {h : Valid (φ ∘ u)}
    (hc : (compLift φ u h).isPure = true) : u.isPure = true :=
  Mor.fib_u_isPure hc

theorem compLift_isPure_elimH {Δ Γ : Ob} {φ : Pred Γ} {u : Δ ⟶ Γ} {h : Valid (φ ∘ u)}
    (hc : (compLift φ u h).isPure = true) : h.isPure = true :=
  Mor.fib_p_isPure hc

-- Logic extractors (zero axioms)

theorem validCong_isPure_elimEq {Γ : Ob} {φ₁ φ₂ : Pred Γ} {eq : φ₁ ≅ φ₂} {h : Valid φ₁}
    (hc : (validCong eq h).isPure = true) : eq.isPure = true :=
  Proof.sym_isPure_elim (Proof.trans_isPure_elimL hc)

theorem validCong_isPure_elimH {Γ : Ob} {φ₁ φ₂ : Pred Γ} {eq : φ₁ ≅ φ₂} {h : Valid φ₁}
    (hc : (validCong eq h).isPure = true) : h.isPure = true :=
  Proof.trans_isPure_elimR hc

theorem validSubst_isPure_elimH {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ : Pred Γ} {h : Valid φ}
    (hs : (validSubst σ h).isPure = true) : h.isPure = true :=
  Proof.compCongL_isPure_elim (Proof.trans_isPure_elimL hs)

theorem validSubst_isPure_elimSigma {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ : Pred Γ} {h : Valid φ}
    (hs : (validSubst σ h).isPure = true) : σ.isPure = true :=
  Proof.ass_isPure_elimH (Proof.trans_isPure_elimL (Proof.trans_isPure_elimR hs))

theorem validOfEntails_isPure_elimPhi {Γ : Ob} {φ ψ : Pred Γ} {hφ : Valid φ} {h : φ ⊢ₜ ψ}
    (hv : (validOfEntails hφ h).isPure = true) : hφ.isPure = true :=
  let h5 := Proof.trans_isPure_elimL (Proof.trans_isPure_elimR (Proof.trans_isPure_elimR
    (Proof.trans_isPure_elimR (Proof.trans_isPure_elimR hv))))
  Proof.trans_isPure_elimR (compLift_isPure_elimH (Proof.ass_isPure_elimH h5))

theorem validOfEntails_isPure_elimH {Γ : Ob} {φ ψ : Pred Γ} {hφ : Valid φ} {h : φ ⊢ₜ ψ}
    (hv : (validOfEntails hφ h).isPure = true) : h.isPure = true :=
  let h4 := Proof.trans_isPure_elimL (Proof.trans_isPure_elimR (Proof.trans_isPure_elimR
    (Proof.trans_isPure_elimR hv)))
  Proof.compCongL_isPure_elim h4

theorem andElim2Valid_isPure_elim {Γ : Ob} {φ ψ : Pred Γ} {h : Valid (φ ∧ₜ ψ)}
    (ha : (andElim2Valid h).isPure = true) : h.isPure = true :=
  let h5 := Proof.trans_isPure_elimL (Proof.trans_isPure_elimR (Proof.trans_isPure_elimR
    (Proof.trans_isPure_elimR (Proof.trans_isPure_elimR ha))))
  compLift_isPure_elimH (Proof.ass_isPure_elimH h5)

theorem proofOfEq_isPure_elim {Γ X : Ob} {t u : Γ ⟶ X} {h : Valid (t =ₜ u)}
    (hp : (proofOfEq h).isPure = true) : h.isPure = true := by
  change (Γ.raw.isPure && X.raw.isPure && (diagMono X).raw.isPure &&
      t.raw.isPure && u.raw.isPure && h.raw.isPure) = true at hp
  exact bool_and_right_ac hp

theorem impElimValid_isPure_elimImp {Γ : Ob} {φ ψ : Pred Γ} {himp : Valid (φ ⇒ₜ ψ)} {hφ : Valid φ}
    (hi : (impElimValid himp hφ).isPure = true) : himp.isPure = true :=
  validCong_isPure_elimH (proofOfEq_isPure_elim (Proof.sym_isPure_elim
    (validCong_isPure_elimEq (andElim2Valid_isPure_elim hi))))

theorem forallOpElimValid_isPure_elimH {Γ X : Ob} {g : Γ ⟶ (Ob.omega ^ₜ X)}
    {h : Valid (forallOp X ∘ g)} {t : Γ ⟶ X}
    (hf : (forallOpElimValid h t).isPure = true) : h.isPure = true :=
  validCong_isPure_elimH (proofOfEq_isPure_elim (Proof.pairCong_isPure_elim1
    (Proof.compCongR_isPure_elim (Proof.trans_isPure_elimL hf))))

theorem forallElimValid_isPure_elimH {Γ X : Ob} {φ : Pred (Γ ×ₜ X)}
    {h : Valid (forallₜ φ)} {t : Γ ⟶ X}
    (hf : (forallElimValid h t).isPure = true) : h.isPure = true :=
  forallOpElimValid_isPure_elimH (validCong_isPure_elimH hf)

theorem existsElimValidAt_isPure_elimEx {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Δ}
    {σ : Δ ⟶ Γ} {hEx : Valid (existsₜ φ ∘ σ)}
    {h : (φ ∘ (σ ×ₘ Mor.id)) ⊢ₜ (ψ ∘ Mor.fst)}
    (he : (existsElimValidAt σ hEx h).isPure = true) : hEx.isPure = true :=
  compLift_isPure_elimH (Mor.pair_snd_isPure (validSubst_isPure_elimSigma
    (validCong_isPure_elimH (impElimValid_isPure_elimImp he))))

theorem existsElimValid_isPure_elimEx {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Γ}
    {hEx : Valid (existsₜ φ)} {h : φ ⊢ₜ (ψ ∘ Mor.fst)}
    (he : (existsElimValid hEx h).isPure = true) : hEx.isPure = true :=
  validOfEntails_isPure_elimPhi he

theorem theSurj_isPure_elimEx {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
    (hs : (theSurj R hEx hUniq).isPure = true) : hEx.isPure = true := by
  dsimp only [theSurj, theSurjOf] at hs
  exact existsElimValid_isPure_elimEx hs

theorem the_isPure_elimEx {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
    (ht : (the R hEx hUniq).isPure = true) : hEx.isPure = true := by
  dsimp only [the, theOf, theSurjOf] at ht
  exact existsElimValid_isPure_elimEx
    (Proof.trans_isPure_elimR (Mor.omegaOf_isPure_elimP (Mor.comp_rhs_isPure ht)))

theorem imElimValid_isPure_elimSurj {E B : Ob} {p : E ⟶ B} {ψ : Pred B}
    {hSurj : Valid (Mor.im p)} {hBody : Valid (ψ ∘ p)}
    (hi : (imElimValid hSurj hBody).isPure = true) : hSurj.isPure = true := by
  dsimp only [imElimValid] at hi
  exact validOfEntails_isPure_elimPhi hi

theorem acNatLogicValid_not_pure {Γ Y : Ob} (R : Pred ((Γ ×ₜ Ob.nat) ×ₜ Y))
    (hTot : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (existsₜ (X := Y) R))) :
    (acNatLogicValid R hTot).isPure = false :=
  not_true_is_false fun h => by
    dsimp only [acNatLogicValid] at h
    have hAc : (Proof.acNat _ _).isPure = true := imElimValid_isPure_elimSurj h
    exact Bool.noConfusion (Eq.symm hAc ▸ Proof.acNat_not_pure _ _)

theorem acNatLogic_not_pure {Γ Y : Ob} {θ : Pred Γ} (R : Pred ((Γ ×ₜ Ob.nat) ×ₜ Y))
    (hTot : θ ⊢ₜ forallₜ (X := Ob.nat) (existsₜ (X := Y) R)) :
    (acNatLogic R hTot).isPure = false :=
  not_true_is_false fun h => by
    dsimp only [acNatLogic] at h
    have hV : (acNatLogicValid _ _).isPure = true := validCong_isPure_elimH h
    exact Bool.noConfusion (Eq.symm hV ▸ acNatLogicValid_not_pure _ _)

end Protop.AC
