import Protop.Internal.Core
import Protop.Internal.Logic
import Protop.Internal.DSL

set_option relaxedAutoImplicit false

namespace Protop.Internal

open Protop
open Protop.Internal.DSL

-- ============================================================
-- 1. Initial Object / Empty Set (∅ₜ)
-- ============================================================

def emptyOb : Ob :=
  Comp (ff (Γ := Ob.top))

scoped notation "∅ₜ" => emptyOb

def emptyFalse : Valid (ff (Γ := emptyOb)) :=
  validCong (ffSubst (compInc (ff (Γ := Ob.top)))) (compIncValid (ff (Γ := Ob.top)))

def absurd (X : Ob) : emptyOb ⟶ X :=
  let R : Pred (emptyOb ×ₜ X) := ff
  let hEx : Valid (existsₜ R) :=
    validOfEntails emptyFalse (ffElim (existsₜ R))
  let hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
               (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
              ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) :=
    entailsTrans (andElim1 _ _)
      (entailsCong (Protop.Proof.sym (ffSubst _)) (Protop.Proof.refl _) (ffElim _))
  the R hEx hUniq

def emptyUnique {X : Ob} (f g : emptyOb ⟶ X) : f ≅ g :=
  proofOfEq (validOfEntails emptyFalse (ffElim (f =ₜ g)))

def emptyInitial {X : Ob} (f : emptyOb ⟶ X) : f ≅ absurd X :=
  emptyUnique f (absurd X)

-- ============================================================
-- 2. Binary Coproducts / Disjoint Sums (X +ₜ Y)
-- ============================================================

def isLeft (X Y : Ob) : Pred ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) :=
  mb[ A : Ob.omega ^ₜ X, B : Ob.omega ^ₜ Y ⊢ ∃ x : X, A = $(singleton X)(x) ∧ B = $(emptySet Y) ]

def isRight (X Y : Ob) : Pred ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) :=
  mb[ A : Ob.omega ^ₜ X, B : Ob.omega ^ₜ Y ⊢ ∃ y : Y, A = $(emptySet X) ∧ B = $(singleton Y)(y) ]

def isCoprod (X Y : Ob) : Pred ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) :=
  isLeft X Y ∨ₜ isRight X Y

def coprodOb (X Y : Ob) : Ob :=
  Comp (isCoprod X Y)

scoped infixr:65 " +ₜ " => coprodOb

def isLeftIntroValid {Γ X Y : Ob} (x : Γ ⟶ X) :
    Valid (isLeft X Y ∘ Mor.pair (singleton X ∘ x) (emptySet Y ∘ Mor.bang Γ)) :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let σ : Γ ⟶ P := Mor.pair (singleton X ∘ x) (emptySet Y ∘ Mor.bang Γ)
  let body : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (singleton X ∘ Mor.snd)) ∧ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ (emptySet Y ∘ Mor.bang (P ×ₜ X)))
  let m : Γ ⟶ (P ×ₜ X) := Mor.pair σ x
  let hA : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ (singleton X ∘ x) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair1 (singleton X ∘ x) (emptySet Y ∘ Mor.bang Γ)
  let hB : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (emptySet Y ∘ Mor.bang Γ) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair2 (singleton X ∘ x) (emptySet Y ∘ Mor.bang Γ)
  let hx : (Mor.snd ∘ m) ≅ x := Protop.Proof.pair2 σ x
  let bodySub : (body ∘ m) ≅
      (((singleton X ∘ x) =ₜ (singleton X ∘ x)) ∧ₜ
       ((emptySet Y ∘ Mor.bang Γ) =ₜ (emptySet Y ∘ Mor.bang Γ))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (singleton X ∘ Mor.snd) ⟫
       eqCongTerm hA (Protop.Proof.ass (singleton X) Mor.snd m ⟫ Proof.compCongR (singleton X) hx))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (emptySet Y ∘ Mor.bang (P ×ₜ X)) ⟫
       eqCongTerm hB
         (Protop.Proof.ass (emptySet Y) (Mor.bang (P ×ₜ X)) m ⟫
          Proof.compCongR (emptySet Y) (Proof.bangComp m)))
  let hValidBody : Valid (body ∘ m) :=
    validCong (Protop.Proof.sym bodySub)
      (andIntroValid (eqRefl (singleton X ∘ x)) (eqRefl (emptySet Y ∘ Mor.bang Γ)))
  existsIntroValidAt σ x hValidBody

def isRightIntroValid {Γ X Y : Ob} (y : Γ ⟶ Y) :
    Valid (isRight X Y ∘ Mor.pair (emptySet X ∘ Mor.bang Γ) (singleton Y ∘ y)) :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let σ : Γ ⟶ P := Mor.pair (emptySet X ∘ Mor.bang Γ) (singleton Y ∘ y)
  let body : Pred (P ×ₜ Y) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) ∧ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ (singleton Y ∘ Mor.snd))
  let m : Γ ⟶ (P ×ₜ Y) := Mor.pair σ y
  let hA : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ (emptySet X ∘ Mor.bang Γ) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 σ y) ⟫
    Protop.Proof.pair1 (emptySet X ∘ Mor.bang Γ) (singleton Y ∘ y)
  let hB : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (singleton Y ∘ y) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 σ y) ⟫
    Protop.Proof.pair2 (emptySet X ∘ Mor.bang Γ) (singleton Y ∘ y)
  let hy : (Mor.snd ∘ m) ≅ y := Protop.Proof.pair2 σ y
  let bodySub : (body ∘ m) ≅
      (((emptySet X ∘ Mor.bang Γ) =ₜ (emptySet X ∘ Mor.bang Γ)) ∧ₜ
       ((singleton Y ∘ y) =ₜ (singleton Y ∘ y))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (emptySet X ∘ Mor.bang (P ×ₜ Y)) ⟫
       eqCongTerm hA
         (Protop.Proof.ass (emptySet X) (Mor.bang (P ×ₜ Y)) m ⟫
          Proof.compCongR (emptySet X) (Proof.bangComp m)))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (singleton Y ∘ Mor.snd) ⟫
       eqCongTerm hB (Protop.Proof.ass (singleton Y) Mor.snd m ⟫ Proof.compCongR (singleton Y) hy))
  let hValidBody : Valid (body ∘ m) :=
    validCong (Protop.Proof.sym bodySub)
      (andIntroValid (eqRefl (emptySet X ∘ Mor.bang Γ)) (eqRefl (singleton Y ∘ y)))
  existsIntroValidAt σ y hValidBody

def inl {X Y : Ob} : X ⟶ (X +ₜ Y) :=
  let σ : X ⟶ ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) :=
    Mor.pair (singleton X) (emptySet Y ∘ Mor.bang X)
  let hL : Valid (isLeft X Y ∘ σ) :=
    validCong
      (Proof.compCongR (isLeft X Y)
        (Protop.Proof.pairCong (Protop.Proof.rightId (singleton X)) (Protop.Proof.refl _)))
      (isLeftIntroValid (Mor.id (X := X)))
  let hC : Valid (isCoprod X Y ∘ σ) :=
    validCong (Protop.Proof.sym (orSubst σ (isLeft X Y) (isRight X Y))) (orIntro1Valid hL)
  compLift (isCoprod X Y) σ hC

def inr {X Y : Ob} : Y ⟶ (X +ₜ Y) :=
  let σ : Y ⟶ ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) :=
    Mor.pair (emptySet X ∘ Mor.bang Y) (singleton Y)
  let hR : Valid (isRight X Y ∘ σ) :=
    validCong
      (Proof.compCongR (isRight X Y)
        (Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.rightId (singleton Y))))
      (isRightIntroValid (Mor.id (X := Y)))
  let hC : Valid (isCoprod X Y ∘ σ) :=
    validCong (Protop.Proof.sym (orSubst σ (isLeft X Y) (isRight X Y))) (orIntro2Valid hR)
  compLift (isCoprod X Y) σ hC

def compIncInl {X Y : Ob} :
    (compInc (isCoprod X Y) ∘ inl (X := X) (Y := Y)) ≅
      Mor.pair (singleton X) (emptySet Y ∘ Mor.bang X) :=
  compLiftComm (isCoprod X Y) _ _

def compIncInr {X Y : Ob} :
    (compInc (isCoprod X Y) ∘ inr (X := X) (Y := Y)) ≅
      Mor.pair (emptySet X ∘ Mor.bang Y) (singleton Y) :=
  compLiftComm (isCoprod X Y) _ _

def inlMono {X Y : Ob} :
    Mor.pi1 (inl (X := X) (Y := Y)) (inl (X := X) (Y := Y)) ≅
      Mor.pi2 (inl (X := X) (Y := Y)) (inl (X := X) (Y := Y)) :=
  let cop := isCoprod X Y
  let inc := compInc cop
  let iL := inl (X := X) (Y := Y)
  let hComp : (Mor.fst ∘ (inc ∘ iL)) ≅ singleton X :=
    Proof.compCongR Mor.fst (compIncInl (X := X) (Y := Y)) ⟫
    Protop.Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X)
  let hMonoFst :
      Mor.pi1 (Mor.fst ∘ (inc ∘ iL)) (Mor.fst ∘ (inc ∘ iL)) ≅
        Mor.pi2 (Mor.fst ∘ (inc ∘ iL)) (Mor.fst ∘ (inc ∘ iL)) :=
    Protop.Proof.monoCong (Protop.Proof.sym hComp) (singletonMono X)
  Proof.monoCancelLeft (Proof.monoCancelLeft hMonoFst)

def inrMono {X Y : Ob} :
    Mor.pi1 (inr (X := X) (Y := Y)) (inr (X := X) (Y := Y)) ≅
      Mor.pi2 (inr (X := X) (Y := Y)) (inr (X := X) (Y := Y)) :=
  let cop := isCoprod X Y
  let inc := compInc cop
  let iR := inr (X := X) (Y := Y)
  let hComp : (Mor.snd ∘ (inc ∘ iR)) ≅ singleton Y :=
    Proof.compCongR Mor.snd (compIncInr (X := X) (Y := Y)) ⟫
    Protop.Proof.pair2 (emptySet X ∘ Mor.bang Y) (singleton Y)
  let hMonoSnd :
      Mor.pi1 (Mor.snd ∘ (inc ∘ iR)) (Mor.snd ∘ (inc ∘ iR)) ≅
        Mor.pi2 (Mor.snd ∘ (inc ∘ iR)) (Mor.snd ∘ (inc ∘ iR)) :=
    Protop.Proof.monoCong (Protop.Proof.sym hComp) (singletonMono Y)
  Proof.monoCancelLeft (Proof.monoCancelLeft hMonoSnd)

def inlNeInr {X Y : Ob} :
    ((inl (X := X) (Y := Y) ∘ Mor.fst) =ₜ (inr (X := X) (Y := Y) ∘ Mor.snd)) ⊢ₜ ff :=
  let cop := isCoprod X Y
  let inc := compInc cop
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let θ := ((iL ∘ Mor.fst) =ₜ (iR ∘ Mor.snd))
  let hFst := eqCong (Mor.fst ∘ inc) (entailsRefl θ)
  let p1 : ((Mor.fst ∘ inc) ∘ (iL ∘ Mor.fst)) ≅ (singleton X ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst inc (iL ∘ Mor.fst) ⟫
    Proof.compCongR Mor.fst
      (Protop.Proof.sym (Protop.Proof.ass inc iL Mor.fst) ⟫
       Proof.compCongL (compIncInl (X := X) (Y := Y)) Mor.fst) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair (singleton X) (emptySet Y ∘ Mor.bang X)) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X)) Mor.fst
  let p2 : ((Mor.fst ∘ inc) ∘ (iR ∘ Mor.snd)) ≅ (emptySet X ∘ Mor.bang (X ×ₜ Y)) :=
    Protop.Proof.ass Mor.fst inc (iR ∘ Mor.snd) ⟫
    Proof.compCongR Mor.fst
      (Protop.Proof.sym (Protop.Proof.ass inc iR Mor.snd) ⟫
       Proof.compCongL (compIncInr (X := X) (Y := Y)) Mor.snd) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair (emptySet X ∘ Mor.bang Y) (singleton Y)) Mor.snd) ⟫
    Proof.compCongL (Protop.Proof.pair1 (emptySet X ∘ Mor.bang Y) (singleton Y)) Mor.snd ⟫
    Protop.Proof.ass (emptySet X) (Mor.bang Y) Mor.snd ⟫
    Proof.compCongR (emptySet X) (Proof.bangComp Mor.snd)
  let hEq : θ ⊢ₜ ((singleton X ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (X ×ₜ Y))) :=
    entailsCong (Protop.Proof.refl θ) (eqCongTerm p1 p2) hFst
  entailsTrans hEq (singletonNeEmpty (Mor.fst : (X ×ₜ Y) ⟶ X))

def eqCancelMono {Γ X Y : Ob} {m : X ⟶ Y} (hm : Mor.pi1 m m ≅ Mor.pi2 m m)
    {θ : Pred Γ} {a b : Γ ⟶ X} (h : θ ⊢ₜ ((m ∘ a) =ₜ (m ∘ b))) :
    θ ⊢ₜ (a =ₜ b) :=
  let i := compInc θ
  let p :=
    Protop.Proof.sym (Protop.Proof.ass m a i) ⟫
    eqElim h ⟫
    Protop.Proof.ass m b i
  validCong (Protop.Proof.sym (eqSubstMap i a b)) (eqOfProof (Protop.Proof.toMonic hm p))

def eqInlNeInr {Γ X Y : Ob} {θ : Pred Γ} {a : Γ ⟶ X} {b : Γ ⟶ Y}
    (h : θ ⊢ₜ ((inl (X := X) (Y := Y) ∘ a) =ₜ (inr ∘ b))) : θ ⊢ₜ ff :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let σ := Mor.pair a b
  let hPull : (((iL ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∘ σ) ≅
      ((iL ∘ a) =ₜ (iR ∘ b)) :=
    eqSubstMap σ (iL ∘ Mor.fst) (iR ∘ Mor.snd) ⟫
    eqCongTerm
      (Protop.Proof.ass iL Mor.fst σ ⟫ Proof.compCongR iL (Protop.Proof.pair1 a b))
      (Protop.Proof.ass iR Mor.snd σ ⟫ Proof.compCongR iR (Protop.Proof.pair2 a b))
  entailsTrans h (entailsCong hPull (ffSubst σ) (entailsSubst σ (inlNeInr (X := X) (Y := Y))))

def isLeftExtract {Γ X Y : Ob} {θ : Pred Γ} (s : Γ ⟶ (X +ₜ Y))
    (hL : θ ⊢ₜ (isLeft X Y ∘ compInc (isCoprod X Y) ∘ s)) :
    θ ⊢ₜ existsₜ (Γ := Γ) (X := X) ((s ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)) :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let body : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (singleton X ∘ Mor.snd)) ∧ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ (emptySet Y ∘ Mor.bang (P ×ₜ X)))
  let σ : Γ ⟶ P := compInc (isCoprod X Y) ∘ s
  let hExSub : θ ⊢ₜ existsₜ (body ∘ (σ ×ₘ Mor.id)) :=
    entailsCong (Protop.Proof.refl θ) (existsSubst σ body) hL
  let eqBody : (body ∘ (σ ×ₘ Mor.id)) ⊢ₜ ((s ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)) :=
    let C := Comp (body ∘ (σ ×ₘ Mor.id))
    let i := compInc (body ∘ (σ ×ₘ Mor.id))
    let hV : Valid (body ∘ ((σ ×ₘ Mor.id) ∘ i)) :=
      Protop.Proof.sym (Protop.Proof.ass body (σ ×ₘ Mor.id) i) ⟫
      compIncValid (body ∘ (σ ×ₘ Mor.id))
    let m := (σ ×ₘ Mor.id (X := X)) ∘ i
    let hV1 : Valid (((Mor.fst ∘ Mor.fst) =ₜ (singleton X ∘ Mor.snd)) ∘ m) :=
      validOfEntails hV (entailsSubst m (andElim1 _ _))
    let hV2 : Valid (((Mor.snd ∘ Mor.fst) =ₜ (emptySet Y ∘ Mor.bang (P ×ₜ X))) ∘ m) :=
      validOfEntails hV (entailsSubst m (andElim2 _ _))
    let hFstEq : (Mor.fst ∘ (σ ∘ (Mor.fst ∘ i))) ≅ (singleton X ∘ (Mor.snd ∘ i)) :=
      Proof.compCongR Mor.fst
        (Protop.Proof.sym (Protop.Proof.ass σ Mor.fst i) ⟫
         Proof.compCongL (Protop.Proof.sym (Proof.fstProdMap σ Mor.id)) i ⟫
         Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) i) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst m) ⟫
      proofOfEq (validCong (eqSubstMap m (Mor.fst ∘ Mor.fst) (singleton X ∘ Mor.snd)) hV1) ⟫
      Protop.Proof.ass (singleton X) Mor.snd m ⟫
      Proof.compCongR (singleton X)
        (Protop.Proof.sym (Protop.Proof.ass Mor.snd (σ ×ₘ Mor.id) i) ⟫
         Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) i)
    let hSndEq : (Mor.snd ∘ (σ ∘ (Mor.fst ∘ i))) ≅ (emptySet Y ∘ Mor.bang C) :=
      Proof.compCongR Mor.snd
        (Protop.Proof.sym (Protop.Proof.ass σ Mor.fst i) ⟫
         Proof.compCongL (Protop.Proof.sym (Proof.fstProdMap σ Mor.id)) i ⟫
         Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) i) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst m) ⟫
      proofOfEq (validCong (eqSubstMap m (Mor.snd ∘ Mor.fst) (emptySet Y ∘ Mor.bang (P ×ₜ X))) hV2) ⟫
      Protop.Proof.ass (emptySet Y) (Mor.bang (P ×ₜ X)) m ⟫
      Proof.compCongR (emptySet Y) (Proof.bangComp m)
    let hIncS : (compInc (isCoprod X Y) ∘ (s ∘ (Mor.fst ∘ i))) ≅
        (compInc (isCoprod X Y) ∘ (inl ∘ (Mor.snd ∘ i))) :=
      Protop.Proof.sym (Protop.Proof.ass (compInc (isCoprod X Y)) s (Mor.fst ∘ i)) ⟫
      Protop.Proof.sym (Protop.Proof.leftId (σ ∘ (Mor.fst ∘ i))) ⟫
      Proof.compCongL (Protop.Proof.sym Proof.pairEta) (σ ∘ (Mor.fst ∘ i)) ⟫
      Protop.Proof.pairComp Mor.fst Mor.snd (σ ∘ (Mor.fst ∘ i)) ⟫
      Protop.Proof.pairCong hFstEq hSndEq ⟫
      Protop.Proof.pairCong
        (Protop.Proof.refl (singleton X ∘ (Mor.snd ∘ i)))
        (Protop.Proof.sym (Protop.Proof.ass (emptySet Y) (Mor.bang X) (Mor.snd ∘ i) ⟫
          Proof.compCongR (emptySet Y) (Proof.bangComp (Mor.snd ∘ i)))) ⟫
      Protop.Proof.sym (Protop.Proof.pairComp (singleton X) (emptySet Y ∘ Mor.bang X) (Mor.snd ∘ i)) ⟫
      Proof.compCongL (Protop.Proof.sym compIncInl) (Mor.snd ∘ i) ⟫
      Protop.Proof.ass (compInc (isCoprod X Y)) inl (Mor.snd ∘ i)
    let hEqMor : ((s ∘ Mor.fst) ∘ i) ≅ ((inl ∘ Mor.snd) ∘ i) :=
      Protop.Proof.ass s Mor.fst i ⟫
      compLiftUnique (isCoprod X Y) hIncS ⟫
      Protop.Proof.sym (Protop.Proof.ass inl Mor.snd i)
    validCong (Protop.Proof.sym (eqSubstMap i (s ∘ Mor.fst) (inl ∘ Mor.snd))) (eqOfProof hEqMor)
  entailsTrans hExSub (existsMono eqBody)

def isRightExtract {Γ X Y : Ob} {θ : Pred Γ} (s : Γ ⟶ (X +ₜ Y))
    (hR : θ ⊢ₜ (isRight X Y ∘ compInc (isCoprod X Y) ∘ s)) :
    θ ⊢ₜ existsₜ (Γ := Γ) (X := Y) ((s ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)) :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let body : Pred (P ×ₜ Y) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) ∧ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ (singleton Y ∘ Mor.snd))
  let σ : Γ ⟶ P := compInc (isCoprod X Y) ∘ s
  let hExSub : θ ⊢ₜ existsₜ (body ∘ (σ ×ₘ Mor.id)) :=
    entailsCong (Protop.Proof.refl θ) (existsSubst σ body) hR
  let eqBody : (body ∘ (σ ×ₘ Mor.id)) ⊢ₜ ((s ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)) :=
    let C := Comp (body ∘ (σ ×ₘ Mor.id))
    let i := compInc (body ∘ (σ ×ₘ Mor.id))
    let hV : Valid (body ∘ ((σ ×ₘ Mor.id) ∘ i)) :=
      Protop.Proof.sym (Protop.Proof.ass body (σ ×ₘ Mor.id) i) ⟫
      compIncValid (body ∘ (σ ×ₘ Mor.id))
    let m := (σ ×ₘ Mor.id (X := Y)) ∘ i
    let hV1 : Valid (((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) ∘ m) :=
      validOfEntails hV (entailsSubst m (andElim1 _ _))
    let hV2 : Valid (((Mor.snd ∘ Mor.fst) =ₜ (singleton Y ∘ Mor.snd)) ∘ m) :=
      validOfEntails hV (entailsSubst m (andElim2 _ _))
    let hFstEq : (Mor.fst ∘ (σ ∘ (Mor.fst ∘ i))) ≅ (emptySet X ∘ Mor.bang C) :=
      Proof.compCongR Mor.fst
        (Protop.Proof.sym (Protop.Proof.ass σ Mor.fst i) ⟫
         Proof.compCongL (Protop.Proof.sym (Proof.fstProdMap σ Mor.id)) i ⟫
         Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) i) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst m) ⟫
      proofOfEq (validCong (eqSubstMap m (Mor.fst ∘ Mor.fst) (emptySet X ∘ Mor.bang (P ×ₜ Y))) hV1) ⟫
      Protop.Proof.ass (emptySet X) (Mor.bang (P ×ₜ Y)) m ⟫
      Proof.compCongR (emptySet X) (Proof.bangComp m)
    let hSndEq : (Mor.snd ∘ (σ ∘ (Mor.fst ∘ i))) ≅ (singleton Y ∘ (Mor.snd ∘ i)) :=
      Proof.compCongR Mor.snd
        (Protop.Proof.sym (Protop.Proof.ass σ Mor.fst i) ⟫
         Proof.compCongL (Protop.Proof.sym (Proof.fstProdMap σ Mor.id)) i ⟫
         Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) i) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst m) ⟫
      proofOfEq (validCong (eqSubstMap m (Mor.snd ∘ Mor.fst) (singleton Y ∘ Mor.snd)) hV2) ⟫
      Protop.Proof.ass (singleton Y) Mor.snd m ⟫
      Proof.compCongR (singleton Y)
        (Protop.Proof.sym (Protop.Proof.ass Mor.snd (σ ×ₘ Mor.id) i) ⟫
         Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) i)
    let hIncS : (compInc (isCoprod X Y) ∘ (s ∘ (Mor.fst ∘ i))) ≅
        (compInc (isCoprod X Y) ∘ (inr ∘ (Mor.snd ∘ i))) :=
      Protop.Proof.sym (Protop.Proof.ass (compInc (isCoprod X Y)) s (Mor.fst ∘ i)) ⟫
      Protop.Proof.sym (Protop.Proof.leftId (σ ∘ (Mor.fst ∘ i))) ⟫
      Proof.compCongL (Protop.Proof.sym Proof.pairEta) (σ ∘ (Mor.fst ∘ i)) ⟫
      Protop.Proof.pairComp Mor.fst Mor.snd (σ ∘ (Mor.fst ∘ i)) ⟫
      Protop.Proof.pairCong hFstEq hSndEq ⟫
      Protop.Proof.pairCong
        (Protop.Proof.sym (Protop.Proof.ass (emptySet X) (Mor.bang Y) (Mor.snd ∘ i) ⟫
          Proof.compCongR (emptySet X) (Proof.bangComp (Mor.snd ∘ i))))
        (Protop.Proof.refl (singleton Y ∘ (Mor.snd ∘ i))) ⟫
      Protop.Proof.sym (Protop.Proof.pairComp (emptySet X ∘ Mor.bang Y) (singleton Y) (Mor.snd ∘ i)) ⟫
      Proof.compCongL (Protop.Proof.sym compIncInr) (Mor.snd ∘ i) ⟫
      Protop.Proof.ass (compInc (isCoprod X Y)) inr (Mor.snd ∘ i)
    let hEqMor : ((s ∘ Mor.fst) ∘ i) ≅ ((inr ∘ Mor.snd) ∘ i) :=
      Protop.Proof.ass s Mor.fst i ⟫
      compLiftUnique (isCoprod X Y) hIncS ⟫
      Protop.Proof.sym (Protop.Proof.ass inr Mor.snd i)
    validCong (Protop.Proof.sym (eqSubstMap i (s ∘ Mor.fst) (inr ∘ Mor.snd))) (eqOfProof hEqMor)
  entailsTrans hExSub (existsMono eqBody)

def coprodInd {X Y : Ob} (ρ : Pred (X +ₜ Y))
    (hL : Valid (ρ ∘ inl)) (hR : Valid (ρ ∘ inr)) : Valid ρ :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let cop := isCoprod X Y
  let inc := compInc cop
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let mono := compIncMono cop
  let hCop : Valid ((isLeft X Y ∘ inc) ∨ₜ (isRight X Y ∘ inc)) :=
    validCong (orSubst inc (isLeft X Y) (isRight X Y)) (compIncValid cop)
  let hLeft : (isLeft X Y ∘ inc) ⊢ₜ ρ :=
    let j := compInc (isLeft X Y ∘ inc)
    let bodyL : Pred (P ×ₜ X) :=
      ((Mor.fst ∘ Mor.fst) =ₜ (singleton X ∘ Mor.snd)) ∧ₜ
      ((Mor.snd ∘ Mor.fst) =ₜ (emptySet Y ∘ Mor.bang (P ×ₜ X)))
    let hExL : Valid (existsₜ bodyL ∘ (inc ∘ j)) :=
      validCong (Protop.Proof.ass (existsₜ bodyL) inc j) (compIncValid (isLeft X Y ∘ inc))
    let step : (bodyL ∘ ((inc ∘ j) ×ₘ Mor.id)) ⊢ₜ ((ρ ∘ j) ∘ Mor.fst) :=
      let k := compInc (bodyL ∘ ((inc ∘ j) ×ₘ Mor.id))
      let u := ((inc ∘ j) ×ₘ Mor.id (X := X)) ∘ k
      let hBValid : Valid (bodyL ∘ u) :=
        Protop.Proof.sym (Protop.Proof.ass bodyL ((inc ∘ j) ×ₘ Mor.id) k) ⟫ compIncValid _
      let hPair : Valid
          ((((Mor.fst ∘ Mor.fst) =ₜ (singleton X ∘ Mor.snd)) ∘ u) ∧ₜ
           (((Mor.snd ∘ Mor.fst) =ₜ (emptySet Y ∘ Mor.bang (P ×ₜ X))) ∘ u)) :=
        validCong (andSubst u _ _) hBValid
      let hEqA := proofOfEq (validCong (eqSubstMap u _ _) (andElim1Valid hPair))
      let hEqB := proofOfEq (validCong (eqSubstMap u _ _) (andElim2Valid hPair))
      let hLhsA : ((Mor.fst ∘ Mor.fst) ∘ u) ≅ (Mor.fst ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) :=
        Protop.Proof.ass Mor.fst Mor.fst u ⟫
        Proof.compCongR Mor.fst
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst ((inc ∘ j) ×ₘ Mor.id) k) ⟫
           Proof.compCongL (Proof.fstProdMap (inc ∘ j) Mor.id) k ⟫
           Protop.Proof.ass (inc ∘ j) Mor.fst k ⟫
           Protop.Proof.ass inc j (Mor.fst ∘ k))
      let hRhsA : ((singleton X ∘ Mor.snd) ∘ u) ≅ (singleton X ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.ass (singleton X) Mor.snd u ⟫
        Proof.compCongR (singleton X)
          (Protop.Proof.sym (Protop.Proof.ass Mor.snd ((inc ∘ j) ×ₘ Mor.id) k) ⟫
           Proof.compCongL (Proof.sndProdMap (inc ∘ j) Mor.id ⟫ Protop.Proof.leftId Mor.snd) k)
      let hA : (Mor.fst ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) ≅ (singleton X ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.sym hLhsA ⟫ hEqA ⟫ hRhsA
      let hLhsB : ((Mor.snd ∘ Mor.fst) ∘ u) ≅ (Mor.snd ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) :=
        Protop.Proof.ass Mor.snd Mor.fst u ⟫
        Proof.compCongR Mor.snd
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst ((inc ∘ j) ×ₘ Mor.id) k) ⟫
           Proof.compCongL (Proof.fstProdMap (inc ∘ j) Mor.id) k ⟫
           Protop.Proof.ass (inc ∘ j) Mor.fst k ⟫
           Protop.Proof.ass inc j (Mor.fst ∘ k))
      let hRhsB : ((emptySet Y ∘ Mor.bang (P ×ₜ X)) ∘ u) ≅ ((emptySet Y ∘ Mor.bang X) ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.ass (emptySet Y) (Mor.bang (P ×ₜ X)) u ⟫
        Proof.compCongR (emptySet Y) (Proof.bangComp u) ⟫
        Proof.compCongR (emptySet Y) (Protop.Proof.sym (Proof.bangComp (Mor.snd ∘ k))) ⟫
        Protop.Proof.sym (Protop.Proof.ass (emptySet Y) (Mor.bang X) (Mor.snd ∘ k))
      let hB : (Mor.snd ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) ≅ ((emptySet Y ∘ Mor.bang X) ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.sym hLhsB ⟫ hEqB ⟫ hRhsB
      let hIncEq : (inc ∘ (j ∘ (Mor.fst ∘ k))) ≅ (inc ∘ (iL ∘ (Mor.snd ∘ k))) :=
        Protop.Proof.sym (Protop.Proof.leftId (inc ∘ (j ∘ (Mor.fst ∘ k)))) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) (inc ∘ (j ∘ (Mor.fst ∘ k))) ⟫
        Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ (j ∘ (Mor.fst ∘ k))) ⟫
        Protop.Proof.pairCong hA hB ⟫
        Protop.Proof.sym (Protop.Proof.pairComp (singleton X) (emptySet Y ∘ Mor.bang X) (Mor.snd ∘ k)) ⟫
        Proof.compCongL (Protop.Proof.sym (compIncInl (X := X) (Y := Y))) (Mor.snd ∘ k) ⟫
        Protop.Proof.ass inc iL (Mor.snd ∘ k)
      let hJ : (j ∘ (Mor.fst ∘ k)) ≅ (iL ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.toMonic mono hIncEq
      Protop.Proof.ass (ρ ∘ j) Mor.fst k ⟫
      Protop.Proof.ass ρ j (Mor.fst ∘ k) ⟫
      Proof.compCongR ρ hJ ⟫
      Protop.Proof.sym (Protop.Proof.ass ρ iL (Mor.snd ∘ k)) ⟫
      Proof.compCongL hL (Mor.snd ∘ k) ⟫
      Protop.Proof.ass Mor.true (Mor.bang X) (Mor.snd ∘ k) ⟫
      Proof.compCongR Mor.true (Proof.bangComp (Mor.snd ∘ k))
    existsElimValidAt (inc ∘ j) hExL step
  let hRight : (isRight X Y ∘ inc) ⊢ₜ ρ :=
    let j := compInc (isRight X Y ∘ inc)
    let bodyR : Pred (P ×ₜ Y) :=
      ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) ∧ₜ
      ((Mor.snd ∘ Mor.fst) =ₜ (singleton Y ∘ Mor.snd))
    let hExR : Valid (existsₜ bodyR ∘ (inc ∘ j)) :=
      validCong (Protop.Proof.ass (existsₜ bodyR) inc j) (compIncValid (isRight X Y ∘ inc))
    let step : (bodyR ∘ ((inc ∘ j) ×ₘ Mor.id)) ⊢ₜ ((ρ ∘ j) ∘ Mor.fst) :=
      let k := compInc (bodyR ∘ ((inc ∘ j) ×ₘ Mor.id))
      let u := ((inc ∘ j) ×ₘ Mor.id (X := Y)) ∘ k
      let hBValid : Valid (bodyR ∘ u) :=
        Protop.Proof.sym (Protop.Proof.ass bodyR ((inc ∘ j) ×ₘ Mor.id) k) ⟫ compIncValid _
      let hPair : Valid
          ((((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) ∘ u) ∧ₜ
           (((Mor.snd ∘ Mor.fst) =ₜ (singleton Y ∘ Mor.snd)) ∘ u)) :=
        validCong (andSubst u _ _) hBValid
      let hEqA := proofOfEq (validCong (eqSubstMap u _ _) (andElim1Valid hPair))
      let hEqB := proofOfEq (validCong (eqSubstMap u _ _) (andElim2Valid hPair))
      let hLhsA : ((Mor.fst ∘ Mor.fst) ∘ u) ≅ (Mor.fst ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) :=
        Protop.Proof.ass Mor.fst Mor.fst u ⟫
        Proof.compCongR Mor.fst
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst ((inc ∘ j) ×ₘ Mor.id) k) ⟫
           Proof.compCongL (Proof.fstProdMap (inc ∘ j) Mor.id) k ⟫
           Protop.Proof.ass (inc ∘ j) Mor.fst k ⟫
           Protop.Proof.ass inc j (Mor.fst ∘ k))
      let hRhsA : ((emptySet X ∘ Mor.bang (P ×ₜ Y)) ∘ u) ≅ ((emptySet X ∘ Mor.bang Y) ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.ass (emptySet X) (Mor.bang (P ×ₜ Y)) u ⟫
        Proof.compCongR (emptySet X) (Proof.bangComp u) ⟫
        Proof.compCongR (emptySet X) (Protop.Proof.sym (Proof.bangComp (Mor.snd ∘ k))) ⟫
        Protop.Proof.sym (Protop.Proof.ass (emptySet X) (Mor.bang Y) (Mor.snd ∘ k))
      let hA : (Mor.fst ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) ≅ ((emptySet X ∘ Mor.bang Y) ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.sym hLhsA ⟫ hEqA ⟫ hRhsA
      let hLhsB : ((Mor.snd ∘ Mor.fst) ∘ u) ≅ (Mor.snd ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) :=
        Protop.Proof.ass Mor.snd Mor.fst u ⟫
        Proof.compCongR Mor.snd
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst ((inc ∘ j) ×ₘ Mor.id) k) ⟫
           Proof.compCongL (Proof.fstProdMap (inc ∘ j) Mor.id) k ⟫
           Protop.Proof.ass (inc ∘ j) Mor.fst k ⟫
           Protop.Proof.ass inc j (Mor.fst ∘ k))
      let hRhsB : ((singleton Y ∘ Mor.snd) ∘ u) ≅ (singleton Y ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.ass (singleton Y) Mor.snd u ⟫
        Proof.compCongR (singleton Y)
          (Protop.Proof.sym (Protop.Proof.ass Mor.snd ((inc ∘ j) ×ₘ Mor.id) k) ⟫
           Proof.compCongL (Proof.sndProdMap (inc ∘ j) Mor.id ⟫ Protop.Proof.leftId Mor.snd) k)
      let hB : (Mor.snd ∘ (inc ∘ (j ∘ (Mor.fst ∘ k)))) ≅ (singleton Y ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.sym hLhsB ⟫ hEqB ⟫ hRhsB
      let hIncEq : (inc ∘ (j ∘ (Mor.fst ∘ k))) ≅ (inc ∘ (iR ∘ (Mor.snd ∘ k))) :=
        Protop.Proof.sym (Protop.Proof.leftId (inc ∘ (j ∘ (Mor.fst ∘ k)))) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) (inc ∘ (j ∘ (Mor.fst ∘ k))) ⟫
        Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ (j ∘ (Mor.fst ∘ k))) ⟫
        Protop.Proof.pairCong hA hB ⟫
        Protop.Proof.sym (Protop.Proof.pairComp (emptySet X ∘ Mor.bang Y) (singleton Y) (Mor.snd ∘ k)) ⟫
        Proof.compCongL (Protop.Proof.sym (compIncInr (X := X) (Y := Y))) (Mor.snd ∘ k) ⟫
        Protop.Proof.ass inc iR (Mor.snd ∘ k)
      let hJ : (j ∘ (Mor.fst ∘ k)) ≅ (iR ∘ (Mor.snd ∘ k)) :=
        Protop.Proof.toMonic mono hIncEq
      Protop.Proof.ass (ρ ∘ j) Mor.fst k ⟫
      Protop.Proof.ass ρ j (Mor.fst ∘ k) ⟫
      Proof.compCongR ρ hJ ⟫
      Protop.Proof.sym (Protop.Proof.ass ρ iR (Mor.snd ∘ k)) ⟫
      Proof.compCongL hR (Mor.snd ∘ k) ⟫
      Protop.Proof.ass Mor.true (Mor.bang Y) (Mor.snd ∘ k) ⟫
      Proof.compCongR Mor.true (Proof.bangComp (Mor.snd ∘ k))
    existsElimValidAt (inc ∘ j) hExR step
  orElimValid hCop hLeft hRight

def copairRel {X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) : Pred ((X +ₜ Y) ×ₜ Z) :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  mb[ s : X +ₜ Y, z : Z ⊢ (∃ x : X, s = $(iL)(x) ∧ z = $(f)(x)) ∨ (∃ y : Y, s = $(iR)(y) ∧ z = $(g)(y)) ]

def copairRelInlValid {Γ X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) (x : Γ ⟶ X) :
    Valid (copairRel f g ∘ Mor.pair (inl ∘ x) (f ∘ x)) :=
  let P := (X +ₜ Y) ×ₜ Z
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let σ : Γ ⟶ P := Mor.pair (iL ∘ x) (f ∘ x)
  let bodyL : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
  let bodyR : Pred (P ×ₜ Y) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (g ∘ Mor.snd))
  let m : Γ ⟶ (P ×ₜ X) := Mor.pair σ x
  let hS : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ (iL ∘ x) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair1 (iL ∘ x) (f ∘ x)
  let hZ : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (f ∘ x) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair2 (iL ∘ x) (f ∘ x)
  let hx : (Mor.snd ∘ m) ≅ x := Protop.Proof.pair2 σ x
  let subL : (bodyL ∘ m) ≅
      (((iL ∘ x) =ₜ (iL ∘ x)) ∧ₜ ((f ∘ x) =ₜ (f ∘ x))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (iL ∘ Mor.snd) ⟫
       eqCongTerm hS (Protop.Proof.ass iL Mor.snd m ⟫ Proof.compCongR iL hx))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (f ∘ Mor.snd) ⟫
       eqCongTerm hZ (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f hx))
  let hExL : Valid (existsₜ bodyL ∘ σ) :=
    existsIntroValidAt σ x
      (validCong (Protop.Proof.sym subL) (andIntroValid (eqRefl (iL ∘ x)) (eqRefl (f ∘ x))))
  validCong (Protop.Proof.sym (orSubst σ (existsₜ bodyL) (existsₜ bodyR))) (orIntro1Valid hExL)

def copairRelInrValid {Γ X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) (y : Γ ⟶ Y) :
    Valid (copairRel f g ∘ Mor.pair (inr ∘ y) (g ∘ y)) :=
  let P := (X +ₜ Y) ×ₜ Z
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let σ : Γ ⟶ P := Mor.pair (iR ∘ y) (g ∘ y)
  let bodyL : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
  let bodyR : Pred (P ×ₜ Y) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (g ∘ Mor.snd))
  let m : Γ ⟶ (P ×ₜ Y) := Mor.pair σ y
  let hS : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ (iR ∘ y) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 σ y) ⟫
    Protop.Proof.pair1 (iR ∘ y) (g ∘ y)
  let hZ : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (g ∘ y) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 σ y) ⟫
    Protop.Proof.pair2 (iR ∘ y) (g ∘ y)
  let hy : (Mor.snd ∘ m) ≅ y := Protop.Proof.pair2 σ y
  let subR : (bodyR ∘ m) ≅
      (((iR ∘ y) =ₜ (iR ∘ y)) ∧ₜ ((g ∘ y) =ₜ (g ∘ y))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (iR ∘ Mor.snd) ⟫
       eqCongTerm hS (Protop.Proof.ass iR Mor.snd m ⟫ Proof.compCongR iR hy))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (g ∘ Mor.snd) ⟫
       eqCongTerm hZ (Protop.Proof.ass g Mor.snd m ⟫ Proof.compCongR g hy))
  let hExR : Valid (existsₜ bodyR ∘ σ) :=
    existsIntroValidAt σ y
      (validCong (Protop.Proof.sym subR) (andIntroValid (eqRefl (iR ∘ y)) (eqRefl (g ∘ y))))
  validCong (Protop.Proof.sym (orSubst σ (existsₜ bodyL) (existsₜ bodyR))) (orIntro2Valid hExR)

def copairEx {X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Valid (existsₜ (copairRel f g)) :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let R := copairRel f g
  let hInL : Valid (R ∘ Mor.pair iL f) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId f)))
      (copairRelInlValid f g (Mor.id (X := X)))
  let hInR : Valid (R ∘ Mor.pair iR g) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId g)))
      (copairRelInrValid f g (Mor.id (X := Y)))
  let hL : Valid (existsₜ R ∘ iL) := existsIntroValidAt iL f hInL
  let hR : Valid (existsₜ R ∘ iR) := existsIntroValidAt iR g hInR
  coprodInd (existsₜ R) hL hR

private def copairRelUnpackL {Γ X Y Z : Ob} {θ : Pred Γ} (f : X ⟶ Z)
    (s : Γ ⟶ (X +ₜ Y)) (z : Γ ⟶ Z)
    (h : θ ⊢ₜ (existsₜ (((Mor.fst ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) ∘ Mor.pair s z)) :
    θ ⊢ₜ existsₜ (Γ := Γ) (X := X) (((s ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
  let iL := inl (X := X) (Y := Y)
  let P := (X +ₜ Y) ×ₜ Z
  let σ := Mor.pair s z
  let bodyL : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
  let m := σ ×ₘ Mor.id (X := X)
  let sub : (bodyL ∘ m) ≅
      (((s ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (iL ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 s z) Mor.fst)
         (Protop.Proof.ass iL Mor.snd m ⟫ Proof.compCongR iL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (f ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 s z) Mor.fst)
         (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
  entailsCong (Protop.Proof.refl θ) (existsSubst σ bodyL ⟫ existsCong sub) h

private def copairRelUnpackR {Γ X Y Z : Ob} {θ : Pred Γ} (g : Y ⟶ Z)
    (s : Γ ⟶ (X +ₜ Y)) (z : Γ ⟶ Z)
    (h : θ ⊢ₜ (existsₜ (((Mor.fst ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (g ∘ Mor.snd))) ∘ Mor.pair s z)) :
    θ ⊢ₜ existsₜ (Γ := Γ) (X := Y) (((s ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (g ∘ Mor.snd))) :=
  let iR := inr (X := X) (Y := Y)
  let P := (X +ₜ Y) ×ₜ Z
  let σ := Mor.pair s z
  let bodyR : Pred (P ×ₜ Y) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (g ∘ Mor.snd))
  let m := σ ×ₘ Mor.id (X := Y)
  let sub : (bodyR ∘ m) ≅
      (((s ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (g ∘ Mor.snd))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (iR ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 s z) Mor.fst)
         (Protop.Proof.ass iR Mor.snd m ⟫ Proof.compCongR iR (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (g ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 s z) Mor.fst)
         (Protop.Proof.ass g Mor.snd m ⟫ Proof.compCongR g (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
  entailsCong (Protop.Proof.refl θ) (existsSubst σ bodyR ⟫ existsCong sub) h

private def pullExistsPairEq {Δ X Y A Z : Ob} {θ : Pred Δ}
    (s : Δ ⟶ (X +ₜ Y)) (z : Δ ⟶ Z) (h : A ⟶ (X +ₜ Y)) (k : A ⟶ Z)
    (hx : θ ⊢ₜ existsₜ (Γ := Δ) (X := A) (((s ∘ Mor.fst) =ₜ (h ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (k ∘ Mor.snd)))) :
    {B : Ob} → (θ ∘ (Mor.fst : (Δ ×ₜ B) ⟶ Δ)) ⊢ₜ existsₜ (Γ := Δ ×ₜ B) (X := A)
      ((((s ∘ Mor.fst) ∘ Mor.fst) =ₜ (h ∘ Mor.snd)) ∧ₜ (((z ∘ Mor.fst) ∘ Mor.fst) =ₜ (k ∘ Mor.snd)))
  | B =>
    let φ : Pred (Δ ×ₜ A) := ((s ∘ Mor.fst) =ₜ (h ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (k ∘ Mor.snd))
    let m : ((Δ ×ₜ B) ×ₜ A) ⟶ (Δ ×ₜ A) := Mor.fst ×ₘ Mor.id
    let subEq : (existsₜ φ ∘ (Mor.fst : (Δ ×ₜ B) ⟶ Δ)) ≅ existsₜ (Γ := Δ ×ₜ B) (X := A)
        ((((s ∘ Mor.fst) ∘ Mor.fst) =ₜ (h ∘ Mor.snd)) ∧ₜ (((z ∘ Mor.fst) ∘ Mor.fst) =ₜ (k ∘ Mor.snd))) :=
      existsSubst Mor.fst φ ⟫
      existsCong
        (andSubst m _ _ ⟫
         andCong
           (eqSubstMap m (s ∘ Mor.fst) (h ∘ Mor.snd) ⟫
            eqCongTerm
              (Protop.Proof.ass s Mor.fst m ⟫ Proof.compCongR s (Proof.fstProdMap Mor.fst Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst))
              (Protop.Proof.ass h Mor.snd m ⟫ Proof.compCongR h (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
           (eqSubstMap m (z ∘ Mor.fst) (k ∘ Mor.snd) ⟫
            eqCongTerm
              (Protop.Proof.ass z Mor.fst m ⟫ Proof.compCongR z (Proof.fstProdMap Mor.fst Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass z Mor.fst Mor.fst))
              (Protop.Proof.ass k Mor.snd m ⟫ Proof.compCongR k (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
    entailsCong (Protop.Proof.refl (θ ∘ Mor.fst)) subEq (entailsSubst Mor.fst hx)

def copairUniq {X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) :
    let R := copairRel f g
    ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let P := (X +ₜ Y) ×ₜ Z
  let Δ := P ×ₜ Z
  let s : Δ ⟶ (X +ₜ Y) := Mor.fst ∘ Mor.fst
  let z₁ : Δ ⟶ Z := Mor.snd ∘ Mor.fst
  let z₂ : Δ ⟶ Z := Mor.snd
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let iLMono := inlMono (X := X) (Y := Y)
  let iRMono := inrMono (X := X) (Y := Y)
  let R := copairRel f g
  let L₀ := existsₜ (Γ := P) (X := X)
    (((Mor.fst ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd)))
  let R₀ := existsₜ (Γ := P) (X := Y)
    (((Mor.fst ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (g ∘ Mor.snd)))
  let θ : Pred Δ := (R ∘ Mor.pair s z₁) ∧ₜ (R ∘ Mor.pair s z₂)
  let hOr1 : θ ⊢ₜ ((L₀ ∘ Mor.pair s z₁) ∨ₜ (R₀ ∘ Mor.pair s z₁)) :=
    entailsCong (Protop.Proof.refl θ) (orSubst (Mor.pair s z₁) L₀ R₀) (andElim1 _ _)
  let hOr2 {θ' : Pred Δ} (h2 : θ' ⊢ₜ (R ∘ Mor.pair s z₂)) :
      θ' ⊢ₜ ((L₀ ∘ Mor.pair s z₂) ∨ₜ (R₀ ∘ Mor.pair s z₂)) :=
    entailsCong (Protop.Proof.refl θ') (orSubst (Mor.pair s z₂) L₀ R₀) h2
  let brLL : ((θ ∧ₜ (L₀ ∘ Mor.pair s z₁)) ∧ₜ (L₀ ∘ Mor.pair s z₂)) ⊢ₜ (z₁ =ₜ z₂) :=
    let C₀ := (θ ∧ₜ (L₀ ∘ Mor.pair s z₁)) ∧ₜ (L₀ ∘ Mor.pair s z₂)
    let ex1 := copairRelUnpackL f s z₁ (andElim2Ctx (andElim1 _ _))
    let ex2 := copairRelUnpackL f s z₂ (andElim2 _ _)
    existsElimCtx ex1
      (let C₁ := Δ ×ₜ X
       let ex2Pull := entailsTrans (andElim1 (C₀ ∘ Mor.fst) _) (pullExistsPairEq (Y := Y) s z₂ iL f ex2 (B := X))
       existsElimCtx ex2Pull
         (let C₂ := C₁ ×ₜ X
          let x₁ : C₂ ⟶ X := Mor.snd ∘ Mor.fst
          let s'' : C₂ ⟶ (X +ₜ Y) := (s ∘ Mor.fst) ∘ Mor.fst
          let z₁'' : C₂ ⟶ Z := (z₁ ∘ Mor.fst) ∘ Mor.fst
          let leftHyp : (((C₀ ∘ Mor.fst) ∧ₜ (((s ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ ((z₁ ∘ Mor.fst) =ₜ (f ∘ Mor.snd)))) ∘ Mor.fst) ∧ₜ
              ((((s ∘ Mor.fst) ∘ Mor.fst) =ₜ (iL ∘ Mor.snd)) ∧ₜ (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) ⊢ₜ _ :=
            entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
          let hyp1Eq : _ ⊢ₜ ((s'' =ₜ (iL ∘ x₁)) ∧ₜ (z₁'' =ₜ (f ∘ x₁))) :=
            entailsCong (Protop.Proof.refl _)
              (andSubst Mor.fst _ _ ⟫ andCong
                (eqSubstMap Mor.fst (s ∘ Mor.fst) (iL ∘ Mor.snd) ⟫
                 eqCongTerm (Protop.Proof.refl s'') (Protop.Proof.ass iL Mor.snd Mor.fst))
                (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (f ∘ Mor.snd) ⟫
                 eqCongTerm (Protop.Proof.refl z₁'') (Protop.Proof.ass f Mor.snd Mor.fst)))
              leftHyp
          let h1 := andElim1Ctx hyp1Eq
          let h2 := andElim2Ctx hyp1Eq
          let h3 := andElim1Ctx (andElim2 _ _)
          let h4 := andElim2Ctx (andElim2 _ _)
          let hXEq := eqCancelMono iLMono (eqTrans (eqSymm h1) h3)
          let hZEq := eqTrans h2 (eqTrans (eqCong f hXEq) (eqSymm h4))
          entailsCong (Protop.Proof.refl _)
            (Protop.Proof.sym (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (z₂ ∘ Mor.fst)) ⟫
             Proof.compCongL (Protop.Proof.sym (eqSubstMap Mor.fst z₁ z₂)) Mor.fst)
            hZEq))
  let brLR : ((θ ∧ₜ (L₀ ∘ Mor.pair s z₁)) ∧ₜ (R₀ ∘ Mor.pair s z₂)) ⊢ₜ (z₁ =ₜ z₂) :=
    let C₀ := (θ ∧ₜ (L₀ ∘ Mor.pair s z₁)) ∧ₜ (R₀ ∘ Mor.pair s z₂)
    let ex1 := copairRelUnpackL f s z₁ (andElim2Ctx (andElim1 _ _))
    let ex2 := copairRelUnpackR g s z₂ (andElim2 _ _)
    existsElimCtx ex1
      (let C₁ := Δ ×ₜ X
       let ex2Pull := entailsTrans (andElim1 (C₀ ∘ Mor.fst) _) (pullExistsPairEq (Y := Y) s z₂ iR g ex2 (B := X))
       existsElimCtx ex2Pull
         (let C₂ := C₁ ×ₜ Y
          let x₁ : C₂ ⟶ X := Mor.snd ∘ Mor.fst
          let s'' : C₂ ⟶ (X +ₜ Y) := (s ∘ Mor.fst) ∘ Mor.fst
          let leftHyp := entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
          let h1 : _ ⊢ₜ (s'' =ₜ (iL ∘ x₁)) :=
            andElim1Ctx
              (entailsCong (Protop.Proof.refl _)
                (andSubst Mor.fst _ _ ⟫ andCong
                  (eqSubstMap Mor.fst (s ∘ Mor.fst) (iL ∘ Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl s'') (Protop.Proof.ass iL Mor.snd Mor.fst))
                  (Protop.Proof.refl _))
                leftHyp)
          let h3 := andElim1Ctx (andElim2 _ _)
          ffElimCtx (eqInlNeInr (eqTrans (eqSymm h1) h3)) _))
  let brRL : ((θ ∧ₜ (R₀ ∘ Mor.pair s z₁)) ∧ₜ (L₀ ∘ Mor.pair s z₂)) ⊢ₜ (z₁ =ₜ z₂) :=
    let C₀ := (θ ∧ₜ (R₀ ∘ Mor.pair s z₁)) ∧ₜ (L₀ ∘ Mor.pair s z₂)
    let ex1 := copairRelUnpackR g s z₁ (andElim2Ctx (andElim1 _ _))
    let ex2 := copairRelUnpackL f s z₂ (andElim2 _ _)
    existsElimCtx ex1
      (let C₁ := Δ ×ₜ Y
       let ex2Pull := entailsTrans (andElim1 (C₀ ∘ Mor.fst) _) (pullExistsPairEq (Y := Y) s z₂ iL f ex2 (B := Y))
       existsElimCtx ex2Pull
         (let C₂ := C₁ ×ₜ X
          let y₁ : C₂ ⟶ Y := Mor.snd ∘ Mor.fst
          let s'' : C₂ ⟶ (X +ₜ Y) := (s ∘ Mor.fst) ∘ Mor.fst
          let leftHyp := entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
          let h1 : _ ⊢ₜ (s'' =ₜ (iR ∘ y₁)) :=
            andElim1Ctx
              (entailsCong (Protop.Proof.refl _)
                (andSubst Mor.fst _ _ ⟫ andCong
                  (eqSubstMap Mor.fst (s ∘ Mor.fst) (iR ∘ Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl s'') (Protop.Proof.ass iR Mor.snd Mor.fst))
                  (Protop.Proof.refl _))
                leftHyp)
          let h3 := andElim1Ctx (andElim2 _ _)
          ffElimCtx (eqInlNeInr (eqTrans (eqSymm h3) h1)) _))
  let brRR : ((θ ∧ₜ (R₀ ∘ Mor.pair s z₁)) ∧ₜ (R₀ ∘ Mor.pair s z₂)) ⊢ₜ (z₁ =ₜ z₂) :=
    let C₀ := (θ ∧ₜ (R₀ ∘ Mor.pair s z₁)) ∧ₜ (R₀ ∘ Mor.pair s z₂)
    let ex1 := copairRelUnpackR g s z₁ (andElim2Ctx (andElim1 _ _))
    let ex2 := copairRelUnpackR g s z₂ (andElim2 _ _)
    existsElimCtx ex1
      (let C₁ := Δ ×ₜ Y
       let ex2Pull := entailsTrans (andElim1 (C₀ ∘ Mor.fst) _) (pullExistsPairEq (Y := Y) s z₂ iR g ex2 (B := Y))
       existsElimCtx ex2Pull
         (let C₂ := C₁ ×ₜ Y
          let y₁ : C₂ ⟶ Y := Mor.snd ∘ Mor.fst
          let s'' : C₂ ⟶ (X +ₜ Y) := (s ∘ Mor.fst) ∘ Mor.fst
          let z₁'' : C₂ ⟶ Z := (z₁ ∘ Mor.fst) ∘ Mor.fst
          let leftHyp := entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
          let hyp1Eq : _ ⊢ₜ ((s'' =ₜ (iR ∘ y₁)) ∧ₜ (z₁'' =ₜ (g ∘ y₁))) :=
            entailsCong (Protop.Proof.refl _)
              (andSubst Mor.fst _ _ ⟫ andCong
                (eqSubstMap Mor.fst (s ∘ Mor.fst) (iR ∘ Mor.snd) ⟫
                 eqCongTerm (Protop.Proof.refl s'') (Protop.Proof.ass iR Mor.snd Mor.fst))
                (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (g ∘ Mor.snd) ⟫
                 eqCongTerm (Protop.Proof.refl z₁'') (Protop.Proof.ass g Mor.snd Mor.fst)))
              leftHyp
          let h1 := andElim1Ctx hyp1Eq
          let h2 := andElim2Ctx hyp1Eq
          let h3 := andElim1Ctx (andElim2 _ _)
          let h4 := andElim2Ctx (andElim2 _ _)
          let hYEq := eqCancelMono iRMono (eqTrans (eqSymm h1) h3)
          let hZEq := eqTrans h2 (eqTrans (eqCong g hYEq) (eqSymm h4))
          entailsCong (Protop.Proof.refl _)
            (Protop.Proof.sym (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (z₂ ∘ Mor.fst)) ⟫
             Proof.compCongL (Protop.Proof.sym (eqSubstMap Mor.fst z₁ z₂)) Mor.fst)
            hZEq))
  let hL : (θ ∧ₜ (L₀ ∘ Mor.pair s z₁)) ⊢ₜ (z₁ =ₜ z₂) :=
    orElimCtx (hOr2 (entailsTrans (andElim1 _ _) (andElim2 _ _))) brLL brLR
  let hR : (θ ∧ₜ (R₀ ∘ Mor.pair s z₁)) ⊢ₜ (z₁ =ₜ z₂) :=
    orElimCtx (hOr2 (entailsTrans (andElim1 _ _) (andElim2 _ _))) brRL brRR
  orElimCtx hOr1 hL hR)
  (by dsimp only; exact orElimCtx_extEq _ _ _)

def copair {X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) : (X +ₜ Y) ⟶ Z :=
  the (copairRel f g) (copairEx f g) (copairUniq f g)

private def copair1Of {X Y Z : Ob} (f : X ⟶ Z) (c : (X +ₜ Y) ⟶ Z) (iL : X ⟶ (X +ₜ Y))
    (R : Pred ((X +ₜ Y) ×ₜ Z))
    (hSpec : Valid (R ∘ Mor.pair Mor.id c))
    (hInL : Valid (R ∘ Mor.pair iL f))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    (c ∘ iL) ≅ f :=
  let hSpecL := validSubst iL hSpec
  let hR1 : Valid (R ∘ Mor.pair iL (c ∘ iL)) :=
    validCong
      (Protop.Proof.ass R (Mor.pair Mor.id c) iL ⟫
       Proof.compCongR R
         (Protop.Proof.pairComp Mor.id c iL ⟫
          Protop.Proof.pairCong (Protop.Proof.leftId iL) (Protop.Proof.refl (c ∘ iL))))
      hSpecL
  let u := Mor.pair (Mor.pair iL (c ∘ iL)) f
  let hAnt : Valid (((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
                     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ u) :=
    validCong (Protop.Proof.sym (andSubst u _ _))
      (andIntroValid
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)) ⟫
         hR1)
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.pair2 _ _)) ⟫
         hInL))
  proofOfEq
    (validCong
      (eqSubstMap u (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)
         (Protop.Proof.pair2 _ _))
      (validOfEntails hAnt (entailsSubst u hUniq)))

def copair1 {X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (copair f g ∘ inl) ≅ f :=
  let iL := inl (X := X) (Y := Y)
  let R := copairRel f g
  let hEx := copairEx f g
  let hUniq := copairUniq f g
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hR2 : Valid (R ∘ Mor.pair iL f) :=
    validCong
      (Proof.compCongR R
        (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId f)))
      (copairRelInlValid f g (Mor.id (X := X)))
  copair1Of f c iL R hSpec hR2 hUniq

private def copair2Of {X Y Z : Ob} (g : Y ⟶ Z) (c : (X +ₜ Y) ⟶ Z) (iR : Y ⟶ (X +ₜ Y))
    (R : Pred ((X +ₜ Y) ×ₜ Z))
    (hSpec : Valid (R ∘ Mor.pair Mor.id c))
    (hInR : Valid (R ∘ Mor.pair iR g))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    (c ∘ iR) ≅ g :=
  let hSpecR := validSubst iR hSpec
  let hR1 : Valid (R ∘ Mor.pair iR (c ∘ iR)) :=
    validCong
      (Protop.Proof.ass R (Mor.pair Mor.id c) iR ⟫
       Proof.compCongR R
         (Protop.Proof.pairComp Mor.id c iR ⟫
          Protop.Proof.pairCong (Protop.Proof.leftId iR) (Protop.Proof.refl (c ∘ iR))))
      hSpecR
  let u := Mor.pair (Mor.pair iR (c ∘ iR)) g
  let hAnt : Valid (((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
                     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ u) :=
    validCong (Protop.Proof.sym (andSubst u _ _))
      (andIntroValid
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)) ⟫
         hR1)
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.pair2 _ _)) ⟫
         hInR))
  proofOfEq
    (validCong
      (eqSubstMap u (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)
         (Protop.Proof.pair2 _ _))
      (validOfEntails hAnt (entailsSubst u hUniq)))

def copair2 {X Y Z : Ob} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (copair f g ∘ inr) ≅ g :=
  let iR := inr (X := X) (Y := Y)
  let R := copairRel f g
  let hEx := copairEx f g
  let hUniq := copairUniq f g
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hR2 : Valid (R ∘ Mor.pair iR g) :=
    validCong
      (Proof.compCongR R
        (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId g)))
      (copairRelInrValid f g (Mor.id (X := Y)))
  copair2Of g c iR R hSpec hR2 hUniq

def copairUnique {X Y Z : Ob} {f : X ⟶ Z} {g : Y ⟶ Z} {h : (X +ₜ Y) ⟶ Z}
    (p₁ : (h ∘ inl) ≅ f) (p₂ : (h ∘ inr) ≅ g) : h ≅ copair f g :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let R := copairRel f g
  let hEx := copairEx f g
  let hUniq := copairUniq f g
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let ρ : Pred (X +ₜ Y) := R ∘ Mor.pair Mor.id h
  let hL : Valid (ρ ∘ iL) :=
    validCong
      (Proof.compCongR R
         (Protop.Proof.pairCong
            (Protop.Proof.rightId iL ⟫ Protop.Proof.sym (Protop.Proof.leftId iL))
            (Protop.Proof.rightId f ⟫ Protop.Proof.sym p₁) ⟫
          Protop.Proof.sym (Protop.Proof.pairComp Mor.id h iL)) ⟫
       Protop.Proof.sym (Protop.Proof.ass R (Mor.pair Mor.id h) iL))
      (copairRelInlValid f g (Mor.id (X := X)))
  let hR : Valid (ρ ∘ iR) :=
    validCong
      (Proof.compCongR R
         (Protop.Proof.pairCong
            (Protop.Proof.rightId iR ⟫ Protop.Proof.sym (Protop.Proof.leftId iR))
            (Protop.Proof.rightId g ⟫ Protop.Proof.sym p₂) ⟫
          Protop.Proof.sym (Protop.Proof.pairComp Mor.id h iR)) ⟫
       Protop.Proof.sym (Protop.Proof.ass R (Mor.pair Mor.id h) iR))
      (copairRelInrValid f g (Mor.id (X := Y)))
  theUniqueOf R m hS hUniq (coprodInd ρ hL hR)

def boolOb : Ob := Ob.top +ₜ Ob.top
def btrue : Ob.top ⟶ boolOb := inl
def bfalse : Ob.top ⟶ boolOb := inr
def bcond {Z : Ob} (t f : Ob.top ⟶ Z) : boolOb ⟶ Z := copair t f

-- ============================================================
-- 3. Quotients by an Equivalence Relation
-- ============================================================

structure EquivRel (X : Ob) : Type where
  rel : Pred (X ×ₜ X)
  refl : Valid (rel ∘ diag X)
  symm : rel ⊢ₜ (rel ∘ swap)
  trans :
    ((rel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (rel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ⊢ₜ
    (rel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)

private theorem bool_and_l_col : ∀ {a b : Bool}, (a && b) = Bool.true → a = Bool.true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_r_col : ∀ {a b : Bool}, (a && b) = Bool.true → b = Bool.true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_intro_col : ∀ {a b : Bool}, a = Bool.true → b = Bool.true → (a && b) = Bool.true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

def EquivRel.isPure {X : Ob} (E : EquivRel X) : Bool :=
  E.rel.isPure && E.refl.isPure && E.symm.isPure && E.trans.isPure

theorem EquivRel.rel_isPure {X : Ob} {E : EquivRel X} (h : E.isPure = Bool.true) :
    E.rel.isPure = Bool.true :=
  bool_and_l_col (bool_and_l_col (bool_and_l_col h))

theorem EquivRel.refl_isPure {X : Ob} {E : EquivRel X} (h : E.isPure = Bool.true) :
    E.refl.isPure = Bool.true :=
  bool_and_r_col (bool_and_l_col (bool_and_l_col h))

theorem EquivRel.symm_isPure {X : Ob} {E : EquivRel X} (h : E.isPure = Bool.true) :
    E.symm.isPure = Bool.true :=
  bool_and_r_col (bool_and_l_col h)

theorem EquivRel.trans_isPure {X : Ob} {E : EquivRel X} (h : E.isPure = Bool.true) :
    E.trans.isPure = Bool.true :=
  bool_and_r_col h

theorem EquivRel.mk_isPure {X : Ob}
    {rel : Pred (X ×ₜ X)} {refl : Valid (rel ∘ diag X)}
    {symm : rel ⊢ₜ (rel ∘ swap)}
    {trans :
      ((rel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
       (rel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ⊢ₜ
      (rel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)}
    (hrel : rel.isPure = Bool.true) (hrefl : refl.isPure = Bool.true)
    (hsymm : symm.isPure = Bool.true) (htrans : trans.isPure = Bool.true) :
    (EquivRel.mk rel refl symm trans).isPure = Bool.true :=
  bool_and_intro_col (bool_and_intro_col (bool_and_intro_col hrel hrefl) hsymm) htrans

def EquivRel.reflCtx {Γ X : Ob} (E : EquivRel X) (θ : Pred Γ) (t : Γ ⟶ X) :
    θ ⊢ₜ (E.rel ∘ Mor.pair t t) :=
  let hPair : (diag X ∘ t) ≅ Mor.pair t t :=
    Protop.Proof.pairComp Mor.id Mor.id t ⟫
    Protop.Proof.pairCong (Protop.Proof.leftId t) (Protop.Proof.leftId t)
  entailsOfValid θ (validCong (Protop.Proof.ass E.rel (diag X) t ⟫ Proof.compCongR E.rel hPair) (validSubst t E.refl))

def EquivRel.symmCtx {Γ X : Ob} {θ : Pred Γ} (E : EquivRel X) {t u : Γ ⟶ X}
    (h : θ ⊢ₜ (E.rel ∘ Mor.pair t u)) : θ ⊢ₜ (E.rel ∘ Mor.pair u t) :=
  let hSwap := entailsSubst (Mor.pair t u) E.symm
  let eqGoal : ((E.rel ∘ swap) ∘ Mor.pair t u) ≅ (E.rel ∘ Mor.pair u t) :=
    Protop.Proof.ass E.rel swap (Mor.pair t u) ⟫
    Proof.compCongR E.rel (Proof.swapPair t u)
  entailsTrans h (entailsCong (Protop.Proof.refl _) eqGoal hSwap)

def EquivRel.transCtx {Γ X : Ob} {θ : Pred Γ} (E : EquivRel X) {t u v : Γ ⟶ X}
    (h₁ : θ ⊢ₜ (E.rel ∘ Mor.pair t u)) (h₂ : θ ⊢ₜ (E.rel ∘ Mor.pair u v)) :
    θ ⊢ₜ (E.rel ∘ Mor.pair t v) :=
  let σ : Γ ⟶ ((X ×ₜ X) ×ₜ X) := Mor.pair (Mor.pair t u) v
  let h1Eq : ((E.rel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∘ σ) ≅ (E.rel ∘ Mor.pair t u) :=
    Protop.Proof.ass E.rel _ σ ⟫
    Proof.compCongR E.rel
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) σ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 t u)
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 t u))
  let h2Eq : ((E.rel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ σ) ≅ (E.rel ∘ Mor.pair u v) :=
    Protop.Proof.ass E.rel _ σ ⟫
    Proof.compCongR E.rel
      (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd σ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 t u)
         (Protop.Proof.pair2 _ _))
  let h3Eq : ((E.rel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ σ) ≅ (E.rel ∘ Mor.pair t v) :=
    Protop.Proof.ass E.rel _ σ ⟫
    Proof.compCongR E.rel
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd σ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 t u)
         (Protop.Proof.pair2 _ _))
  let hSub := entailsCong (andSubst σ _ _ ⟫ andCong h1Eq h2Eq) h3Eq (entailsSubst σ E.trans)
  entailsTrans (andIntro h₁ h₂) hSub

def classMap {X : Ob} (E : EquivRel X) : X ⟶ (Ob.omega ^ₜ X) :=
  Mor.curry E.rel

def memClassMap {Γ X : Ob} (E : EquivRel X) (x y : Γ ⟶ X) :
    (y ∈ₜ (classMap E ∘ x)) ≅ (E.rel ∘ Mor.pair x y) :=
  memCurry E.rel x y

def classMapEqOfRel {X : Ob} (E : EquivRel X) :
    E.rel ⊢ₜ ((classMap E ∘ Mor.fst) =ₜ (classMap E ∘ Mor.snd)) :=
  let Δ := (X ×ₜ X) ×ₜ X
  let x : Δ ⟶ X := Mor.fst ∘ Mor.fst
  let y : Δ ⟶ X := Mor.snd ∘ Mor.fst
  let z : Δ ⟶ X := Mor.snd
  let θL := (E.rel ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ ((classMap E ∘ Mor.fst) ∘ Mor.fst))
  let θR := (E.rel ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ ((classMap E ∘ Mor.snd) ∘ Mor.fst))
  let relXY {θ : Pred Δ} (h : θ ⊢ₜ (E.rel ∘ Mor.fst)) : θ ⊢ₜ (E.rel ∘ Mor.pair x y) :=
    entailsCong (Protop.Proof.refl θ)
      (Proof.compCongR E.rel
        (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
         Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
         Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst))
      h
  let hFwdRel : θL ⊢ₜ (E.rel ∘ Mor.pair y z) :=
    let hXY := relXY (andElim1 _ _)
    let hXZ : θL ⊢ₜ (E.rel ∘ Mor.pair x z) :=
      entailsCong (Protop.Proof.refl θL)
        (memCong (Protop.Proof.refl z) (Protop.Proof.ass (classMap E) Mor.fst Mor.fst) ⟫ memClassMap E x z)
        (andElim2 _ _)
    E.transCtx (E.symmCtx hXY) hXZ
  let hFwd : θL ⊢ₜ (Mor.snd ∈ₜ ((classMap E ∘ Mor.snd) ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl θL)
      (Protop.Proof.sym (memClassMap E y z) ⟫
       memCong (Protop.Proof.refl z) (Protop.Proof.sym (Protop.Proof.ass (classMap E) Mor.snd Mor.fst)))
      hFwdRel
  let hBwdRel : θR ⊢ₜ (E.rel ∘ Mor.pair x z) :=
    let hXY := relXY (andElim1 _ _)
    let hYZ : θR ⊢ₜ (E.rel ∘ Mor.pair y z) :=
      entailsCong (Protop.Proof.refl θR)
        (memCong (Protop.Proof.refl z) (Protop.Proof.ass (classMap E) Mor.snd Mor.fst) ⟫ memClassMap E y z)
        (andElim2 _ _)
    E.transCtx hXY hYZ
  let hBwd : θR ⊢ₜ (Mor.snd ∈ₜ ((classMap E ∘ Mor.fst) ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl θR)
      (Protop.Proof.sym (memClassMap E x z) ⟫
       memCong (Protop.Proof.refl z) (Protop.Proof.sym (Protop.Proof.ass (classMap E) Mor.fst Mor.fst)))
      hBwdRel
  powExtCtx hFwd hBwd

def relOfClassMapEq {X : Ob} (E : EquivRel X) :
    ((classMap E ∘ Mor.fst) =ₜ (classMap E ∘ Mor.snd)) ⊢ₜ E.rel :=
  let θ := (classMap E ∘ Mor.fst) =ₜ (classMap E ∘ Mor.snd)
  let hMem1 : θ ⊢ₜ (Mor.fst ∈ₜ (classMap E ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (memClassMap E Mor.fst Mor.fst))
      (E.reflCtx θ Mor.fst)
  let hMem2 : θ ⊢ₜ (Mor.fst ∈ₜ (classMap E ∘ Mor.snd)) :=
    let i := compInc θ
    let eqC := eqElim (entailsRefl θ)
    validCong
      (memSubst i Mor.fst (classMap E ∘ Mor.fst) ⟫
       memCong (Protop.Proof.refl _) eqC ⟫
       Protop.Proof.sym (memSubst i Mor.fst (classMap E ∘ Mor.snd)))
      hMem1
  let hSym := entailsCong (Protop.Proof.refl θ) (memClassMap E Mor.snd Mor.fst) hMem2
  let hRes := E.symmCtx hSym
  entailsCong (Protop.Proof.refl θ)
    (Proof.compCongR E.rel Proof.pairEta ⟫ Protop.Proof.rightId E.rel)
    hRes

def isQuotClass {X : Ob} (E : EquivRel X) : Pred (Ob.omega ^ₜ X) :=
  Mor.im (classMap E)

def quotOb {X : Ob} (E : EquivRel X) : Ob :=
  Comp (isQuotClass E)

private def quotProjValid {X : Ob} (E : EquivRel X) :
    Valid (isQuotClass E ∘ classMap E) :=
  Protop.Proof.imIntro (classMap E)

def quotProj {X : Ob} (E : EquivRel X) : X ⟶ quotOb E :=
  compLift (isQuotClass E) (classMap E) (quotProjValid E)

def compIncQuotProj {X : Ob} (E : EquivRel X) :
    (compInc (isQuotClass E) ∘ quotProj E) ≅ classMap E :=
  compLiftComm (isQuotClass E) (classMap E) (quotProjValid E)

def quotSound {X : Ob} (E : EquivRel X) :
    E.rel ⊢ₜ ((quotProj E ∘ Mor.fst) =ₜ (quotProj E ∘ Mor.snd)) :=
  let cls := isQuotClass E
  let inc := compInc cls
  let qP := quotProj E
  let hMap := classMapEqOfRel E
  let hInc : E.rel ⊢ₜ ((inc ∘ (qP ∘ Mor.fst)) =ₜ (inc ∘ (qP ∘ Mor.snd))) :=
    entailsCong (Protop.Proof.refl E.rel)
      (eqCongTerm
        (Proof.compCongL (Protop.Proof.sym (compIncQuotProj E)) Mor.fst ⟫
         Protop.Proof.ass inc qP Mor.fst)
        (Proof.compCongL (Protop.Proof.sym (compIncQuotProj E)) Mor.snd ⟫
         Protop.Proof.ass inc qP Mor.snd))
      hMap
  eqCancelMono (compIncMono cls) hInc

def quotRelOfProjEq {X : Ob} (E : EquivRel X) :
    ((quotProj E ∘ Mor.fst) =ₜ (quotProj E ∘ Mor.snd)) ⊢ₜ E.rel :=
  let inc := compInc (isQuotClass E)
  let qP := quotProj E
  let cMap := classMap E
  let θ := (qP ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)
  let hCong := eqCong inc (entailsRefl θ)
  let hMap : θ ⊢ₜ ((cMap ∘ Mor.fst) =ₜ (cMap ∘ Mor.snd)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqCongTerm
        (Protop.Proof.sym (Protop.Proof.ass inc qP Mor.fst) ⟫
         Proof.compCongL (compIncQuotProj E) Mor.fst)
        (Protop.Proof.sym (Protop.Proof.ass inc qP Mor.snd) ⟫
         Proof.compCongL (compIncQuotProj E) Mor.snd))
      hCong
  entailsTrans hMap (relOfClassMapEq E)

def quotIndParam {P X : Ob} (E : EquivRel X) (ρ : Pred (P ×ₜ quotOb E))
    (h : Valid (ρ ∘ (Mor.id (X := P) ×ₘ quotProj E))) : Valid ρ :=
  Protop.Proof.imElimParam (classMap E) ρ h

def quotInd {X : Ob} (E : EquivRel X) (ρ : Pred (quotOb E))
    (h : Valid (ρ ∘ quotProj E)) : Valid ρ :=
  let ρ' : Pred (Ob.top ×ₜ quotOb E) := ρ ∘ Mor.snd
  let h' : Valid (ρ' ∘ (Mor.id (X := Ob.top) ×ₘ quotProj E)) :=
    Protop.Proof.ass ρ Mor.snd (Mor.id (X := Ob.top) ×ₘ quotProj E) ⟫
    Proof.compCongR ρ (Proof.sndProdMap (Mor.id (X := Ob.top)) (quotProj E)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ (quotProj E) Mor.snd) ⟫
    validSubst Mor.snd h
  let hTop : Valid ρ' := quotIndParam (P := Ob.top) E ρ' h'
  let s : quotOb E ⟶ (Ob.top ×ₜ quotOb E) := Mor.pair (Mor.bang (quotOb E)) Mor.id
  validCong
    (Protop.Proof.ass ρ Mor.snd s ⟫
     Proof.compCongR ρ (Protop.Proof.pair2 (Mor.bang (quotOb E)) Mor.id) ⟫
     Protop.Proof.rightId ρ)
    (validSubst s hTop)

def quotRel {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z) : Pred (quotOb E ×ₜ Z) :=
  let qP := quotProj E
  mb[ q : quotOb E, z : Z ⊢ ∃ x : X, q = $(qP)(x) ∧ z = $(f)(x) ]

def quotRelProjValid {Γ X Z : Ob} (E : EquivRel X) (f : X ⟶ Z) (x : Γ ⟶ X) :
    Valid (quotRel E f ∘ Mor.pair (quotProj E ∘ x) (f ∘ x)) :=
  let P := quotOb E ×ₜ Z
  let qP := quotProj E
  let σ : Γ ⟶ P := Mor.pair (qP ∘ x) (f ∘ x)
  let body : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
  let m : Γ ⟶ (P ×ₜ X) := Mor.pair σ x
  let hQ : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ (qP ∘ x) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair1 (qP ∘ x) (f ∘ x)
  let hZ : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (f ∘ x) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair2 (qP ∘ x) (f ∘ x)
  let hx : (Mor.snd ∘ m) ≅ x := Protop.Proof.pair2 σ x
  let sub : (body ∘ m) ≅
      (((qP ∘ x) =ₜ (qP ∘ x)) ∧ₜ ((f ∘ x) =ₜ (f ∘ x))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (Mor.fst ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
       eqCongTerm hQ (Protop.Proof.ass qP Mor.snd m ⟫ Proof.compCongR qP hx))
      (eqSubstMap m (Mor.snd ∘ Mor.fst) (f ∘ Mor.snd) ⟫
       eqCongTerm hZ (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f hx))
  existsIntroValidAt σ x
    (validCong (Protop.Proof.sym sub) (andIntroValid (eqRefl (qP ∘ x)) (eqRefl (f ∘ x))))

def quotEx {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z) :
    Valid (existsₜ (quotRel E f)) :=
  let qP := quotProj E
  let R := quotRel E f
  let hIn : Valid (R ∘ Mor.pair qP f) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId qP) (Protop.Proof.rightId f)))
      (quotRelProjValid E f (Mor.id (X := X)))
  let hProj : Valid (existsₜ R ∘ qP) := existsIntroValidAt qP f hIn
  quotInd E (existsₜ R) hProj

def quotUniq {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :
    let R := quotRel E f
    ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) :=
  Protop.Proof.delayFalse
    (fun () =>
      let P := quotOb E ×ₜ Z
      let Δ := P ×ₜ Z
      let q : Δ ⟶ quotOb E := Mor.fst ∘ Mor.fst
      let z₁ : Δ ⟶ Z := Mor.snd ∘ Mor.fst
      let z₂ : Δ ⟶ Z := Mor.snd
      let qP := quotProj E
      let R := quotRel E f
      let θ : Pred Δ := (R ∘ Mor.pair q z₁) ∧ₜ (R ∘ Mor.pair q z₂)
      let unpack {θ' : Pred Δ} (z : Δ ⟶ Z) (h : θ' ⊢ₜ (R ∘ Mor.pair q z)) :
          θ' ⊢ₜ existsₜ (Γ := Δ) (X := X) (((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
        let σ := Mor.pair q z
        let body : Pred (P ×ₜ X) :=
          ((Mor.fst ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
        let m := σ ×ₘ Mor.id (X := X)
        let sub : (body ∘ m) ≅ (((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
          andSubst m _ _ ⟫
          andCong
            (eqSubstMap m (Mor.fst ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
             eqCongTerm
               (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ Mor.id) ⟫
                Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 q z) Mor.fst)
               (Protop.Proof.ass qP Mor.snd m ⟫ Proof.compCongR qP (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
            (eqSubstMap m (Mor.snd ∘ Mor.fst) (f ∘ Mor.snd) ⟫
             eqCongTerm
               (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
                Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 q z) Mor.fst)
               (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
        entailsCong (Protop.Proof.refl θ') (existsSubst σ body ⟫ existsCong sub) h
      let ex1 := unpack z₁ (andElim1 _ _)
      let ex2 := unpack z₂ (andElim2 _ _)
      let hRelOfEq := quotRelOfProjEq E
      existsElimCtx ex1
        (let C₁ := Δ ×ₜ X
         let ex2Pull : (θ ∘ Mor.fst) ∧ₜ _ ⊢ₜ existsₜ (Γ := C₁) (X := X)
             ((((q ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
           let φ2 : Pred (Δ ×ₜ X) := ((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((z₂ ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
           let m : (C₁ ×ₜ X) ⟶ (Δ ×ₜ X) := Mor.fst ×ₘ Mor.id
           let subEq : (existsₜ φ2 ∘ Mor.fst) ≅ existsₜ (Γ := C₁) (X := X)
               ((((q ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
             existsSubst Mor.fst φ2 ⟫ existsCong
               (andSubst m _ _ ⟫ andCong
                 (eqSubstMap m _ _ ⟫ eqCongTerm
                   (Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Proof.fstProdMap Mor.fst Mor.id) ⟫
                    Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))
                   (Protop.Proof.ass qP Mor.snd m ⟫ Proof.compCongR qP (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                 (eqSubstMap m _ _ ⟫ eqCongTerm
                   (Protop.Proof.ass z₂ Mor.fst m ⟫ Proof.compCongR z₂ (Proof.fstProdMap Mor.fst Mor.id) ⟫
                    Protop.Proof.sym (Protop.Proof.ass z₂ Mor.fst Mor.fst))
                   (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
           entailsCong (Protop.Proof.refl _) subEq (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst ex2))
         existsElimCtx ex2Pull
           (let C₂ := C₁ ×ₜ X
            let x₁ : C₂ ⟶ X := Mor.snd ∘ Mor.fst
            let x₂ : C₂ ⟶ X := Mor.snd
            let q'' : C₂ ⟶ quotOb E := (q ∘ Mor.fst) ∘ Mor.fst
            let z₁'' : C₂ ⟶ Z := (z₁ ∘ Mor.fst) ∘ Mor.fst
            let z₂'' : C₂ ⟶ Z := (z₂ ∘ Mor.fst) ∘ Mor.fst
            let leftHyp := entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
            let hyp1Eq : _ ⊢ₜ ((q'' =ₜ (qP ∘ x₁)) ∧ₜ (z₁'' =ₜ (f ∘ x₁))) :=
              entailsCong (Protop.Proof.refl _)
                (andSubst Mor.fst _ _ ⟫ andCong
                  (eqSubstMap Mor.fst (q ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl q'') (Protop.Proof.ass qP Mor.snd Mor.fst))
                  (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (f ∘ Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl z₁'') (Protop.Proof.ass f Mor.snd Mor.fst)))
                leftHyp
            let h1 := andElim1Ctx hyp1Eq
            let h2 := andElim2Ctx hyp1Eq
            let h3 := andElim1Ctx (andElim2 _ _)
            let h4 := andElim2Ctx (andElim2 _ _)
            let hProjEq : _ ⊢ₜ ((qP ∘ x₁) =ₜ (qP ∘ x₂)) := eqTrans (eqSymm h1) h3
            let σ := Mor.pair x₁ x₂
            let hProjPull :=
              entailsTrans hProjEq
                (entailsCong
                  (eqSubstMap σ (qP ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
                   eqCongTerm
                     (Protop.Proof.ass qP Mor.fst σ ⟫ Proof.compCongR qP (Protop.Proof.pair1 x₁ x₂))
                     (Protop.Proof.ass qP Mor.snd σ ⟫ Proof.compCongR qP (Protop.Proof.pair2 x₁ x₂)))
                  (Protop.Proof.refl _)
                  (entailsSubst σ hRelOfEq))
            let hFEq : _ ⊢ₜ ((f ∘ x₁) =ₜ (f ∘ x₂)) :=
              entailsTrans hProjPull
                (entailsCong (Protop.Proof.refl _)
                  (eqSubstMap σ (f ∘ Mor.fst) (f ∘ Mor.snd) ⟫
                   eqCongTerm
                     (Protop.Proof.ass f Mor.fst σ ⟫ Proof.compCongR f (Protop.Proof.pair1 x₁ x₂))
                     (Protop.Proof.ass f Mor.snd σ ⟫ Proof.compCongR f (Protop.Proof.pair2 x₁ x₂)))
                  (entailsSubst σ hResp))
            let hZEq : _ ⊢ₜ (z₁'' =ₜ z₂'') := eqTrans h2 (eqTrans hFEq (eqSymm h4))
            entailsCong (Protop.Proof.refl _)
              (Protop.Proof.sym (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (z₂ ∘ Mor.fst)) ⟫
               Proof.compCongL (Protop.Proof.sym (eqSubstMap Mor.fst z₁ z₂)) Mor.fst)
              hZEq)))
    (by dsimp only; exact existsElimCtx_extEq _ _)

private def quotParamKerProof {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (f ∘ Mor.fib (Mor.bang P) (Mor.bang X)
        (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib (classMap E) (classMap E))))
        (Mor.pi1 (classMap E) (classMap E) ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib (classMap E) (classMap E))))
        (Protop.Proof.term _ _)) ≅
    (f ∘ Mor.fib (Mor.bang P) (Mor.bang X)
        (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib (classMap E) (classMap E))))
        (Mor.pi2 (classMap E) (classMap E) ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib (classMap E) (classMap E))))
        (Protop.Proof.term _ _)) :=
  let cMap := classMap E
  let K := Ob.fib cMap cMap
  let k₁ : K ⟶ X := Mor.pi1 cMap cMap
  let k₂ : K ⟶ X := Mor.pi2 cMap cMap
  let pairK : K ⟶ (X ×ₜ X) := Mor.pair k₁ k₂
  let hMapEq : Valid (((cMap ∘ Mor.fst) =ₜ (cMap ∘ Mor.snd)) ∘ pairK) :=
    validCong
      (Protop.Proof.sym
        (eqSubstMap pairK (cMap ∘ Mor.fst) (cMap ∘ Mor.snd) ⟫
         eqCongTerm
           (Protop.Proof.ass cMap Mor.fst pairK ⟫ Proof.compCongR cMap (Protop.Proof.pair1 k₁ k₂))
           (Protop.Proof.ass cMap Mor.snd pairK ⟫ Proof.compCongR cMap (Protop.Proof.pair2 k₁ k₂))))
      (eqOfProof (Protop.Proof.pi1Pi2 cMap cMap))
  let hRelK : Valid (E.rel ∘ pairK) :=
    validOfEntails hMapEq (entailsSubst pairK (relOfClassMapEq E))
  let τ : (P ×ₜ K) ⟶ (P ×ₜ (X ×ₜ X)) := Mor.pair Mor.fst (pairK ∘ Mor.snd)
  let hRelPK : Valid ((E.rel ∘ Mor.snd) ∘ τ) :=
    validCong
      (Protop.Proof.sym
        (Protop.Proof.ass E.rel Mor.snd τ ⟫
         Proof.compCongR E.rel (Protop.Proof.pair2 Mor.fst (pairK ∘ Mor.snd)) ⟫
         Protop.Proof.sym (Protop.Proof.ass E.rel pairK Mor.snd)))
      (validSubst (Mor.snd (X := P) (Y := K)) hRelK)
  let hEqPK : Valid (((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
                      (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ∘ τ) :=
    validOfEntails hRelPK (entailsSubst τ hResp)
  let lhsM : (P ×ₜ K) ⟶ Z := f ∘ (Mor.id (X := P) ×ₘ k₁)
  let rhsM : (P ×ₜ K) ⟶ Z := f ∘ (Mor.id (X := P) ×ₘ k₂)
  let eqPair1 : (Mor.pair (Mor.fst (X := P) (Y := X ×ₜ X)) (Mor.fst ∘ Mor.snd) ∘ τ) ≅ (Mor.id (X := P) ×ₘ k₁) :=
    Protop.Proof.pairComp Mor.fst (Mor.fst ∘ Mor.snd) τ ⟫
    Protop.Proof.pairCong (Protop.Proof.pair1 Mor.fst (pairK ∘ Mor.snd) ⟫ Protop.Proof.sym (Protop.Proof.leftId Mor.fst))
      (Protop.Proof.ass Mor.fst Mor.snd τ ⟫
       Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.fst (pairK ∘ Mor.snd)) ⟫
       Protop.Proof.sym (Protop.Proof.ass Mor.fst pairK Mor.snd) ⟫
       Proof.compCongL (Protop.Proof.pair1 k₁ k₂) Mor.snd)
  let eqPair2 : (Mor.pair (Mor.fst (X := P) (Y := X ×ₜ X)) (Mor.snd ∘ Mor.snd) ∘ τ) ≅ (Mor.id (X := P) ×ₘ k₂) :=
    Protop.Proof.pairComp Mor.fst (Mor.snd ∘ Mor.snd) τ ⟫
    Protop.Proof.pairCong (Protop.Proof.pair1 Mor.fst (pairK ∘ Mor.snd) ⟫ Protop.Proof.sym (Protop.Proof.leftId Mor.fst))
      (Protop.Proof.ass Mor.snd Mor.snd τ ⟫
       Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.fst (pairK ∘ Mor.snd)) ⟫
       Protop.Proof.sym (Protop.Proof.ass Mor.snd pairK Mor.snd) ⟫
       Proof.compCongL (Protop.Proof.pair2 k₁ k₂) Mor.snd)
  let eqSub : (((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
                 (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ∘ τ) ≅ (lhsM =ₜ rhsM) :=
    eqSubstMap τ _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass f _ τ ⟫ Proof.compCongR f eqPair1)
      (Protop.Proof.ass f _ τ ⟫ Proof.compCongR f eqPair2)
  proofOfEq (validCong eqSub hEqPK)

def quotLiftParam {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (P ×ₜ quotOb E) ⟶ Z :=
  Mor.imDescParam (classMap E) f (quotParamKerProof E f hResp)

def quotBetaParam {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotLiftParam E f hResp ∘ (Mor.id (X := P) ×ₘ quotProj E)) ≅ f :=
  Protop.Proof.imDescParamBeta (classMap E) f (quotParamKerProof E f hResp)

private def quotRespToParam {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :
    (E.rel ∘ Mor.snd : Pred (Ob.top ×ₜ (X ×ₜ X))) ⊢ₜ
      (((f ∘ Mor.snd) ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       ((f ∘ Mor.snd) ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) :=
  let eq1 : ((f ∘ Mor.snd) ∘ Mor.pair (Mor.fst (X := Ob.top) (Y := X ×ₜ X)) (Mor.fst ∘ Mor.snd)) ≅
      ((f ∘ Mor.fst) ∘ Mor.snd (X := Ob.top) (Y := X ×ₜ X)) :=
    Protop.Proof.ass f Mor.snd _ ⟫
    Proof.compCongR f (Protop.Proof.pair2 Mor.fst (Mor.fst ∘ Mor.snd)) ⟫
    Protop.Proof.sym (Protop.Proof.ass f Mor.fst Mor.snd)
  let eq2 : ((f ∘ Mor.snd) ∘ Mor.pair (Mor.fst (X := Ob.top) (Y := X ×ₜ X)) (Mor.snd ∘ Mor.snd)) ≅
      ((f ∘ Mor.snd) ∘ Mor.snd (X := Ob.top) (Y := X ×ₜ X)) :=
    Protop.Proof.ass f Mor.snd _ ⟫
    Proof.compCongR f (Protop.Proof.pair2 Mor.fst (Mor.snd ∘ Mor.snd)) ⟫
    Protop.Proof.sym (Protop.Proof.ass f Mor.snd Mor.snd)
  entailsCong (Protop.Proof.refl _)
    (eqSubstMap Mor.snd (f ∘ Mor.fst) (f ∘ Mor.snd) ⟫ eqCongTerm (Protop.Proof.sym eq1) (Protop.Proof.sym eq2))
    (entailsSubst Mor.snd hResp)

def quotLift {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :
    quotOb E ⟶ Z :=
  quotLiftParam (P := Ob.top) E (f ∘ Mor.snd) (quotRespToParam E f hResp) ∘
    Mor.pair (Mor.bang (quotOb E)) Mor.id

private def quotBetaOf {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (R : Pred (quotOb E ×ₜ Z))
    (qL : quotOb E ⟶ Z)
    (hSpec : Valid (R ∘ Mor.pair Mor.id qL))
    (hIn : Valid (R ∘ Mor.pair (quotProj E) f))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    (qL ∘ quotProj E) ≅ f :=
  let qP := quotProj E
  let hSpecP := validSubst qP hSpec
  let hR1 : Valid (R ∘ Mor.pair qP (qL ∘ qP)) :=
    validCong
      (Protop.Proof.ass R (Mor.pair Mor.id qL) qP ⟫
       Proof.compCongR R
         (Protop.Proof.pairComp Mor.id qL qP ⟫
          Protop.Proof.pairCong (Protop.Proof.leftId qP) (Protop.Proof.refl _)))
      hSpecP
  let u := Mor.pair (Mor.pair qP (qL ∘ qP)) f
  let hAnt : Valid (((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
                     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ u) :=
    validCong (Protop.Proof.sym (andSubst u _ _))
      (andIntroValid
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)) ⟫
         hR1)
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.pair2 _ _)) ⟫
         hIn))
  proofOfEq
    (validCong
      (eqSubstMap u (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)
         (Protop.Proof.pair2 _ _))
      (validOfEntails hAnt (entailsSubst u hUniq)))

def quotBeta {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :
    (quotLift E f hResp ∘ quotProj E) ≅ f :=
  let qP := quotProj E
  let σQ : quotOb E ⟶ (Ob.top ×ₜ quotOb E) := Mor.pair (Mor.bang (quotOb E)) Mor.id
  let σX : X ⟶ (Ob.top ×ₜ X) := Mor.pair (Mor.bang X) Mor.id
  let qL := quotLiftParam (P := Ob.top) E (f ∘ Mor.snd) (quotRespToParam E f hResp)
  let eqMap : (σQ ∘ qP) ≅ ((Mor.id (X := Ob.top) ×ₘ qP) ∘ σX) :=
    Protop.Proof.pairComp (Mor.bang (quotOb E)) Mor.id qP ⟫
    Protop.Proof.pairCong
      (Protop.Proof.term _ _)
      (Protop.Proof.leftId qP ⟫
       Protop.Proof.sym (Protop.Proof.ass qP Mor.snd σX ⟫ Proof.compCongR qP (Protop.Proof.pair2 (Mor.bang X) Mor.id) ⟫ Protop.Proof.rightId qP)) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp (Mor.id (X := Ob.top) ∘ Mor.fst) (qP ∘ Mor.snd) σX)
  Protop.Proof.ass qL σQ qP ⟫
  Proof.compCongR qL eqMap ⟫
  Protop.Proof.sym (Protop.Proof.ass qL (Mor.id (X := Ob.top) ×ₘ qP) σX) ⟫
  Proof.compCongL (quotBetaParam (P := Ob.top) E (f ∘ Mor.snd) (quotRespToParam E f hResp)) σX ⟫
  Protop.Proof.ass f Mor.snd σX ⟫
  Proof.compCongR f (Protop.Proof.pair2 (Mor.bang X) Mor.id) ⟫
  Protop.Proof.rightId f

def quotUnique {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd)))
    {h : quotOb E ⟶ Z} (hp : (h ∘ quotProj E) ≅ f) :
    h ≅ quotLift E f hResp :=
  let qP := quotProj E
  let g := quotLift E f hResp
  let ρ : Pred (quotOb E) := h =ₜ g
  let hValid : Valid (ρ ∘ qP) :=
    validCong
      (Protop.Proof.sym (eqSubstMap qP h g))
      (eqOfProof (hp ⟫ Protop.Proof.sym (quotBeta E f hResp)))
  proofOfEq (quotInd E ρ hValid)

private def prodMapIdL {X₁ X₂ Y₂ : Ob} (f : X₁ ⟶ X₂) {Y₁ : Ob} (g : Y₁ ⟶ Y₂) :
    ((Mor.id (X := X₂) ×ₘ g) ∘ (f ×ₘ Mor.id (X := Y₁))) ≅ (f ×ₘ g) :=
  Protop.Proof.sym (Proof.prodMapComp Mor.id f g Mor.id) ⟫
  Protop.Proof.pairCong
    (Proof.compCongL (Protop.Proof.leftId f) Mor.fst)
    (Proof.compCongL (Protop.Proof.rightId g) Mor.snd)

private def prodMapSwap {X₁ X₂ Y₁ Y₂ : Ob} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (swap (X := X₂) (Y := Y₂) ∘ (f ×ₘ g)) ≅ ((g ×ₘ f) ∘ swap (X := X₁) (Y := Y₁)) :=
  Proof.swapPair (f ∘ Mor.fst) (g ∘ Mor.snd) ⟫
  Protop.Proof.sym (Proof.prodMapPair g f Mor.snd Mor.fst)

def quotInd2 {X Y : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y)
    (ρ : Pred (quotOb E₁ ×ₜ quotOb E₂))
    (h : Valid (ρ ∘ (quotProj E₁ ×ₘ quotProj E₂))) : Valid ρ :=
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let ρ₁ : Pred (quotOb E₁ ×ₜ Y) := ρ ∘ (Mor.id ×ₘ qP2)
  let eqMap : ((ρ₁ ∘ swap) ∘ (Mor.id (X := Y) ×ₘ qP1)) ≅
      ((ρ ∘ (qP1 ×ₘ qP2)) ∘ swap) :=
    Protop.Proof.ass ρ₁ swap (Mor.id ×ₘ qP1) ⟫
    Proof.compCongR ρ₁ (prodMapSwap (Mor.id (X := Y)) qP1) ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ₁ (qP1 ×ₘ Mor.id) swap) ⟫
    Proof.compCongL
      (Protop.Proof.ass ρ (Mor.id ×ₘ qP2) (qP1 ×ₘ Mor.id) ⟫
       Proof.compCongR ρ (prodMapIdL qP1 qP2))
      swap
  let hStep1 : Valid (ρ₁ ∘ swap) :=
    quotIndParam (P := Y) E₁ (ρ₁ ∘ swap) (validCong (Protop.Proof.sym eqMap) (validSubst swap h))
  let hStep2 : Valid ρ₁ :=
    validCong (Protop.Proof.ass ρ₁ swap swap ⟫ Proof.compCongR ρ₁ Proof.swapSwap ⟫ Protop.Proof.rightId ρ₁)
      (validSubst (swap (X := quotOb E₁) (Y := Y)) hStep1)
  quotIndParam (P := quotOb E₁) E₂ ρ hStep2

def quotInd3 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (E₃ : EquivRel Z)
    (ρ : Pred ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ quotOb E₃))
    (h : Valid (ρ ∘ ((quotProj E₁ ×ₘ quotProj E₂) ×ₘ quotProj E₃))) : Valid ρ :=
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let qP3 := quotProj E₃
  let m12 := qP1 ×ₘ qP2
  let rotIn1 : ((Y ×ₜ Z) ×ₜ X) ⟶ ((X ×ₜ Y) ×ₜ Z) :=
    Mor.pair (Mor.pair Mor.snd (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst)
  let rotOut1 : ((Y ×ₜ Z) ×ₜ quotOb E₁) ⟶ ((quotOb E₁ ×ₜ Y) ×ₜ Z) :=
    Mor.pair (Mor.pair Mor.snd (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst)
  let rotInv1 : ((quotOb E₁ ×ₜ Y) ×ₜ Z) ⟶ ((Y ×ₜ Z) ×ₜ quotOb E₁) :=
    Mor.pair (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) (Mor.fst ∘ Mor.fst)
  let mid1 : ((quotOb E₁ ×ₜ Y) ×ₜ Z) ⟶ ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ quotOb E₃) :=
    (Mor.id (X := quotOb E₁) ×ₘ qP2) ×ₘ qP3
  let ρ₁ : Pred ((Y ×ₜ Z) ×ₜ quotOb E₁) := (ρ ∘ mid1) ∘ rotOut1
  let eq1Map : (mid1 ∘ (rotOut1 ∘ (Mor.id (X := Y ×ₜ Z) ×ₘ qP1))) ≅ ((m12 ×ₘ qP3) ∘ rotIn1) :=
    let lhsInner : (rotOut1 ∘ (Mor.id (X := Y ×ₜ Z) ×ₘ qP1)) ≅
        Mor.pair (Mor.pair (qP1 ∘ Mor.snd) (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst) :=
      Protop.Proof.pairComp (Mor.pair Mor.snd (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst) (Mor.id ×ₘ qP1) ⟫
      Protop.Proof.pairCong
        (Protop.Proof.pairComp Mor.snd (Mor.fst ∘ Mor.fst) (Mor.id ×ₘ qP1) ⟫
         Protop.Proof.pairCong (Proof.sndProdMap Mor.id qP1)
           (Protop.Proof.ass Mor.fst Mor.fst (Mor.id ×ₘ qP1) ⟫
            Proof.compCongR Mor.fst (Proof.fstProdMap Mor.id qP1 ⟫ Protop.Proof.leftId Mor.fst)))
        (Protop.Proof.ass Mor.snd Mor.fst (Mor.id ×ₘ qP1) ⟫
         Proof.compCongR Mor.snd (Proof.fstProdMap Mor.id qP1 ⟫ Protop.Proof.leftId Mor.fst))
    let p₁ := Mor.pair (qP1 ∘ Mor.snd) (Mor.fst ∘ Mor.fst)
    let p₂ := Mor.snd ∘ Mor.fst
    let lhs :=
      Proof.compCongR mid1 lhsInner ⟫
      Proof.prodMapPair (Mor.id (X := quotOb E₁) ×ₘ qP2) qP3 p₁ p₂ ⟫
      Protop.Proof.pairCong
        (Proof.prodMapPair (Mor.id (X := quotOb E₁)) qP2 (qP1 ∘ Mor.snd) (Mor.fst ∘ Mor.fst) ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId _) (Protop.Proof.refl _))
        (Protop.Proof.refl _)
    let q₁ := Mor.pair Mor.snd (Mor.fst ∘ Mor.fst)
    let rhs :=
      Proof.prodMapPair m12 qP3 q₁ p₂ ⟫
      Protop.Proof.pairCong (Proof.prodMapPair qP1 qP2 Mor.snd (Mor.fst ∘ Mor.fst)) (Protop.Proof.refl _)
    lhs ⟫ Protop.Proof.sym rhs
  let eq1Pred : (ρ₁ ∘ (Mor.id (X := Y ×ₜ Z) ×ₘ qP1)) ≅ ((ρ ∘ (m12 ×ₘ qP3)) ∘ rotIn1) :=
    Protop.Proof.ass (ρ ∘ mid1) rotOut1 (Mor.id ×ₘ qP1) ⟫
    Protop.Proof.ass ρ mid1 (rotOut1 ∘ (Mor.id ×ₘ qP1)) ⟫
    Proof.compCongR ρ eq1Map ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ (m12 ×ₘ qP3) rotIn1)
  let eq1RotId : (rotOut1 ∘ rotInv1) ≅ Mor.id :=
    Protop.Proof.pairComp (Mor.pair Mor.snd (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst) rotInv1 ⟫
    Protop.Proof.pairCong
      (Protop.Proof.pairComp Mor.snd (Mor.fst ∘ Mor.fst) rotInv1 ⟫
       Protop.Proof.pairCong
         (Protop.Proof.pair2 (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) (Mor.fst ∘ Mor.fst))
         (Protop.Proof.ass Mor.fst Mor.fst rotInv1 ⟫
          Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫
          Protop.Proof.pair1 (Mor.snd ∘ Mor.fst) Mor.snd) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst) ⟫
       Proof.compCongL Proof.pairEta Mor.fst ⟫
       Protop.Proof.leftId Mor.fst)
      (Protop.Proof.ass Mor.snd Mor.fst rotInv1 ⟫
       Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
       Protop.Proof.pair2 (Mor.snd ∘ Mor.fst) Mor.snd) ⟫
    Proof.pairEta
  let eq1Back : (ρ₁ ∘ rotInv1) ≅ (ρ ∘ mid1) :=
    Protop.Proof.ass (ρ ∘ mid1) rotOut1 rotInv1 ⟫
    Proof.compCongR (ρ ∘ mid1) eq1RotId ⟫
    Protop.Proof.rightId (ρ ∘ mid1)
  let hStep1Sw : Valid ρ₁ :=
    quotIndParam (P := Y ×ₜ Z) E₁ ρ₁ (validCong (Protop.Proof.sym eq1Pred) (validSubst rotIn1 h))
  let hStep1 : Valid (ρ ∘ mid1) :=
    validCong eq1Back (validSubst rotInv1 hStep1Sw)
  let sw23In : ((quotOb E₁ ×ₜ Z) ×ₜ Y) ⟶ ((quotOb E₁ ×ₜ Y) ×ₜ Z) :=
    Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.snd ∘ Mor.fst)
  let sw23Out : ((quotOb E₁ ×ₜ Z) ×ₜ quotOb E₂) ⟶ ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) :=
    Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.snd ∘ Mor.fst)
  let sw23Inv : ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) ⟶ ((quotOb E₁ ×ₜ Z) ×ₜ quotOb E₂) :=
    Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.snd ∘ Mor.fst)
  let mid2 : ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) ⟶ ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ quotOb E₃) :=
    Mor.id (X := quotOb E₁ ×ₜ quotOb E₂) ×ₘ qP3
  let ρ₂ : Pred ((quotOb E₁ ×ₜ Z) ×ₜ quotOb E₂) := (ρ ∘ mid2) ∘ sw23Out
  let eq2Map : (mid2 ∘ (sw23Out ∘ (Mor.id (X := quotOb E₁ ×ₜ Z) ×ₘ qP2))) ≅ (mid1 ∘ sw23In) :=
    let lhsInner : (sw23Out ∘ (Mor.id (X := quotOb E₁ ×ₜ Z) ×ₘ qP2)) ≅
        Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) (qP2 ∘ Mor.snd)) (Mor.snd ∘ Mor.fst) :=
      Protop.Proof.pairComp (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.snd ∘ Mor.fst) (Mor.id ×ₘ qP2) ⟫
      Protop.Proof.pairCong
        (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (Mor.id ×ₘ qP2) ⟫
         Protop.Proof.pairCong
           (Protop.Proof.ass Mor.fst Mor.fst (Mor.id ×ₘ qP2) ⟫
            Proof.compCongR Mor.fst (Proof.fstProdMap Mor.id qP2 ⟫ Protop.Proof.leftId Mor.fst))
           (Proof.sndProdMap Mor.id qP2))
        (Protop.Proof.ass Mor.snd Mor.fst (Mor.id ×ₘ qP2) ⟫
         Proof.compCongR Mor.snd (Proof.fstProdMap Mor.id qP2 ⟫ Protop.Proof.leftId Mor.fst))
    let p₁ := Mor.pair (Mor.fst ∘ Mor.fst) (qP2 ∘ Mor.snd)
    let p₂ := Mor.snd ∘ Mor.fst
    let lhs :=
      Proof.compCongR mid2 lhsInner ⟫
      Proof.prodMapPair (Mor.id (X := quotOb E₁ ×ₜ quotOb E₂)) qP3 p₁ p₂ ⟫
      Protop.Proof.pairCong (Protop.Proof.leftId _) (Protop.Proof.refl _)
    let q₁ := Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd
    let rhs :=
      Proof.prodMapPair (Mor.id (X := quotOb E₁) ×ₘ qP2) qP3 q₁ p₂ ⟫
      Protop.Proof.pairCong
        (Proof.prodMapPair (Mor.id (X := quotOb E₁)) qP2 (Mor.fst ∘ Mor.fst) Mor.snd ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId _) (Protop.Proof.refl _))
        (Protop.Proof.refl _)
    lhs ⟫ Protop.Proof.sym rhs
  let eq2Pred : (ρ₂ ∘ (Mor.id (X := quotOb E₁ ×ₜ Z) ×ₘ qP2)) ≅ ((ρ ∘ mid1) ∘ sw23In) :=
    Protop.Proof.ass (ρ ∘ mid2) sw23Out (Mor.id ×ₘ qP2) ⟫
    Protop.Proof.ass ρ mid2 (sw23Out ∘ (Mor.id ×ₘ qP2)) ⟫
    Proof.compCongR ρ eq2Map ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ mid1 sw23In)
  let eq2SwId : (sw23Out ∘ sw23Inv) ≅ Mor.id :=
    Protop.Proof.pairComp (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.snd ∘ Mor.fst) sw23Inv ⟫
    Protop.Proof.pairCong
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd sw23Inv ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.fst Mor.fst sw23Inv ⟫
          Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫
          Protop.Proof.pair1 (Mor.fst ∘ Mor.fst) Mor.snd)
         (Protop.Proof.pair2 _ _) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst) ⟫
       Proof.compCongL Proof.pairEta Mor.fst ⟫
       Protop.Proof.leftId Mor.fst)
      (Protop.Proof.ass Mor.snd Mor.fst sw23Inv ⟫
       Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
       Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) Mor.snd) ⟫
    Proof.pairEta
  let eq2Back : (ρ₂ ∘ sw23Inv) ≅ (ρ ∘ mid2) :=
    Protop.Proof.ass (ρ ∘ mid2) sw23Out sw23Inv ⟫
    Proof.compCongR (ρ ∘ mid2) eq2SwId ⟫
    Protop.Proof.rightId (ρ ∘ mid2)
  let hStep2Sw : Valid ρ₂ :=
    quotIndParam (P := quotOb E₁ ×ₜ Z) E₂ ρ₂ (validCong (Protop.Proof.sym eq2Pred) (validSubst sw23In hStep1))
  let hStep2 : Valid (ρ ∘ mid2) :=
    validCong eq2Back (validSubst sw23Inv hStep2Sw)
  quotIndParam (P := quotOb E₁ ×ₜ quotOb E₂) E₃ ρ hStep2

private def theBetaEq {Γ Z : Ob} (R : Pred (Γ ×ₜ Z))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
    {Δ : Ob} (σ : Δ ⟶ Γ) (f : Δ ⟶ Z)
    (hIn : Valid (R ∘ Mor.pair σ f)) :
    (the R hEx hUniq ∘ σ) ≅ f :=
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let qL := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hR1 : Valid (R ∘ Mor.pair σ (qL ∘ σ)) :=
    validCong
      (Protop.Proof.ass R (Mor.pair Mor.id qL) σ ⟫
       Proof.compCongR R
         (Protop.Proof.pairComp Mor.id qL σ ⟫
          Protop.Proof.pairCong (Protop.Proof.leftId σ) (Protop.Proof.refl (qL ∘ σ))))
      (validSubst σ hSpec)
  let u := Mor.pair (Mor.pair σ (qL ∘ σ)) f
  let hAnt : Valid (((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
                     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ u) :=
    validCong (Protop.Proof.sym (andSubst u _ _))
      (andIntroValid
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)) ⟫
         hR1)
        (Protop.Proof.ass R _ u ⟫
         Proof.compCongR R
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd u ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _)
              (Protop.Proof.pair2 _ _)) ⟫
         hIn))
  let hEq : Valid ((qL ∘ σ) =ₜ f) :=
    validCong
      (eqSubstMap u (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)
         (Protop.Proof.pair2 _ _))
      (validOfEntails hAnt (entailsSubst u hUniq))
  proofOfEq hEq

private def quotParamRel {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z) :
    Pred ((P ×ₜ quotOb E) ×ₜ Z) :=
  let qP := quotProj E
  let p : ((P ×ₜ quotOb E) ×ₜ Z) ⟶ P := Mor.fst ∘ Mor.fst
  let q : ((P ×ₜ quotOb E) ×ₜ Z) ⟶ quotOb E := Mor.snd ∘ Mor.fst
  let z : ((P ×ₜ quotOb E) ×ₜ Z) ⟶ Z := Mor.snd
  existsₜ (Γ := (P ×ₜ quotOb E) ×ₜ Z) (X := X)
    (((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ
     ((z ∘ Mor.fst) =ₜ (f ∘ Mor.pair (p ∘ Mor.fst) Mor.snd)))

private def quotParamRelProjValid {Γ P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (p : Γ ⟶ P) (x : Γ ⟶ X) :
    Valid (quotParamRel E f ∘ Mor.pair (Mor.pair p (quotProj E ∘ x)) (f ∘ Mor.pair p x)) :=
  let PQZ := (P ×ₜ quotOb E) ×ₜ Z
  let qP := quotProj E
  let σ : Γ ⟶ PQZ := Mor.pair (Mor.pair p (qP ∘ x)) (f ∘ Mor.pair p x)
  let pProj : PQZ ⟶ P := Mor.fst ∘ Mor.fst
  let qProj : PQZ ⟶ quotOb E := Mor.snd ∘ Mor.fst
  let zProj : PQZ ⟶ Z := Mor.snd
  let body : Pred (PQZ ×ₜ X) :=
    ((qProj ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ
    ((zProj ∘ Mor.fst) =ₜ (f ∘ Mor.pair (pProj ∘ Mor.fst) Mor.snd))
  let m : Γ ⟶ (PQZ ×ₜ X) := Mor.pair σ x
  let hP : ((pProj ∘ Mor.fst) ∘ m) ≅ p :=
    Protop.Proof.ass pProj Mor.fst m ⟫
    Proof.compCongR pProj (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫
    Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫
    Protop.Proof.pair1 p (qP ∘ x)
  let hQ : ((qProj ∘ Mor.fst) ∘ m) ≅ (qP ∘ x) :=
    Protop.Proof.ass qProj Mor.fst m ⟫
    Proof.compCongR qProj (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫
    Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
    Protop.Proof.pair2 p (qP ∘ x)
  let hZ : ((zProj ∘ Mor.fst) ∘ m) ≅ (f ∘ Mor.pair p x) :=
    Protop.Proof.ass zProj Mor.fst m ⟫
    Proof.compCongR zProj (Protop.Proof.pair1 σ x) ⟫
    Protop.Proof.pair2 _ _
  let hx : (Mor.snd ∘ m) ≅ x := Protop.Proof.pair2 σ x
  let sub : (body ∘ m) ≅
      (((qP ∘ x) =ₜ (qP ∘ x)) ∧ₜ ((f ∘ Mor.pair p x) =ₜ (f ∘ Mor.pair p x))) :=
    andSubst m _ _ ⟫
    andCong
      (eqSubstMap m (qProj ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
       eqCongTerm hQ (Protop.Proof.ass qP Mor.snd m ⟫ Proof.compCongR qP hx))
      (eqSubstMap m (zProj ∘ Mor.fst) (f ∘ Mor.pair (pProj ∘ Mor.fst) Mor.snd) ⟫
       eqCongTerm hZ
         (Protop.Proof.ass f (Mor.pair (pProj ∘ Mor.fst) Mor.snd) m ⟫
          Proof.compCongR f (Protop.Proof.pairComp (pProj ∘ Mor.fst) Mor.snd m ⟫ Protop.Proof.pairCong hP hx)))
  existsIntroValidAt σ x
    (validCong (Protop.Proof.sym sub) (andIntroValid (eqRefl (qP ∘ x)) (eqRefl (f ∘ Mor.pair p x))))

private def quotParamEx {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z) :
    Valid (existsₜ (quotParamRel E f)) :=
  let qP := quotProj E
  let R := quotParamRel E f
  let hIn : Valid (R ∘ Mor.pair (Mor.id (X := P) ×ₘ qP) f) :=
    validCong
      (Proof.compCongR R
        (Protop.Proof.pairCong
          (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.leftId Mor.fst)) (Protop.Proof.refl (qP ∘ Mor.snd)))
          (Proof.compCongR f Proof.pairEta ⟫ Protop.Proof.rightId f)))
      (quotParamRelProjValid E f Mor.fst Mor.snd)
  let hProj : Valid (existsₜ R ∘ (Mor.id (X := P) ×ₘ qP)) :=
    existsIntroValidAt (Mor.id (X := P) ×ₘ qP) f hIn
  quotIndParam (P := P) E (existsₜ R) hProj

private def quotParamUniq {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    let R := quotParamRel E f
    ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) :=
  Protop.Proof.delayFalse
    (fun () =>
      let PQ := P ×ₜ quotOb E
      let PQZ := PQ ×ₜ Z
      let Δ := PQZ ×ₜ Z
      let pq : Δ ⟶ PQ := Mor.fst ∘ Mor.fst
      let p : Δ ⟶ P := Mor.fst ∘ pq
      let q : Δ ⟶ quotOb E := Mor.snd ∘ pq
      let z₁ : Δ ⟶ Z := Mor.snd ∘ Mor.fst
      let z₂ : Δ ⟶ Z := Mor.snd
      let qP := quotProj E
      let R := quotParamRel E f
      let pPQZ : PQZ ⟶ P := Mor.fst ∘ Mor.fst
      let qPQZ : PQZ ⟶ quotOb E := Mor.snd ∘ Mor.fst
      let θ : Pred Δ := (R ∘ Mor.pair pq z₁) ∧ₜ (R ∘ Mor.pair pq z₂)
      let unpack {θ' : Pred Δ} (z : Δ ⟶ Z) (h : θ' ⊢ₜ (R ∘ Mor.pair pq z)) :
          θ' ⊢ₜ existsₜ (Γ := Δ) (X := X)
            (((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (f ∘ Mor.pair (p ∘ Mor.fst) Mor.snd))) :=
        let σ := Mor.pair pq z
        let body : Pred (PQZ ×ₜ X) :=
          ((qPQZ ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ
          ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.pair (pPQZ ∘ Mor.fst) Mor.snd))
        let m := σ ×ₘ Mor.id (X := X)
        let sub : (body ∘ m) ≅
            (((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((z ∘ Mor.fst) =ₜ (f ∘ Mor.pair (p ∘ Mor.fst) Mor.snd))) :=
          andSubst m _ _ ⟫
          andCong
            (eqSubstMap m (qPQZ ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
             eqCongTerm
               (Protop.Proof.ass qPQZ Mor.fst m ⟫ Proof.compCongR qPQZ (Proof.fstProdMap σ Mor.id) ⟫
                Protop.Proof.sym (Protop.Proof.ass qPQZ σ Mor.fst) ⟫
                Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 pq z)) Mor.fst)
               (Protop.Proof.ass qP Mor.snd m ⟫ Proof.compCongR qP (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
            (eqSubstMap m (Mor.snd ∘ Mor.fst) (f ∘ Mor.pair (pPQZ ∘ Mor.fst) Mor.snd) ⟫
             eqCongTerm
               (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
                Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 pq z) Mor.fst)
               (Protop.Proof.ass f (Mor.pair (pPQZ ∘ Mor.fst) Mor.snd) m ⟫
                Proof.compCongR f
                  (Protop.Proof.pairComp (pPQZ ∘ Mor.fst) Mor.snd m ⟫
                   Protop.Proof.pairCong
                     (Protop.Proof.ass pPQZ Mor.fst m ⟫ Proof.compCongR pPQZ (Proof.fstProdMap σ Mor.id) ⟫
                      Protop.Proof.sym (Protop.Proof.ass pPQZ σ Mor.fst) ⟫
                      Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 pq z)) Mor.fst)
                     (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
        entailsCong (Protop.Proof.refl θ') (existsSubst σ body ⟫ existsCong sub) h
      let ex1 := unpack z₁ (andElim1 _ _)
      let ex2 := unpack z₂ (andElim2 _ _)
      let hRelOfEq := quotRelOfProjEq E
      existsElimCtx ex1
        (let C₁ := Δ ×ₜ X
         let ex2Pull : (θ ∘ Mor.fst) ∧ₜ _ ⊢ₜ existsₜ (Γ := C₁) (X := X)
             ((((q ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ
              (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.pair ((p ∘ Mor.fst) ∘ Mor.fst) Mor.snd))) :=
           let φ2 : Pred (Δ ×ₜ X) :=
             ((q ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ ((z₂ ∘ Mor.fst) =ₜ (f ∘ Mor.pair (p ∘ Mor.fst) Mor.snd))
           let m : (C₁ ×ₜ X) ⟶ (Δ ×ₜ X) := Mor.fst ×ₘ Mor.id
           let subEq : (existsₜ φ2 ∘ Mor.fst) ≅ existsₜ (Γ := C₁) (X := X)
               ((((q ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP ∘ Mor.snd)) ∧ₜ
                (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.pair ((p ∘ Mor.fst) ∘ Mor.fst) Mor.snd))) :=
             existsSubst Mor.fst φ2 ⟫ existsCong
               (andSubst m _ _ ⟫ andCong
                 (eqSubstMap m _ _ ⟫ eqCongTerm
                   (Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Proof.fstProdMap Mor.fst Mor.id) ⟫
                    Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))
                   (Protop.Proof.ass qP Mor.snd m ⟫ Proof.compCongR qP (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                 (eqSubstMap m _ _ ⟫ eqCongTerm
                   (Protop.Proof.ass z₂ Mor.fst m ⟫ Proof.compCongR z₂ (Proof.fstProdMap Mor.fst Mor.id) ⟫
                    Protop.Proof.sym (Protop.Proof.ass z₂ Mor.fst Mor.fst))
                   (Protop.Proof.ass f (Mor.pair (p ∘ Mor.fst) Mor.snd) m ⟫
                    Proof.compCongR f
                      (Protop.Proof.pairComp (p ∘ Mor.fst) Mor.snd m ⟫
                       Protop.Proof.pairCong
                         (Protop.Proof.ass p Mor.fst m ⟫ Proof.compCongR p (Proof.fstProdMap Mor.fst Mor.id) ⟫
                          Protop.Proof.sym (Protop.Proof.ass p Mor.fst Mor.fst))
                         (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))))
           entailsCong (Protop.Proof.refl _) subEq (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst ex2))
         existsElimCtx ex2Pull
           (let C₂ := C₁ ×ₜ X
            let x₁ : C₂ ⟶ X := Mor.snd ∘ Mor.fst
            let x₂ : C₂ ⟶ X := Mor.snd
            let p'' : C₂ ⟶ P := (p ∘ Mor.fst) ∘ Mor.fst
            let q'' : C₂ ⟶ quotOb E := (q ∘ Mor.fst) ∘ Mor.fst
            let z₁'' : C₂ ⟶ Z := (z₁ ∘ Mor.fst) ∘ Mor.fst
            let z₂'' : C₂ ⟶ Z := (z₂ ∘ Mor.fst) ∘ Mor.fst
            let leftHyp := entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
            let hyp1Eq : _ ⊢ₜ ((q'' =ₜ (qP ∘ x₁)) ∧ₜ (z₁'' =ₜ (f ∘ Mor.pair p'' x₁))) :=
              entailsCong (Protop.Proof.refl _)
                (andSubst Mor.fst _ _ ⟫ andCong
                  (eqSubstMap Mor.fst (q ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl q'') (Protop.Proof.ass qP Mor.snd Mor.fst))
                  (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (f ∘ Mor.pair (p ∘ Mor.fst) Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl z₁'')
                     (Protop.Proof.ass f (Mor.pair (p ∘ Mor.fst) Mor.snd) Mor.fst ⟫
                      Proof.compCongR f (Protop.Proof.pairComp (p ∘ Mor.fst) Mor.snd Mor.fst))))
                leftHyp
            let h1 := andElim1Ctx hyp1Eq
            let h2 := andElim2Ctx hyp1Eq
            let h3 := andElim1Ctx (andElim2 _ _)
            let h4 := andElim2Ctx (andElim2 _ _)
            let hProjEq : _ ⊢ₜ ((qP ∘ x₁) =ₜ (qP ∘ x₂)) := eqTrans (eqSymm h1) h3
            let σ := Mor.pair x₁ x₂
            let hProjPull :=
              entailsTrans hProjEq
                (entailsCong
                  (eqSubstMap σ (qP ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
                   eqCongTerm
                     (Protop.Proof.ass qP Mor.fst σ ⟫ Proof.compCongR qP (Protop.Proof.pair1 x₁ x₂))
                     (Protop.Proof.ass qP Mor.snd σ ⟫ Proof.compCongR qP (Protop.Proof.pair2 x₁ x₂)))
                  (Protop.Proof.refl _)
                  (entailsSubst σ hRelOfEq))
            let τ : C₂ ⟶ (P ×ₜ (X ×ₜ X)) := Mor.pair p'' σ
            let hFEq : _ ⊢ₜ ((f ∘ Mor.pair p'' x₁) =ₜ (f ∘ Mor.pair p'' x₂)) :=
              entailsTrans hProjPull
                (entailsCong
                  (Protop.Proof.ass E.rel Mor.snd τ ⟫ Proof.compCongR E.rel (Protop.Proof.pair2 p'' σ))
                  (eqSubstMap τ (f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) ⟫
                   eqCongTerm
                     (Protop.Proof.ass f (Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) τ ⟫
                      Proof.compCongR f
                        (Protop.Proof.pairComp Mor.fst (Mor.fst ∘ Mor.snd) τ ⟫
                         Protop.Proof.pairCong (Protop.Proof.pair1 p'' σ)
                           (Protop.Proof.ass Mor.fst Mor.snd τ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 p'' σ) ⟫ Protop.Proof.pair1 x₁ x₂)))
                     (Protop.Proof.ass f (Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) τ ⟫
                      Proof.compCongR f
                        (Protop.Proof.pairComp Mor.fst (Mor.snd ∘ Mor.snd) τ ⟫
                         Protop.Proof.pairCong (Protop.Proof.pair1 p'' σ)
                           (Protop.Proof.ass Mor.snd Mor.snd τ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p'' σ) ⟫ Protop.Proof.pair2 x₁ x₂))))
                  (entailsSubst τ hResp))
            let hZEq : _ ⊢ₜ (z₁'' =ₜ z₂'') := eqTrans h2 (eqTrans hFEq (eqSymm h4))
            entailsCong (Protop.Proof.refl _)
              (Protop.Proof.sym (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (z₂ ∘ Mor.fst)) ⟫
               Proof.compCongL (Protop.Proof.sym (eqSubstMap Mor.fst z₁ z₂)) Mor.fst)
              hZEq)))
    (by dsimp only; exact existsElimCtx_extEq _ _)

private def quotRel2 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z) :
    Pred ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) :=
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let q₁ : ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) ⟶ quotOb E₁ := Mor.fst ∘ Mor.fst
  let q₂ : ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) ⟶ quotOb E₂ := Mor.snd ∘ Mor.fst
  let z : ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) ⟶ Z := Mor.snd
  existsₜ (Γ := (quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z) (X := X ×ₜ Y)
    ((((q₁ ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
      ((q₂ ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
     ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd)))

private def quotRel2ProjValid {Γ X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (x : Γ ⟶ X) (y : Γ ⟶ Y) :
    Valid (quotRel2 E₁ E₂ f ∘ Mor.pair (Mor.pair (quotProj E₁ ∘ x) (quotProj E₂ ∘ y)) (f ∘ Mor.pair x y)) :=
  let QQZ := (quotOb E₁ ×ₜ quotOb E₂) ×ₜ Z
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let σ : Γ ⟶ QQZ := Mor.pair (Mor.pair (qP1 ∘ x) (qP2 ∘ y)) (f ∘ Mor.pair x y)
  let q1Proj : QQZ ⟶ quotOb E₁ := Mor.fst ∘ Mor.fst
  let q2Proj : QQZ ⟶ quotOb E₂ := Mor.snd ∘ Mor.fst
  let zProj : QQZ ⟶ Z := Mor.snd
  let body : Pred (QQZ ×ₜ (X ×ₜ Y)) :=
    (((q1Proj ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
     ((q2Proj ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
    ((zProj ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
  let w : Γ ⟶ (X ×ₜ Y) := Mor.pair x y
  let m : Γ ⟶ (QQZ ×ₜ (X ×ₜ Y)) := Mor.pair σ w
  let hQ1 : ((q1Proj ∘ Mor.fst) ∘ m) ≅ (qP1 ∘ x) :=
    Protop.Proof.ass q1Proj Mor.fst m ⟫ Proof.compCongR q1Proj (Protop.Proof.pair1 σ w) ⟫
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 _ _
  let hQ2 : ((q2Proj ∘ Mor.fst) ∘ m) ≅ (qP2 ∘ y) :=
    Protop.Proof.ass q2Proj Mor.fst m ⟫ Proof.compCongR q2Proj (Protop.Proof.pair1 σ w) ⟫
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _
  let hZ : ((zProj ∘ Mor.fst) ∘ m) ≅ (f ∘ w) :=
    Protop.Proof.ass zProj Mor.fst m ⟫ Proof.compCongR zProj (Protop.Proof.pair1 σ w) ⟫ Protop.Proof.pair2 _ _
  let hw : (Mor.snd ∘ m) ≅ w := Protop.Proof.pair2 σ w
  let hx : ((Mor.fst ∘ Mor.snd) ∘ m) ≅ x :=
    Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst hw ⟫ Protop.Proof.pair1 x y
  let hy : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ y :=
    Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd hw ⟫ Protop.Proof.pair2 x y
  let sub : (body ∘ m) ≅
      ((((qP1 ∘ x) =ₜ (qP1 ∘ x)) ∧ₜ ((qP2 ∘ y) =ₜ (qP2 ∘ y))) ∧ₜ ((f ∘ w) =ₜ (f ∘ w))) :=
    andSubst m _ _ ⟫
    andCong
      (andSubst m _ _ ⟫ andCong
        (eqSubstMap m (q1Proj ∘ Mor.fst) (qP1 ∘ (Mor.fst ∘ Mor.snd)) ⟫
         eqCongTerm hQ1 (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR qP1 hx))
        (eqSubstMap m (q2Proj ∘ Mor.fst) (qP2 ∘ (Mor.snd ∘ Mor.snd)) ⟫
         eqCongTerm hQ2 (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR qP2 hy)))
      (eqSubstMap m (zProj ∘ Mor.fst) (f ∘ Mor.snd) ⟫
       eqCongTerm hZ (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f hw))
  existsIntroValidAt σ w
    (validCong (Protop.Proof.sym sub)
      (andIntroValid (andIntroValid (eqRefl (qP1 ∘ x)) (eqRefl (qP2 ∘ y))) (eqRefl (f ∘ w))))

private def quotEx2 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z) :
    Valid (existsₜ (quotRel2 E₁ E₂ f)) :=
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let R := quotRel2 E₁ E₂ f
  let hIn : Valid (R ∘ Mor.pair (qP1 ×ₘ qP2) f) :=
    validCong
      (Proof.compCongR R
        (Protop.Proof.pairCong (Protop.Proof.refl (qP1 ×ₘ qP2)) (Proof.compCongR f Proof.pairEta ⟫ Protop.Proof.rightId f)))
      (quotRel2ProjValid E₁ E₂ f Mor.fst Mor.snd)
  let hProj : Valid (existsₜ R ∘ (qP1 ×ₘ qP2)) :=
    existsIntroValidAt (qP1 ×ₘ qP2) f hIn
  quotInd2 E₁ E₂ (existsₜ R) hProj

private def quotUniq2 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    let R := quotRel2 E₁ E₂ f
    ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) :=
  Protop.Proof.delayFalse
    (fun () =>
      let Q₁ := quotOb E₁
      let Q₂ := quotOb E₂
      let QQZ := (Q₁ ×ₜ Q₂) ×ₜ Z
      let Δ := QQZ ×ₜ Z
      let qq : Δ ⟶ (Q₁ ×ₜ Q₂) := Mor.fst ∘ Mor.fst
      let q₁ : Δ ⟶ Q₁ := Mor.fst ∘ qq
      let q₂ : Δ ⟶ Q₂ := Mor.snd ∘ qq
      let z₁ : Δ ⟶ Z := Mor.snd ∘ Mor.fst
      let z₂ : Δ ⟶ Z := Mor.snd
      let qP1 := quotProj E₁
      let qP2 := quotProj E₂
      let R := quotRel2 E₁ E₂ f
      let q1QQZ : QQZ ⟶ Q₁ := Mor.fst ∘ Mor.fst
      let q2QQZ : QQZ ⟶ Q₂ := Mor.snd ∘ Mor.fst
      let θ : Pred Δ := (R ∘ Mor.pair qq z₁) ∧ₜ (R ∘ Mor.pair qq z₂)
      let unpack {θ' : Pred Δ} (z : Δ ⟶ Z) (h : θ' ⊢ₜ (R ∘ Mor.pair qq z)) :
          θ' ⊢ₜ existsₜ (Γ := Δ) (X := X ×ₜ Y)
            ((((q₁ ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
              ((q₂ ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
             ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
        let σ := Mor.pair qq z
        let body : Pred (QQZ ×ₜ (X ×ₜ Y)) :=
          (((q1QQZ ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
           ((q2QQZ ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
          ((Mor.snd ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
        let m := σ ×ₘ Mor.id (X := X ×ₜ Y)
        let hw : (Mor.snd ∘ m) ≅ (Mor.snd : (Δ ×ₜ (X ×ₜ Y)) ⟶ (X ×ₜ Y)) :=
          Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
        let sub : (body ∘ m) ≅
            ((((q₁ ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
              ((q₂ ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
             ((z ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
          andSubst m _ _ ⟫
          andCong
            (andSubst m _ _ ⟫ andCong
              (eqSubstMap m (q1QQZ ∘ Mor.fst) (qP1 ∘ (Mor.fst ∘ Mor.snd)) ⟫
               eqCongTerm
                 (Protop.Proof.ass q1QQZ Mor.fst m ⟫ Proof.compCongR q1QQZ (Proof.fstProdMap σ Mor.id) ⟫
                  Protop.Proof.sym (Protop.Proof.ass q1QQZ σ Mor.fst) ⟫
                  Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 qq z)) Mor.fst)
                 (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR qP1 (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst hw)))
              (eqSubstMap m (q2QQZ ∘ Mor.fst) (qP2 ∘ (Mor.snd ∘ Mor.snd)) ⟫
               eqCongTerm
                 (Protop.Proof.ass q2QQZ Mor.fst m ⟫ Proof.compCongR q2QQZ (Proof.fstProdMap σ Mor.id) ⟫
                  Protop.Proof.sym (Protop.Proof.ass q2QQZ σ Mor.fst) ⟫
                  Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 qq z)) Mor.fst)
                 (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR qP2 (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd hw))))
            (eqSubstMap m (Mor.snd ∘ Mor.fst) (f ∘ Mor.snd) ⟫
             eqCongTerm
               (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
                Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 qq z) Mor.fst)
               (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f hw))
        entailsCong (Protop.Proof.refl θ') (existsSubst σ body ⟫ existsCong sub) h
      let ex1 := unpack z₁ (andElim1 _ _)
      let ex2 := unpack z₂ (andElim2 _ _)
      let hRelOfEq1 := quotRelOfProjEq E₁
      let hRelOfEq2 := quotRelOfProjEq E₂
      existsElimCtx ex1
        (let C₁ := Δ ×ₜ (X ×ₜ Y)
         let ex2Pull : (θ ∘ Mor.fst) ∧ₜ _ ⊢ₜ existsₜ (Γ := C₁) (X := X ×ₜ Y)
             (((((q₁ ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
               (((q₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
              (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
           let φ2 : Pred (Δ ×ₜ (X ×ₜ Y)) :=
             (((q₁ ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
              ((q₂ ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
             ((z₂ ∘ Mor.fst) =ₜ (f ∘ Mor.snd))
           let m : (C₁ ×ₜ (X ×ₜ Y)) ⟶ (Δ ×ₜ (X ×ₜ Y)) := Mor.fst ×ₘ Mor.id
           let hw : (Mor.snd ∘ m) ≅ (Mor.snd : (C₁ ×ₜ (X ×ₜ Y)) ⟶ (X ×ₜ Y)) :=
             Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd
           let subEq : (existsₜ φ2 ∘ Mor.fst) ≅ existsₜ (Γ := C₁) (X := X ×ₜ Y)
               (((((q₁ ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
                 (((q₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
                (((z₂ ∘ Mor.fst) ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :=
             existsSubst Mor.fst φ2 ⟫ existsCong
               (andSubst m _ _ ⟫ andCong
                 (andSubst m _ _ ⟫ andCong
                   (eqSubstMap m _ _ ⟫ eqCongTerm
                     (Protop.Proof.ass q₁ Mor.fst m ⟫ Proof.compCongR q₁ (Proof.fstProdMap Mor.fst Mor.id) ⟫
                      Protop.Proof.sym (Protop.Proof.ass q₁ Mor.fst Mor.fst))
                     (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR qP1 (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst hw)))
                   (eqSubstMap m _ _ ⟫ eqCongTerm
                     (Protop.Proof.ass q₂ Mor.fst m ⟫ Proof.compCongR q₂ (Proof.fstProdMap Mor.fst Mor.id) ⟫
                      Protop.Proof.sym (Protop.Proof.ass q₂ Mor.fst Mor.fst))
                     (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR qP2 (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd hw))))
                 (eqSubstMap m _ _ ⟫ eqCongTerm
                   (Protop.Proof.ass z₂ Mor.fst m ⟫ Proof.compCongR z₂ (Proof.fstProdMap Mor.fst Mor.id) ⟫
                    Protop.Proof.sym (Protop.Proof.ass z₂ Mor.fst Mor.fst))
                   (Protop.Proof.ass f Mor.snd m ⟫ Proof.compCongR f hw)))
           entailsCong (Protop.Proof.refl _) subEq (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst ex2))
         existsElimCtx ex2Pull
           (let C₂ := C₁ ×ₜ (X ×ₜ Y)
            let w₁ : C₂ ⟶ (X ×ₜ Y) := Mor.snd ∘ Mor.fst
            let w₂ : C₂ ⟶ (X ×ₜ Y) := Mor.snd
            let x₁ : C₂ ⟶ X := Mor.fst ∘ w₁
            let y₁ : C₂ ⟶ Y := Mor.snd ∘ w₁
            let x₂ : C₂ ⟶ X := Mor.fst ∘ w₂
            let y₂ : C₂ ⟶ Y := Mor.snd ∘ w₂
            let q₁'' : C₂ ⟶ Q₁ := (q₁ ∘ Mor.fst) ∘ Mor.fst
            let q₂'' : C₂ ⟶ Q₂ := (q₂ ∘ Mor.fst) ∘ Mor.fst
            let z₁'' : C₂ ⟶ Z := (z₁ ∘ Mor.fst) ∘ Mor.fst
            let z₂'' : C₂ ⟶ Z := (z₂ ∘ Mor.fst) ∘ Mor.fst
            let leftHyp := entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
            let hyp1Eq : _ ⊢ₜ (((q₁'' =ₜ (qP1 ∘ x₁)) ∧ₜ (q₂'' =ₜ (qP2 ∘ y₁))) ∧ₜ (z₁'' =ₜ (f ∘ w₁))) :=
              entailsCong (Protop.Proof.refl _)
                (andSubst Mor.fst _ _ ⟫ andCong
                  (andSubst Mor.fst _ _ ⟫ andCong
                    (eqSubstMap Mor.fst (q₁ ∘ Mor.fst) (qP1 ∘ (Mor.fst ∘ Mor.snd)) ⟫
                     eqCongTerm (Protop.Proof.refl q₁'')
                       (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.snd) Mor.fst ⟫ Proof.compCongR qP1 (Protop.Proof.ass Mor.fst Mor.snd Mor.fst)))
                    (eqSubstMap Mor.fst (q₂ ∘ Mor.fst) (qP2 ∘ (Mor.snd ∘ Mor.snd)) ⟫
                     eqCongTerm (Protop.Proof.refl q₂'')
                       (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.snd) Mor.fst ⟫ Proof.compCongR qP2 (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
                  (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (f ∘ Mor.snd) ⟫
                   eqCongTerm (Protop.Proof.refl z₁'') (Protop.Proof.ass f Mor.snd Mor.fst)))
                leftHyp
            let hQ1₁ := andElim1Ctx (andElim1Ctx hyp1Eq)
            let hQ2₁ := andElim2Ctx (andElim1Ctx hyp1Eq)
            let hZ1 := andElim2Ctx hyp1Eq
            let hQ1₂ := andElim1Ctx (andElim1Ctx (andElim2 _ _))
            let hQ2₂ := andElim2Ctx (andElim1Ctx (andElim2 _ _))
            let hZ2 := andElim2Ctx (andElim2 _ _)
            let σ₁ := Mor.pair x₁ x₂
            let hProjPull1 :=
              entailsTrans (eqTrans (eqSymm hQ1₁) hQ1₂)
                (entailsCong
                  (eqSubstMap σ₁ (qP1 ∘ Mor.fst) (qP1 ∘ Mor.snd) ⟫
                   eqCongTerm
                     (Protop.Proof.ass qP1 Mor.fst σ₁ ⟫ Proof.compCongR qP1 (Protop.Proof.pair1 x₁ x₂))
                     (Protop.Proof.ass qP1 Mor.snd σ₁ ⟫ Proof.compCongR qP1 (Protop.Proof.pair2 x₁ x₂)))
                  (Protop.Proof.refl _)
                  (entailsSubst σ₁ hRelOfEq1))
            let τ₁ : C₂ ⟶ ((X ×ₜ X) ×ₜ Y) := Mor.pair σ₁ y₁
            let hF12 : _ ⊢ₜ ((f ∘ Mor.pair x₁ y₁) =ₜ (f ∘ Mor.pair x₂ y₁)) :=
              entailsTrans hProjPull1
                (entailsCong
                  (Protop.Proof.ass E₁.rel Mor.fst τ₁ ⟫ Proof.compCongR E₁.rel (Protop.Proof.pair1 σ₁ y₁))
                  (eqSubstMap τ₁ (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ⟫
                   eqCongTerm
                     (Protop.Proof.ass f (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) τ₁ ⟫
                      Proof.compCongR f
                        (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd τ₁ ⟫
                         Protop.Proof.pairCong
                           (Protop.Proof.ass Mor.fst Mor.fst τ₁ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ₁ y₁) ⟫ Protop.Proof.pair1 x₁ x₂)
                           (Protop.Proof.pair2 σ₁ y₁)))
                     (Protop.Proof.ass f (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) τ₁ ⟫
                      Proof.compCongR f
                        (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd τ₁ ⟫
                         Protop.Proof.pairCong
                           (Protop.Proof.ass Mor.snd Mor.fst τ₁ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ₁ y₁) ⟫ Protop.Proof.pair2 x₁ x₂)
                           (Protop.Proof.pair2 σ₁ y₁))))
                  (entailsSubst τ₁ hResp₁))
            let σ₂ := Mor.pair y₁ y₂
            let hProjPull2 :=
              entailsTrans (eqTrans (eqSymm hQ2₁) hQ2₂)
                (entailsCong
                  (eqSubstMap σ₂ (qP2 ∘ Mor.fst) (qP2 ∘ Mor.snd) ⟫
                   eqCongTerm
                     (Protop.Proof.ass qP2 Mor.fst σ₂ ⟫ Proof.compCongR qP2 (Protop.Proof.pair1 y₁ y₂))
                     (Protop.Proof.ass qP2 Mor.snd σ₂ ⟫ Proof.compCongR qP2 (Protop.Proof.pair2 y₁ y₂)))
                  (Protop.Proof.refl _)
                  (entailsSubst σ₂ hRelOfEq2))
            let τ₂ : C₂ ⟶ (X ×ₜ (Y ×ₜ Y)) := Mor.pair x₂ σ₂
            let hF23 : _ ⊢ₜ ((f ∘ Mor.pair x₂ y₁) =ₜ (f ∘ Mor.pair x₂ y₂)) :=
              entailsTrans hProjPull2
                (entailsCong
                  (Protop.Proof.ass E₂.rel Mor.snd τ₂ ⟫ Proof.compCongR E₂.rel (Protop.Proof.pair2 x₂ σ₂))
                  (eqSubstMap τ₂ (f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) ⟫
                   eqCongTerm
                     (Protop.Proof.ass f (Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) τ₂ ⟫
                      Proof.compCongR f
                        (Protop.Proof.pairComp Mor.fst (Mor.fst ∘ Mor.snd) τ₂ ⟫
                         Protop.Proof.pairCong (Protop.Proof.pair1 x₂ σ₂)
                           (Protop.Proof.ass Mor.fst Mor.snd τ₂ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 x₂ σ₂) ⟫ Protop.Proof.pair1 y₁ y₂)))
                     (Protop.Proof.ass f (Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) τ₂ ⟫
                      Proof.compCongR f
                        (Protop.Proof.pairComp Mor.fst (Mor.snd ∘ Mor.snd) τ₂ ⟫
                         Protop.Proof.pairCong (Protop.Proof.pair1 x₂ σ₂)
                           (Protop.Proof.ass Mor.snd Mor.snd τ₂ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 x₂ σ₂) ⟫ Protop.Proof.pair2 y₁ y₂))))
                  (entailsSubst τ₂ hResp₂))
            let hwEta (w : C₂ ⟶ (X ×ₜ Y)) : (f ∘ Mor.pair (Mor.fst ∘ w) (Mor.snd ∘ w)) ≅ (f ∘ w) :=
              Proof.compCongR f (Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd w) ⟫ Proof.compCongL Proof.pairEta w ⟫ Protop.Proof.leftId w)
            let hFEq : _ ⊢ₜ ((f ∘ w₁) =ₜ (f ∘ w₂)) :=
              entailsCong (Protop.Proof.refl _) (eqCongTerm (hwEta w₁) (hwEta w₂)) (eqTrans hF12 hF23)
            let hZEq : _ ⊢ₜ (z₁'' =ₜ z₂'') := eqTrans hZ1 (eqTrans hFEq (eqSymm hZ2))
            entailsCong (Protop.Proof.refl _)
              (Protop.Proof.sym (eqSubstMap Mor.fst (z₁ ∘ Mor.fst) (z₂ ∘ Mor.fst)) ⟫
               Proof.compCongL (Protop.Proof.sym (eqSubstMap Mor.fst z₁ z₂)) Mor.fst)
              hZEq)))
    (by dsimp only; exact existsElimCtx_extEq _ _)

private def quotLift2Stage1 {X Y Z : Ob} (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotOb E₂ ×ₜ X) ⟶ Z :=
  quotLiftParam E₂ f hResp₂ ∘ swap

private def quotLift2Stage1Beta {X Y Z : Ob} (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotLift2Stage1 E₂ f hResp₂ ∘ (quotProj E₂ ×ₘ Mor.id (X := X))) ≅ (f ∘ swap) :=
  Protop.Proof.ass (quotLiftParam E₂ f hResp₂) swap (quotProj E₂ ×ₘ Mor.id (X := X)) ⟫
  Proof.compCongR (quotLiftParam E₂ f hResp₂) (prodMapSwap (quotProj E₂) (Mor.id (X := X))) ⟫
  Protop.Proof.sym (Protop.Proof.ass (quotLiftParam E₂ f hResp₂) (Mor.id (X := X) ×ₘ quotProj E₂) swap) ⟫
  Proof.compCongL (quotBetaParam E₂ f hResp₂) swap

private def quotLift2Resp1 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (E₁.rel ∘ Mor.snd : Pred (quotOb E₂ ×ₜ (X ×ₜ X))) ⊢ₜ
      ((quotLift2Stage1 E₂ f hResp₂ ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (quotLift2Stage1 E₂ f hResp₂ ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) :=
  let g₁ := quotLiftParam E₂ f hResp₂
  let g₁' := quotLift2Stage1 E₂ f hResp₂
  let qP2 := quotProj E₂
  let ρ : Pred (quotOb E₂ ×ₜ (X ×ₜ X)) :=
    (E₁.rel ∘ Mor.snd) ⇒ₜ
      ((g₁' ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (g₁' ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))
  let σSwap : ((X ×ₜ X) ×ₜ quotOb E₂) ⟶ (quotOb E₂ ×ₜ (X ×ₜ X)) := swap
  let idq := Mor.id (X := X ×ₜ X) ×ₘ qP2
  let m : ((X ×ₜ X) ×ₜ Y) ⟶ (quotOb E₂ ×ₜ (X ×ₜ X)) := σSwap ∘ idq
  let eqAnt : ((E₁.rel ∘ Mor.snd) ∘ m) ≅ (E₁.rel ∘ Mor.fst) :=
    Protop.Proof.ass E₁.rel Mor.snd m ⟫
    Proof.compCongR E₁.rel
      (Protop.Proof.sym (Protop.Proof.ass Mor.snd σSwap idq) ⟫
       Proof.compCongL (Protop.Proof.pair2 Mor.snd Mor.fst) idq ⟫
       Proof.fstProdMap (Mor.id (X := X ×ₜ X)) qP2 ⟫
       Protop.Proof.leftId Mor.fst)
  let mkSelEq (sel : (X ×ₜ X) ⟶ X) :
      ((g₁' ∘ Mor.pair Mor.fst (sel ∘ Mor.snd)) ∘ m) ≅ (f ∘ Mor.pair (sel ∘ Mor.fst) Mor.snd) :=
    let pFst : (Mor.fst ∘ m) ≅ (qP2 ∘ Mor.snd) :=
      Protop.Proof.sym (Protop.Proof.ass Mor.fst σSwap idq) ⟫
      Proof.compCongL (Protop.Proof.pair1 Mor.snd Mor.fst) idq ⟫
      Proof.sndProdMap (Mor.id (X := X ×ₜ X)) qP2
    let pSnd : ((sel ∘ Mor.snd) ∘ m) ≅ (sel ∘ Mor.fst) :=
      Protop.Proof.ass sel Mor.snd m ⟫
      Proof.compCongR sel
        (Protop.Proof.sym (Protop.Proof.ass Mor.snd σSwap idq) ⟫
         Proof.compCongL (Protop.Proof.pair2 Mor.snd Mor.fst) idq ⟫
         Proof.fstProdMap (Mor.id (X := X ×ₜ X)) qP2 ⟫
         Protop.Proof.leftId Mor.fst)
    let inner := Mor.pair (sel ∘ Mor.fst) Mor.snd
    let eqSwapPair : (swap ∘ (Mor.pair Mor.fst (sel ∘ Mor.snd) ∘ m)) ≅ ((Mor.id (X := X) ×ₘ qP2) ∘ inner) :=
      Proof.compCongR swap (Protop.Proof.pairComp Mor.fst (sel ∘ Mor.snd) m ⟫ Protop.Proof.pairCong pFst pSnd) ⟫
      Proof.swapPair (qP2 ∘ Mor.snd) (sel ∘ Mor.fst) ⟫
      Protop.Proof.sym
        (Proof.prodMapPair (Mor.id (X := X)) qP2 (sel ∘ Mor.fst) Mor.snd ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId _) (Protop.Proof.refl _))
    Protop.Proof.ass g₁' _ m ⟫
    Protop.Proof.ass g₁ swap _ ⟫
    Proof.compCongR g₁ eqSwapPair ⟫
    Protop.Proof.sym (Protop.Proof.ass g₁ (Mor.id (X := X) ×ₘ qP2) inner) ⟫
    Proof.compCongL (quotBetaParam E₂ f hResp₂) inner
  let eqSub : (((E₁.rel ∘ Mor.fst) ⇒ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))) ≅
      ((ρ ∘ σSwap) ∘ idq) :=
    Protop.Proof.sym
      (Protop.Proof.ass ρ σSwap idq ⟫
       impSubst m _ _ ⟫
       impCong eqAnt (eqSubstMap m _ _ ⟫ eqCongTerm (mkSelEq Mor.fst) (mkSelEq Mor.snd)))
  let hValidSwap : Valid (ρ ∘ σSwap) :=
    quotIndParam (P := X ×ₜ X) E₂ (ρ ∘ σSwap) (validCong eqSub (impIntroValid hResp₁))
  let hValid : Valid ρ :=
    validCong
      (Protop.Proof.ass ρ σSwap swap ⟫ Proof.compCongR ρ Proof.swapSwap ⟫ Protop.Proof.rightId ρ)
      (validSubst (swap (X := quotOb E₂) (Y := X ×ₜ X)) hValidSwap)
  entailsOfImpValid hValid

def quotLift2 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotOb E₁ ×ₜ quotOb E₂) ⟶ Z :=
  quotLiftParam E₁ (quotLift2Stage1 E₂ f hResp₂) (quotLift2Resp1 E₁ E₂ f hResp₁ hResp₂) ∘ swap

def quotBeta2 {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotLift2 E₁ E₂ f hResp₁ hResp₂ ∘ (quotProj E₁ ×ₘ quotProj E₂)) ≅ f :=
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let g₁' := quotLift2Stage1 E₂ f hResp₂
  let h₁ := quotLift2Resp1 E₁ E₂ f hResp₁ hResp₂
  let g := quotLiftParam E₁ g₁' h₁
  let eqFactor : ((qP2 ×ₘ qP1) ∘ swap) ≅ (((Mor.id (X := quotOb E₂) ×ₘ qP1) ∘ (qP2 ×ₘ Mor.id (X := X))) ∘ swap) :=
    Proof.compCongL (Protop.Proof.sym (prodMapIdL qP2 qP1)) swap
  Protop.Proof.ass g swap (qP1 ×ₘ qP2) ⟫
  Proof.compCongR g (prodMapSwap qP1 qP2 ⟫ eqFactor) ⟫
  Protop.Proof.sym (Protop.Proof.ass g ((Mor.id (X := quotOb E₂) ×ₘ qP1) ∘ (qP2 ×ₘ Mor.id (X := X))) swap) ⟫
  Proof.compCongL
    (Protop.Proof.sym (Protop.Proof.ass g (Mor.id (X := quotOb E₂) ×ₘ qP1) (qP2 ×ₘ Mor.id (X := X))) ⟫
     Proof.compCongL (quotBetaParam E₁ g₁' h₁) (qP2 ×ₘ Mor.id (X := X)) ⟫
     quotLift2Stage1Beta E₂ f hResp₂)
    swap ⟫
  Protop.Proof.ass f swap swap ⟫
  Proof.compCongR f Proof.swapSwap ⟫
  Protop.Proof.rightId f

def quotPred2 {X Y : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (P : Pred (X ×ₜ Y)) :
    Pred (quotOb E₁ ×ₜ quotOb E₂) :=
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  existsₜ (Γ := quotOb E₁ ×ₜ quotOb E₂) (X := X ×ₜ Y)
    ((((Mor.fst ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
      ((Mor.snd ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
     (P ∘ Mor.snd))

def quotPred2Beta {X Y : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (P : Pred (X ×ₜ Y))
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (P ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((P ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (P ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotPred2 E₁ E₂ P ∘ (quotProj E₁ ×ₘ quotProj E₂)) ≅ P :=
  let Δ := X ×ₜ Y
  let qP1 := quotProj E₁
  let qP2 := quotProj E₂
  let q12 := qP1 ×ₘ qP2
  let body : Pred ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Δ) :=
    (((Mor.fst ∘ Mor.fst) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
     ((Mor.snd ∘ Mor.fst) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
    (P ∘ Mor.snd)
  let body' : Pred (Δ ×ₜ Δ) :=
    (((qP1 ∘ (Mor.fst ∘ Mor.fst)) =ₜ (qP1 ∘ (Mor.fst ∘ Mor.snd))) ∧ₜ
     ((qP2 ∘ (Mor.snd ∘ Mor.fst)) =ₜ (qP2 ∘ (Mor.snd ∘ Mor.snd)))) ∧ₜ
    (P ∘ Mor.snd)
  let m : (Δ ×ₜ Δ) ⟶ ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ Δ) := q12 ×ₘ Mor.id
  let hw : (Mor.snd ∘ m) ≅ (Mor.snd : (Δ ×ₜ Δ) ⟶ Δ) :=
    Proof.sndProdMap q12 Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let subEq : (quotPred2 E₁ E₂ P ∘ q12) ≅ existsₜ body' :=
    existsSubst q12 body ⟫
    existsCong
      (andSubst m _ _ ⟫ andCong
        (andSubst m _ _ ⟫ andCong
          (eqSubstMap m (Mor.fst ∘ Mor.fst) (qP1 ∘ (Mor.fst ∘ Mor.snd)) ⟫
           eqCongTerm
             (Protop.Proof.ass Mor.fst Mor.fst m ⟫
              Proof.compCongR Mor.fst (Proof.fstProdMap q12 Mor.id) ⟫
              Protop.Proof.sym (Protop.Proof.ass Mor.fst q12 Mor.fst) ⟫
              Proof.compCongL (Proof.fstProdMap qP1 qP2) Mor.fst ⟫
              Protop.Proof.ass qP1 Mor.fst Mor.fst)
             (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.snd) m ⟫
              Proof.compCongR qP1 (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst hw)))
          (eqSubstMap m (Mor.snd ∘ Mor.fst) (qP2 ∘ (Mor.snd ∘ Mor.snd)) ⟫
           eqCongTerm
             (Protop.Proof.ass Mor.snd Mor.fst m ⟫
              Proof.compCongR Mor.snd (Proof.fstProdMap q12 Mor.id) ⟫
              Protop.Proof.sym (Protop.Proof.ass Mor.snd q12 Mor.fst) ⟫
              Proof.compCongL (Proof.sndProdMap qP1 qP2) Mor.fst ⟫
              Protop.Proof.ass qP2 Mor.snd Mor.fst)
             (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.snd) m ⟫
              Proof.compCongR qP2 (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd hw))))
        (Protop.Proof.ass P Mor.snd m ⟫ Proof.compCongR P hw))
  let idPair : Δ ⟶ (Δ ×ₜ Δ) := Mor.pair Mor.id Mor.id
  let hPId : (P ∘ (Mor.snd ∘ idPair)) ≅ P :=
    Proof.compCongR P (Protop.Proof.pair2 (Mor.id (X := Δ)) Mor.id) ⟫ Protop.Proof.rightId P
  let hBwdSub : (body' ∘ idPair) ≅
      ((((qP1 ∘ Mor.fst) =ₜ (qP1 ∘ Mor.fst)) ∧ₜ ((qP2 ∘ Mor.snd) =ₜ (qP2 ∘ Mor.snd))) ∧ₜ P) :=
    andSubst idPair _ _ ⟫ andCong
      (andSubst idPair _ _ ⟫ andCong
        (eqSubstMap idPair (qP1 ∘ (Mor.fst ∘ Mor.fst)) (qP1 ∘ (Mor.fst ∘ Mor.snd)) ⟫
         eqCongTerm
           (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.fst) idPair ⟫
            Proof.compCongR qP1 (Protop.Proof.ass Mor.fst Mor.fst idPair ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.fst))
           (Protop.Proof.ass qP1 (Mor.fst ∘ Mor.snd) idPair ⟫
            Proof.compCongR qP1 (Protop.Proof.ass Mor.fst Mor.snd idPair ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.fst)))
        (eqSubstMap idPair (qP2 ∘ (Mor.snd ∘ Mor.fst)) (qP2 ∘ (Mor.snd ∘ Mor.snd)) ⟫
         eqCongTerm
           (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.fst) idPair ⟫
            Proof.compCongR qP2 (Protop.Proof.ass Mor.snd Mor.fst idPair ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.snd))
           (Protop.Proof.ass qP2 (Mor.snd ∘ Mor.snd) idPair ⟫
            Proof.compCongR qP2 (Protop.Proof.ass Mor.snd Mor.snd idPair ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.snd))))
      (Protop.Proof.ass P Mor.snd idPair ⟫ hPId)
  let hBwdEx : P ⊢ₜ existsₜ body' :=
    existsIntroCtx (Mor.id (X := Δ))
      (entailsCong (Protop.Proof.refl P) (Protop.Proof.sym hBwdSub)
        (andIntro (andIntro (eqReflEntails P _) (eqReflEntails P _)) (entailsRefl P)))
  let hBwd : P ⊢ₜ (quotPred2 E₁ E₂ P ∘ q12) :=
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym subEq) hBwdEx
  let hStep : ((existsₜ body' ∘ Mor.fst) ∧ₜ body') ⊢ₜ (P ∘ Mor.fst) :=
    let ant := (existsₜ body' ∘ (Mor.fst : (Δ ×ₜ Δ) ⟶ Δ)) ∧ₜ body'
    let w₁ : (Δ ×ₜ Δ) ⟶ Δ := Mor.fst
    let w₂ : (Δ ×ₜ Δ) ⟶ Δ := Mor.snd
    let x₁ : (Δ ×ₜ Δ) ⟶ X := Mor.fst ∘ w₁
    let y₁ : (Δ ×ₜ Δ) ⟶ Y := Mor.snd ∘ w₁
    let x₂ : (Δ ×ₜ Δ) ⟶ X := Mor.fst ∘ w₂
    let y₂ : (Δ ×ₜ Δ) ⟶ Y := Mor.snd ∘ w₂
    let hBody := andElim2 (existsₜ body' ∘ (Mor.fst : (Δ ×ₜ Δ) ⟶ Δ)) body'
    let hQ1 := andElim1Ctx (andElim1Ctx hBody)
    let hQ2 := andElim2Ctx (andElim1Ctx hBody)
    let hPw2 := andElim2Ctx hBody
    let σ₁ := Mor.pair x₁ x₂
    let hProjPull1 :=
      entailsTrans hQ1
        (entailsCong
          (eqSubstMap σ₁ (qP1 ∘ Mor.fst) (qP1 ∘ Mor.snd) ⟫
           eqCongTerm
             (Protop.Proof.ass qP1 Mor.fst σ₁ ⟫ Proof.compCongR qP1 (Protop.Proof.pair1 x₁ x₂))
             (Protop.Proof.ass qP1 Mor.snd σ₁ ⟫ Proof.compCongR qP1 (Protop.Proof.pair2 x₁ x₂)))
          (Protop.Proof.refl _)
          (entailsSubst σ₁ (quotRelOfProjEq E₁)))
    let τ₁ : (Δ ×ₜ Δ) ⟶ ((X ×ₜ X) ×ₜ Y) := Mor.pair σ₁ y₁
    let hF12 : ant ⊢ₜ ((P ∘ Mor.pair x₁ y₁) =ₜ (P ∘ Mor.pair x₂ y₁)) :=
      entailsTrans hProjPull1
        (entailsCong
          (Protop.Proof.ass E₁.rel Mor.fst τ₁ ⟫ Proof.compCongR E₁.rel (Protop.Proof.pair1 σ₁ y₁))
          (eqSubstMap τ₁ (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (P ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ⟫
           eqCongTerm
             (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) τ₁ ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd τ₁ ⟫
                 Protop.Proof.pairCong
                   (Protop.Proof.ass Mor.fst Mor.fst τ₁ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ₁ y₁) ⟫ Protop.Proof.pair1 x₁ x₂)
                   (Protop.Proof.pair2 σ₁ y₁)))
             (Protop.Proof.ass P (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) τ₁ ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd τ₁ ⟫
                 Protop.Proof.pairCong
                   (Protop.Proof.ass Mor.snd Mor.fst τ₁ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ₁ y₁) ⟫ Protop.Proof.pair2 x₁ x₂)
                   (Protop.Proof.pair2 σ₁ y₁))))
          (entailsSubst τ₁ hResp₁))
    let σ₂ := Mor.pair y₁ y₂
    let hProjPull2 :=
      entailsTrans hQ2
        (entailsCong
          (eqSubstMap σ₂ (qP2 ∘ Mor.fst) (qP2 ∘ Mor.snd) ⟫
           eqCongTerm
             (Protop.Proof.ass qP2 Mor.fst σ₂ ⟫ Proof.compCongR qP2 (Protop.Proof.pair1 y₁ y₂))
             (Protop.Proof.ass qP2 Mor.snd σ₂ ⟫ Proof.compCongR qP2 (Protop.Proof.pair2 y₁ y₂)))
          (Protop.Proof.refl _)
          (entailsSubst σ₂ (quotRelOfProjEq E₂)))
    let τ₂ : (Δ ×ₜ Δ) ⟶ (X ×ₜ (Y ×ₜ Y)) := Mor.pair x₂ σ₂
    let hF23 : ant ⊢ₜ ((P ∘ Mor.pair x₂ y₁) =ₜ (P ∘ Mor.pair x₂ y₂)) :=
      entailsTrans hProjPull2
        (entailsCong
          (Protop.Proof.ass E₂.rel Mor.snd τ₂ ⟫ Proof.compCongR E₂.rel (Protop.Proof.pair2 x₂ σ₂))
          (eqSubstMap τ₂ (P ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) (P ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) ⟫
           eqCongTerm
             (Protop.Proof.ass P (Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) τ₂ ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp Mor.fst (Mor.fst ∘ Mor.snd) τ₂ ⟫
                 Protop.Proof.pairCong (Protop.Proof.pair1 x₂ σ₂)
                   (Protop.Proof.ass Mor.fst Mor.snd τ₂ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 x₂ σ₂) ⟫ Protop.Proof.pair1 y₁ y₂)))
             (Protop.Proof.ass P (Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) τ₂ ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp Mor.fst (Mor.snd ∘ Mor.snd) τ₂ ⟫
                 Protop.Proof.pairCong (Protop.Proof.pair1 x₂ σ₂)
                   (Protop.Proof.ass Mor.snd Mor.snd τ₂ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 x₂ σ₂) ⟫ Protop.Proof.pair2 y₁ y₂))))
          (entailsSubst τ₂ hResp₂))
    let hwEta (w : (Δ ×ₜ Δ) ⟶ Δ) : (P ∘ Mor.pair (Mor.fst ∘ w) (Mor.snd ∘ w)) ≅ (P ∘ w) :=
      Proof.compCongR P (Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd w) ⟫ Proof.compCongL Proof.pairEta w ⟫ Protop.Proof.leftId w)
    let hPEq : ant ⊢ₜ ((P ∘ w₁) =ₜ (P ∘ w₂)) :=
      entailsCong (Protop.Proof.refl _) (eqCongTerm (hwEta w₁) (hwEta w₂)) (eqTrans hF12 hF23)
    let eqPW : ((P ∘ w₁) ∘ compInc ant) ≅ ((P ∘ w₂) ∘ compInc ant) :=
      proofOfEq (validCong (eqSubstMap (compInc ant) (P ∘ w₁) (P ∘ w₂)) hPEq)
    validCong (Protop.Proof.sym eqPW) hPw2
  let hFwdEx : existsₜ body' ⊢ₜ P :=
    existsElimCtx (entailsRefl (existsₜ body')) hStep
  let hFwd : (quotPred2 E₁ E₂ P ∘ q12) ⊢ₜ P :=
    entailsCong (Protop.Proof.sym subEq) (Protop.Proof.refl P) hFwdEx
  entailsAntisym hFwd hBwd

-- ============================================================
-- 4. General Coequalizers
-- ============================================================

def isEquivPred (X : Ob) : Pred (Ob.omega ^ₜ (X ×ₜ X)) :=
  mb[ E : Ob.omega ^ₜ (X ×ₜ X) ⊢
    (∀ x : X, (x, x) ∈ E) ∧
    (∀ x : X, ∀ y : X, (x, y) ∈ E ⇒ (y, x) ∈ E) ∧
    (∀ x : X, ∀ y : X, ∀ z : X, (x, y) ∈ E ∧ (y, z) ∈ E ⇒ (x, z) ∈ E) ]

def containsGen {R X : Ob} (r₁ r₂ : R ⟶ X) : Pred (Ob.omega ^ₜ (X ×ₜ X)) :=
  mb[ E : Ob.omega ^ₜ (X ×ₜ X) ⊢ ∀ r : R, ($(r₁)(r), $(r₂)(r)) ∈ E ]

def equivClosureRel {R X : Ob} (r₁ r₂ : R ⟶ X) : Pred (X ×ₜ X) :=
  mb[ p : X ×ₜ X ⊢
    ∀ E : Ob.omega ^ₜ (X ×ₜ X), $(isEquivPred X)(E) ∧ $(containsGen r₁ r₂)(E) ⇒ p ∈ E ]

def equivClosureElim {Γ R X : Ob} {θ : Pred Γ} (r₁ r₂ : R ⟶ X)
    {p : Γ ⟶ (X ×ₜ X)} (hRel : θ ⊢ₜ (equivClosureRel r₁ r₂ ∘ p))
    (E : Γ ⟶ (Ob.omega ^ₜ (X ×ₜ X)))
    (hEq : θ ⊢ₜ (isEquivPred X ∘ E))
    (hGen : θ ⊢ₜ (containsGen r₁ r₂ ∘ E)) :
    θ ⊢ₜ (p ∈ₜ E) :=
  let P := Ob.omega ^ₜ (X ×ₜ X)
  let rawBody : Pred ((X ×ₜ X) ×ₜ P) :=
    ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd)) ⇒ₜ (Mor.fst ∈ₜ Mor.snd)
  let hAll : θ ⊢ₜ forallₜ (rawBody ∘ (p ×ₘ Mor.id)) :=
    entailsCong (Protop.Proof.refl θ) (forallSubst p rawBody) hRel
  let m := (p ×ₘ Mor.id (X := P)) ∘ Mor.pair Mor.id E
  let hp : (Mor.fst ∘ m) ≅ p :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (p ×ₘ Mor.id) (Mor.pair Mor.id E)) ⟫
    Proof.compCongL (Proof.fstProdMap p Mor.id) (Mor.pair Mor.id E) ⟫
    Protop.Proof.ass p Mor.fst (Mor.pair Mor.id E) ⟫
    Proof.compCongR p (Protop.Proof.pair1 Mor.id E) ⟫
    Protop.Proof.rightId p
  let hE : (Mor.snd ∘ m) ≅ E :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (p ×ₘ Mor.id) (Mor.pair Mor.id E)) ⟫
    Proof.compCongL (Proof.sndProdMap p Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Mor.pair Mor.id E) ⟫
    Protop.Proof.pair2 Mor.id E
  let subEq : ((rawBody ∘ (p ×ₘ Mor.id)) ∘ Mor.pair Mor.id E) ≅
      (((isEquivPred X ∘ E) ∧ₜ (containsGen r₁ r₂ ∘ E)) ⇒ₜ (p ∈ₜ E)) :=
    Protop.Proof.ass rawBody (p ×ₘ Mor.id) (Mor.pair Mor.id E) ⟫
    impSubst m _ _ ⟫
    impCong
      (andSubst m _ _ ⟫ andCong
        (Protop.Proof.ass (isEquivPred X) Mor.snd m ⟫ Proof.compCongR (isEquivPred X) hE)
        (Protop.Proof.ass (containsGen r₁ r₂) Mor.snd m ⟫ Proof.compCongR (containsGen r₁ r₂) hE))
      (memSubst m Mor.fst Mor.snd ⟫ memCong hp hE)
  let helim : θ ⊢ₜ (((isEquivPred X ∘ E) ∧ₜ (containsGen r₁ r₂ ∘ E)) ⇒ₜ (p ∈ₜ E)) :=
    entailsCong (Protop.Proof.refl θ) subEq (forallElim hAll E)
  impElim helim (andIntro hEq hGen)

def equivClosureIntro {Γ R X : Ob} {θ : Pred Γ} (r₁ r₂ : R ⟶ X)
    (p : Γ ⟶ (X ×ₜ X))
    (h : ((θ ∘ Mor.fst) ∧ₜ ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd))) ⊢ₜ
         ((p ∘ Mor.fst) ∈ₜ Mor.snd)) :
    θ ⊢ₜ (equivClosureRel r₁ r₂ ∘ p) :=
  let P := Ob.omega ^ₜ (X ×ₜ X)
  let rawBody : Pred ((X ×ₜ X) ×ₜ P) :=
    ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd)) ⇒ₜ (Mor.fst ∈ₜ Mor.snd)
  let m := p ×ₘ Mor.id (X := P)
  let sub : (rawBody ∘ m) ≅
      (((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd)) ⇒ₜ ((p ∘ Mor.fst) ∈ₜ Mor.snd)) :=
    impSubst m _ _ ⟫
    impCong
      (andSubst m _ _ ⟫ andCong
        (Protop.Proof.ass (isEquivPred X) Mor.snd m ⟫ Proof.compCongR (isEquivPred X) (Proof.sndProdMap p Mor.id ⟫ Protop.Proof.leftId Mor.snd))
        (Protop.Proof.ass (containsGen r₁ r₂) Mor.snd m ⟫ Proof.compCongR (containsGen r₁ r₂) (Proof.sndProdMap p Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
      (memSubst m Mor.fst Mor.snd ⟫ memCong (Proof.fstProdMap p Mor.id) (Proof.sndProdMap p Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (forallSubst p rawBody))
    (forallIntro (entailsCong (Protop.Proof.refl (θ ∘ Mor.fst)) (Protop.Proof.sym sub) (impIntro h)))

private def stepBack {Γ A B : Ob} (σ : Γ ⟶ A) (t : Γ ⟶ B) :
    (Mor.fst ∘ ((σ ×ₘ Mor.id (X := B)) ∘ Mor.pair Mor.id t)) ≅ σ :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) _) ⟫
  Proof.compCongL (Proof.fstProdMap σ Mor.id) _ ⟫
  Protop.Proof.ass σ Mor.fst _ ⟫
  Proof.compCongR σ (Protop.Proof.pair1 Mor.id t) ⟫
  Protop.Proof.rightId σ

private def stepHere {Γ A B : Ob} (σ : Γ ⟶ A) (t : Γ ⟶ B) :
    (Mor.snd ∘ ((σ ×ₘ Mor.id (X := B)) ∘ Mor.pair Mor.id t)) ≅ t :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd (σ ×ₘ Mor.id) _) ⟫
  Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
  Protop.Proof.pair2 Mor.id t

def equivClosure {R X : Ob} (r₁ r₂ : R ⟶ X) : EquivRel X where
  rel := equivClosureRel r₁ r₂
  refl := by
    refine validOfTtEntails (equivClosureIntro r₁ r₂ (diag X) ?_)
    let P := Ob.omega ^ₜ (X ×ₜ X)
    let C := (tt (Γ := X) ∘ Mor.fst) ∧ₜ ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd))
    let reflPart : Pred P := forallₜ (Mor.pair Mor.snd Mor.snd ∈ₜ Mor.fst)
    let hReflAll : C ⊢ₜ (reflPart ∘ Mor.snd) :=
      entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (entailsSubst Mor.snd (andElim1 _ _)))
    let hRefl : C ⊢ₜ forallₜ ((Mor.pair Mor.snd Mor.snd ∈ₜ Mor.fst) ∘ (Mor.snd ×ₘ Mor.id)) :=
      entailsCong (Protop.Proof.refl C) (forallSubst Mor.snd _) hReflAll
    let helim := forallElim hRefl (Mor.fst : (X ×ₜ P) ⟶ X)
    let m := (Mor.snd (X := X) (Y := P) ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id (Mor.fst : (X ×ₜ P) ⟶ X)
    let hPair : ((Mor.pair Mor.snd Mor.snd ∈ₜ Mor.fst) ∘ m) ≅ ((diag X ∘ Mor.fst) ∈ₜ Mor.snd) :=
      memSubst m (Mor.pair Mor.snd Mor.snd) Mor.fst ⟫
      memCong
        (Protop.Proof.pairComp Mor.snd Mor.snd m ⟫
         Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.snd ×ₘ Mor.id) _) ⟫
            Proof.compCongL (Proof.sndProdMap Mor.snd Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
            Protop.Proof.pair2 _ _)
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.snd ×ₘ Mor.id) _) ⟫
            Proof.compCongL (Proof.sndProdMap Mor.snd Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
            Protop.Proof.pair2 _ _) ⟫
         Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.leftId Mor.fst)) (Protop.Proof.sym (Protop.Proof.leftId Mor.fst)) ⟫
         Protop.Proof.sym (Protop.Proof.pairComp Mor.id Mor.id Mor.fst))
        (Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.snd ×ₘ Mor.id) _) ⟫
         Proof.compCongL (Proof.fstProdMap Mor.snd Mor.id) _ ⟫
         Protop.Proof.ass Mor.snd Mor.fst _ ⟫
         Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
         Protop.Proof.rightId Mor.snd)
    exact entailsCong (Protop.Proof.refl C) (Protop.Proof.ass _ (Mor.snd ×ₘ Mor.id) _ ⟫ hPair) helim
  symm := by
    refine equivClosureIntro r₁ r₂ swap ?_
    let P := Ob.omega ^ₜ (X ×ₜ X)
    let C := (equivClosureRel r₁ r₂ ∘ Mor.fst) ∧ₜ ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd))
    let E : (X ×ₜ X) ×ₜ P ⟶ P := Mor.snd
    let x : (X ×ₜ X) ×ₜ P ⟶ X := Mor.fst ∘ Mor.fst
    let y : (X ×ₜ X) ×ₜ P ⟶ X := Mor.snd ∘ Mor.fst
    let hInXY : C ⊢ₜ (Mor.fst ∈ₜ E) :=
      equivClosureElim r₁ r₂ (andElim1 _ _) E
        (entailsTrans (andElim2 _ _) (andElim1 _ _))
        (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let symmPart : Pred P :=
      forallₜ (Γ := P) (X := X)
        (forallₜ (Γ := P ×ₜ X) (X := X)
          ((Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) ⇒ₜ
           (Mor.pair Mor.snd (Mor.snd ∘ Mor.fst) ∈ₜ (Mor.fst ∘ Mor.fst))))
    let hSymAll : C ⊢ₜ (symmPart ∘ E) :=
      entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _)
        (entailsSubst E (entailsTrans (andElim2 _ _) (andElim1 _ _))))
    let inner1 : Pred ((P ×ₜ X) ×ₜ X) :=
      (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) ⇒ₜ
      (Mor.pair Mor.snd (Mor.snd ∘ Mor.fst) ∈ₜ (Mor.fst ∘ Mor.fst))
    let h1 := forallElim (entailsCong (Protop.Proof.refl C) (forallSubst E _) hSymAll) x
    let m1 := (E ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id x
    let step1 : C ⊢ₜ forallₜ (inner1 ∘ (m1 ×ₘ Mor.id)) :=
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.ass (forallₜ inner1) (E ×ₘ Mor.id) (Mor.pair Mor.id x) ⟫ forallSubst m1 inner1) h1
    let h2 := forallElim step1 y
    let m := (m1 ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id y
    let hmFstFst : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ E :=
      Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (stepBack m1 y) ⟫ stepBack E x
    let hmSndFst : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ x :=
      Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (stepBack m1 y) ⟫ stepHere E x
    let hmSnd : (Mor.snd ∘ m) ≅ y :=
      stepHere m1 y
    let sub2 : ((inner1 ∘ (m1 ×ₘ Mor.id)) ∘ Mor.pair Mor.id y) ≅
        ((Mor.pair x y ∈ₜ E) ⇒ₜ (Mor.pair y x ∈ₜ E)) :=
      Protop.Proof.ass inner1 (m1 ×ₘ Mor.id) (Mor.pair Mor.id y) ⟫
      impSubst m _ _ ⟫
      impCong
        (memSubst m _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m ⟫ Protop.Proof.pairCong hmSndFst hmSnd) hmFstFst)
        (memSubst m _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m ⟫ Protop.Proof.pairCong hmSnd hmSndFst) hmFstFst)
    let hImp : C ⊢ₜ ((Mor.pair x y ∈ₜ E) ⇒ₜ (Mor.pair y x ∈ₜ E)) :=
      entailsCong (Protop.Proof.refl C) sub2 h2
    let hXY : C ⊢ₜ (Mor.pair x y ∈ₜ E) :=
      entailsCong (Protop.Proof.refl C)
        (memCong
          (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
           Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
           Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)
          (Protop.Proof.refl E))
        hInXY
    let hYX : C ⊢ₜ (Mor.pair y x ∈ₜ E) := impElim hImp hXY
    exact entailsCong (Protop.Proof.refl C)
      (memCong
        (Protop.Proof.sym (Protop.Proof.pairComp Mor.snd Mor.fst Mor.fst) ⟫
         Proof.compCongL
           (Protop.Proof.sym (Proof.swapPair Mor.fst Mor.snd) ⟫
            Proof.compCongR swap Proof.pairEta ⟫
            Protop.Proof.rightId swap)
           Mor.fst)
        (Protop.Proof.refl E))
      hYX
  trans := by
    let G₀ := (X ×ₜ X) ×ₜ X
    let px : G₀ ⟶ X := Mor.fst ∘ Mor.fst
    let py : G₀ ⟶ X := Mor.snd ∘ Mor.fst
    let pz : G₀ ⟶ X := Mor.snd
    refine equivClosureIntro r₁ r₂ (Mor.pair px pz) ?_
    let P := Ob.omega ^ₜ (X ×ₜ X)
    let ant := (equivClosureRel r₁ r₂ ∘ Mor.pair px py) ∧ₜ (equivClosureRel r₁ r₂ ∘ Mor.pair py pz)
    let C := (ant ∘ Mor.fst) ∧ₜ ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd))
    let E : G₀ ×ₜ P ⟶ P := Mor.snd
    let x : G₀ ×ₜ P ⟶ X := px ∘ Mor.fst
    let y : G₀ ×ₜ P ⟶ X := py ∘ Mor.fst
    let z : G₀ ×ₜ P ⟶ X := pz ∘ Mor.fst
    let hRelXY : C ⊢ₜ (equivClosureRel r₁ r₂ ∘ Mor.pair x y) :=
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.ass (equivClosureRel r₁ r₂) (Mor.pair px py) Mor.fst ⟫
         Proof.compCongR (equivClosureRel r₁ r₂) (Protop.Proof.pairComp px py Mor.fst))
        (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _)))
    let hRelYZ : C ⊢ₜ (equivClosureRel r₁ r₂ ∘ Mor.pair y z) :=
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.ass (equivClosureRel r₁ r₂) (Mor.pair py pz) Mor.fst ⟫
         Proof.compCongR (equivClosureRel r₁ r₂) (Protop.Proof.pairComp py pz Mor.fst))
        (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _)))
    let hXY : C ⊢ₜ (Mor.pair x y ∈ₜ E) :=
      equivClosureElim r₁ r₂ hRelXY E
        (entailsTrans (andElim2 _ _) (andElim1 _ _))
        (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let hYZ : C ⊢ₜ (Mor.pair y z ∈ₜ E) :=
      equivClosureElim r₁ r₂ hRelYZ E
        (entailsTrans (andElim2 _ _) (andElim1 _ _))
        (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let transPart : Pred P :=
      forallₜ (Γ := P) (X := X)
        (forallₜ (Γ := P ×ₜ X) (X := X)
          (forallₜ (Γ := (P ×ₜ X) ×ₜ X) (X := X)
            (((Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
              (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))) ⇒ₜ
             (Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) Mor.snd ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)))))
    let hTransAll : C ⊢ₜ (transPart ∘ E) :=
      entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _)
        (entailsSubst E (entailsTrans (andElim2 _ _) (andElim2 _ _))))
    let inner1 : Pred (((P ×ₜ X) ×ₜ X) ×ₜ X) :=
      ((Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
       (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))) ⇒ₜ
      (Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) Mor.snd ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))
    let h1 := forallElim (entailsCong (Protop.Proof.refl C) (forallSubst E _) hTransAll) x
    let m1 := (E ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id x
    let h2 := forallElim (entailsCong (Protop.Proof.refl C)
      (Protop.Proof.ass (forallₜ (forallₜ inner1)) (E ×ₘ Mor.id) (Mor.pair Mor.id x) ⟫ forallSubst m1 (forallₜ inner1)) h1) y
    let m2 := (m1 ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id y
    let h3 := forallElim (entailsCong (Protop.Proof.refl C)
      (Protop.Proof.ass (forallₜ inner1) (m1 ×ₘ Mor.id) (Mor.pair Mor.id y) ⟫ forallSubst m2 inner1) h2) z
    let m := (m2 ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id z
    let hmE : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ E :=
      Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst m ⟫
      Proof.compCongR (Mor.fst ∘ Mor.fst) (stepBack m2 z) ⟫
      Protop.Proof.ass Mor.fst Mor.fst m2 ⟫ Proof.compCongR Mor.fst (stepBack m1 y) ⟫
      stepBack E x
    let hmX : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ x :=
      Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst m ⟫
      Proof.compCongR (Mor.snd ∘ Mor.fst) (stepBack m2 z) ⟫
      Protop.Proof.ass Mor.snd Mor.fst m2 ⟫ Proof.compCongR Mor.snd (stepBack m1 y) ⟫
      stepHere E x
    let hmY : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ y :=
      Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (stepBack m2 z) ⟫ stepHere m1 y
    let hmZ : (Mor.snd ∘ m) ≅ z := stepHere m2 z
    let sub3 : ((inner1 ∘ (m2 ×ₘ Mor.id)) ∘ Mor.pair Mor.id z) ≅
        (((Mor.pair x y ∈ₜ E) ∧ₜ (Mor.pair y z ∈ₜ E)) ⇒ₜ (Mor.pair x z ∈ₜ E)) :=
      Protop.Proof.ass inner1 (m2 ×ₘ Mor.id) (Mor.pair Mor.id z) ⟫
      impSubst m _ _ ⟫
      impCong
        (andSubst m _ _ ⟫ andCong
          (memSubst m _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m ⟫ Protop.Proof.pairCong hmX hmY) hmE)
          (memSubst m _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m ⟫ Protop.Proof.pairCong hmY hmZ) hmE))
        (memSubst m _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m ⟫ Protop.Proof.pairCong hmX hmZ) hmE)
    let hXZ := impElim (entailsCong (Protop.Proof.refl C) sub3 h3) (andIntro hXY hYZ)
    exact entailsCong (Protop.Proof.refl C)
      (memCong (Protop.Proof.sym (Protop.Proof.pairComp px pz Mor.fst)) (Protop.Proof.refl E)) hXZ

def coeqOb {R X : Ob} (r₁ r₂ : R ⟶ X) : Ob :=
  quotOb (equivClosure r₁ r₂)

def coeqProj {R X : Ob} (r₁ r₂ : R ⟶ X) : X ⟶ coeqOb r₁ r₂ :=
  quotProj (equivClosure r₁ r₂)

def coeqComm {R X : Ob} (r₁ r₂ : R ⟶ X) :
    (coeqProj r₁ r₂ ∘ r₁) ≅ (coeqProj r₁ r₂ ∘ r₂) :=
  let E := equivClosure r₁ r₂
  let qP := quotProj E
  let hRel : Valid (E.rel ∘ Mor.pair r₁ r₂) := by
    refine validOfTtEntails (equivClosureIntro r₁ r₂ (Mor.pair r₁ r₂) ?_)
    let P := Ob.omega ^ₜ (X ×ₜ X)
    let C := (tt (Γ := R) ∘ Mor.fst) ∧ₜ ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd))
    let hGenAll : C ⊢ₜ (containsGen r₁ r₂ ∘ Mor.snd) :=
      entailsTrans (andElim2 _ _) (andElim2 _ _)
    let hGen : C ⊢ₜ forallₜ ((Mor.pair (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd) ∈ₜ Mor.fst) ∘ (Mor.snd ×ₘ Mor.id)) :=
      entailsCong (Protop.Proof.refl C) (forallSubst Mor.snd _) hGenAll
    let helim := forallElim hGen (Mor.fst : (R ×ₜ P) ⟶ R)
    let m := (Mor.snd (X := R) (Y := P) ×ₘ Mor.id (X := R)) ∘ Mor.pair Mor.id (Mor.fst : (R ×ₜ P) ⟶ R)
    let hx1 : (Mor.snd ∘ m) ≅ (Mor.fst : (R ×ₜ P) ⟶ R) :=
      Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.snd ×ₘ Mor.id) _) ⟫
      Proof.compCongL (Proof.sndProdMap Mor.snd Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
      Protop.Proof.pair2 _ _
    let hE : (Mor.fst ∘ m) ≅ (Mor.snd : (R ×ₜ P) ⟶ P) :=
      Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.snd ×ₘ Mor.id) _) ⟫
      Proof.compCongL (Proof.fstProdMap Mor.snd Mor.id) _ ⟫
      Protop.Proof.ass Mor.snd Mor.fst _ ⟫
      Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
      Protop.Proof.rightId Mor.snd
    let sub : ((Mor.pair (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd) ∈ₜ Mor.fst) ∘ m) ≅
        ((Mor.pair r₁ r₂ ∘ Mor.fst) ∈ₜ Mor.snd) :=
      memSubst m _ Mor.fst ⟫
      memCong
        (Protop.Proof.pairComp (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd) m ⟫
         Protop.Proof.pairCong
           (Protop.Proof.ass r₁ Mor.snd m ⟫ Proof.compCongR r₁ hx1)
           (Protop.Proof.ass r₂ Mor.snd m ⟫ Proof.compCongR r₂ hx1) ⟫
         Protop.Proof.sym (Protop.Proof.pairComp r₁ r₂ Mor.fst))
        hE
    exact entailsCong (Protop.Proof.refl C) (Protop.Proof.ass _ (Mor.snd ×ₘ Mor.id) _ ⟫ sub) helim
  let hEq : Valid ((qP ∘ r₁) =ₜ (qP ∘ r₂)) :=
    validCong
      (eqSubstMap (Mor.pair r₁ r₂) (qP ∘ Mor.fst) (qP ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass qP Mor.fst (Mor.pair r₁ r₂) ⟫
          Proof.compCongR qP (Protop.Proof.pair1 r₁ r₂))
         (Protop.Proof.ass qP Mor.snd (Mor.pair r₁ r₂) ⟫
          Proof.compCongR qP (Protop.Proof.pair2 r₁ r₂)))
      (validOfEntails hRel (entailsSubst (Mor.pair r₁ r₂) (quotSound E)))
  proofOfEq hEq

private def coeqResp {R X Z : Ob} (r₁ r₂ : R ⟶ X) (h : X ⟶ Z) (hp : (h ∘ r₁) ≅ (h ∘ r₂)) :
    (equivClosure r₁ r₂).rel ⊢ₜ ((h ∘ Mor.fst) =ₜ (h ∘ Mor.snd)) :=
  let kerRel : Pred (X ×ₜ X) := (h ∘ Mor.fst) =ₜ (h ∘ Mor.snd)
  let K : Ob.top ⟶ (Ob.omega ^ₜ (X ×ₜ X)) := Mor.curry (kerRel ∘ Mor.snd)
  let P := Ob.omega ^ₜ (X ×ₜ X)
  let memK {Γ : Ob} (a b : Γ ⟶ X) : (Mor.pair a b ∈ₜ (K ∘ Mor.bang Γ)) ≅ ((h ∘ a) =ₜ (h ∘ b)) :=
    memCurry (kerRel ∘ Mor.snd) (Mor.bang Γ) (Mor.pair a b) ⟫
    Protop.Proof.ass kerRel Mor.snd (Mor.pair (Mor.bang Γ) (Mor.pair a b)) ⟫
    Proof.compCongR kerRel (Protop.Proof.pair2 (Mor.bang Γ) (Mor.pair a b)) ⟫
    eqSubstMap (Mor.pair a b) (h ∘ Mor.fst) (h ∘ Mor.snd) ⟫
    eqCongTerm
      (Protop.Proof.ass h Mor.fst (Mor.pair a b) ⟫ Proof.compCongR h (Protop.Proof.pair1 a b))
      (Protop.Proof.ass h Mor.snd (Mor.pair a b) ⟫ Proof.compCongR h (Protop.Proof.pair2 a b))
  let hKRefl : Valid (forallₜ (Γ := Ob.top) (X := X) (Mor.pair Mor.snd Mor.snd ∈ₜ (K ∘ Mor.bang (Ob.top ×ₜ X)))) :=
    validOfTtEntails
      (forallIntro
        (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (memK Mor.snd Mor.snd))
          (eqReflEntails _ (h ∘ Mor.snd))))
  let hKSymm : Valid (forallₜ (Γ := Ob.top) (X := X) (forallₜ (Γ := Ob.top ×ₜ X) (X := X)
      ((Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ (K ∘ Mor.bang _)) ⇒ₜ
       (Mor.pair Mor.snd (Mor.snd ∘ Mor.fst) ∈ₜ (K ∘ Mor.bang _))))) :=
    validOfTtEntails
      (forallIntro (forallIntro (impIntro
        (let hIn := entailsCong (Protop.Proof.refl _) (memK (Mor.snd ∘ Mor.fst) Mor.snd) (andElim2 _ _)
         entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (memK Mor.snd (Mor.snd ∘ Mor.fst))) (eqSymm hIn)))))
  let hKTrans : Valid (forallₜ (Γ := Ob.top) (X := X) (forallₜ (Γ := Ob.top ×ₜ X) (X := X) (forallₜ (Γ := (Ob.top ×ₜ X) ×ₜ X) (X := X)
      (((Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∈ₜ (K ∘ Mor.bang _)) ∧ₜ
        (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ (K ∘ Mor.bang _))) ⇒ₜ
       (Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) Mor.snd ∈ₜ (K ∘ Mor.bang _)))))) :=
    validOfTtEntails
      (forallIntro (forallIntro (forallIntro (impIntro
        (let hyp := andElim2 _ _
         let h1 := entailsCong (Protop.Proof.refl _) (memK ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) (andElim1Ctx hyp)
         let h2 := entailsCong (Protop.Proof.refl _) (memK (Mor.snd ∘ Mor.fst) Mor.snd) (andElim2Ctx hyp)
         entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (memK ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) Mor.snd))
           (eqTrans h1 h2))))))
  let hKEq : Valid (isEquivPred X ∘ K) :=
    let stepR : Valid (forallₜ (Γ := P) (X := X) (Mor.pair Mor.snd Mor.snd ∈ₜ Mor.fst) ∘ K) :=
      validCong
        (Protop.Proof.sym (forallSubst K _ ⟫ forallCong
          (memSubst (K ×ₘ Mor.id) _ _ ⟫ memCong
            (Protop.Proof.pairComp Mor.snd Mor.snd (K ×ₘ Mor.id) ⟫
             Protop.Proof.pairCong (Proof.sndProdMap K Mor.id ⟫ Protop.Proof.leftId Mor.snd)
               (Proof.sndProdMap K Mor.id ⟫ Protop.Proof.leftId Mor.snd))
            (Proof.fstProdMap K Mor.id ⟫ Proof.compCongR K (Protop.Proof.term Mor.fst (Mor.bang (Ob.top ×ₜ X)))))))
        hKRefl
    let stepS : Valid (forallₜ (Γ := P) (X := X) (forallₜ (Γ := P ×ₜ X) (X := X)
        ((Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) ⇒ₜ
         (Mor.pair Mor.snd (Mor.snd ∘ Mor.fst) ∈ₜ (Mor.fst ∘ Mor.fst)))) ∘ K) :=
      let m1 := K ×ₘ Mor.id (X := X)
      let m2 := m1 ×ₘ Mor.id (X := X)
      let hmFst : ((Mor.fst ∘ Mor.fst) ∘ m2) ≅ (K ∘ Mor.bang _) :=
        Protop.Proof.ass Mor.fst Mor.fst m2 ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m1 Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.fst m1 Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap K Mor.id) Mor.fst ⟫
        Protop.Proof.ass K Mor.fst Mor.fst ⟫ Proof.compCongR K (Protop.Proof.term _ _)
      let hm1 : ((Mor.snd ∘ Mor.fst) ∘ m2) ≅ (Mor.snd ∘ Mor.fst) :=
        Protop.Proof.ass Mor.snd Mor.fst m2 ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m1 Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd m1 Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap K Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
      let hm2 : (Mor.snd ∘ m2) ≅ Mor.snd := Proof.sndProdMap m1 Mor.id ⟫ Protop.Proof.leftId Mor.snd
      validCong
        (Protop.Proof.sym (forallSubst K _ ⟫ forallCong (forallSubst m1 _ ⟫ forallCong
          (impSubst m2 _ _ ⟫ impCong
            (memSubst m2 _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m2 ⟫ Protop.Proof.pairCong hm1 hm2) hmFst)
            (memSubst m2 _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m2 ⟫ Protop.Proof.pairCong hm2 hm1) hmFst)))))
        hKSymm
    let stepT : Valid (forallₜ (Γ := P) (X := X) (forallₜ (Γ := P ×ₜ X) (X := X) (forallₜ (Γ := (P ×ₜ X) ×ₜ X) (X := X)
        (((Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
          (Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))) ⇒ₜ
         (Mor.pair ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) Mor.snd ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))))) ∘ K) :=
      let m1 := K ×ₘ Mor.id (X := X)
      let m2 := m1 ×ₘ Mor.id (X := X)
      let m3 := m2 ×ₘ Mor.id (X := X)
      let hmFst : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ m3) ≅ (K ∘ Mor.bang _) :=
        Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst m3 ⟫
        Proof.compCongR (Mor.fst ∘ Mor.fst) (Proof.fstProdMap m2 Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) m2 Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst m2 ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m1 Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.fst m1 Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap K Mor.id) Mor.fst) Mor.fst ⟫
        Proof.compCongL (Protop.Proof.ass K Mor.fst Mor.fst) Mor.fst ⟫
        Protop.Proof.ass K (Mor.fst ∘ Mor.fst) Mor.fst ⟫
        Proof.compCongR K (Protop.Proof.term _ _)
      let hm1 : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ m3) ≅ ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) :=
        Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst m3 ⟫
        Proof.compCongR (Mor.snd ∘ Mor.fst) (Proof.fstProdMap m2 Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) m2 Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst m2 ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m1 Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.snd m1 Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap K Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst) Mor.fst
      let hm2 : ((Mor.snd ∘ Mor.fst) ∘ m3) ≅ (Mor.snd ∘ Mor.fst) :=
        Protop.Proof.ass Mor.snd Mor.fst m3 ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m2 Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd m2 Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap m1 Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
      let hm3 : (Mor.snd ∘ m3) ≅ Mor.snd := Proof.sndProdMap m2 Mor.id ⟫ Protop.Proof.leftId Mor.snd
      validCong
        (Protop.Proof.sym (forallSubst K _ ⟫ forallCong (forallSubst m1 _ ⟫ forallCong (forallSubst m2 _ ⟫ forallCong
          (impSubst m3 _ _ ⟫ impCong
            (andSubst m3 _ _ ⟫ andCong
              (memSubst m3 _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m3 ⟫ Protop.Proof.pairCong hm1 hm2) hmFst)
              (memSubst m3 _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m3 ⟫ Protop.Proof.pairCong hm2 hm3) hmFst))
            (memSubst m3 _ _ ⟫ memCong (Protop.Proof.pairComp _ _ m3 ⟫ Protop.Proof.pairCong hm1 hm3) hmFst))))))
        hKTrans
    validCong (Protop.Proof.sym (andSubst K _ _ ⟫ andCong (Protop.Proof.refl _) (andSubst K _ _)))
      (andIntroValid stepR (andIntroValid stepS stepT))
  let hKGen : Valid (containsGen r₁ r₂ ∘ K) :=
    let hEqR : Valid (((h ∘ (r₁ ∘ Mor.snd)) =ₜ (h ∘ (r₂ ∘ Mor.snd))) : Pred (Ob.top ×ₜ R)) :=
      eqOfProof
        (Protop.Proof.sym (Protop.Proof.ass h r₁ Mor.snd) ⟫
         Proof.compCongL hp Mor.snd ⟫
         Protop.Proof.ass h r₂ Mor.snd)
    let m := K ×ₘ Mor.id (X := R)
    let hBody : Valid ((Mor.pair (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd) ∈ₜ Mor.fst) ∘ m) :=
      validCong
        (Protop.Proof.sym
          (memSubst m (Mor.pair (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd)) Mor.fst ⟫
           memCong
             (Protop.Proof.pairComp (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd) m ⟫
              Protop.Proof.pairCong
                (Protop.Proof.ass r₁ Mor.snd m ⟫ Proof.compCongR r₁ (Proof.sndProdMap K Mor.id ⟫ Protop.Proof.leftId Mor.snd))
                (Protop.Proof.ass r₂ Mor.snd m ⟫ Proof.compCongR r₂ (Proof.sndProdMap K Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
             (Proof.fstProdMap K Mor.id ⟫ Proof.compCongR K (Protop.Proof.term _ _)) ⟫
           memK (r₁ ∘ Mor.snd) (r₂ ∘ Mor.snd)))
        hEqR
    validCong (Protop.Proof.sym (forallSubst K _)) (forallIntroValid hBody)
  let E' := K ∘ Mor.bang (X ×ₜ X)
  let hIdRel : equivClosureRel r₁ r₂ ⊢ₜ (equivClosureRel r₁ r₂ ∘ Mor.id) :=
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.rightId (equivClosureRel r₁ r₂)))
      (entailsRefl (equivClosureRel r₁ r₂))
  let hMem := equivClosureElim r₁ r₂ hIdRel E'
    (entailsOfValid _ (validCong (Protop.Proof.ass (isEquivPred X) K (Mor.bang _)) (validSubst (Mor.bang _) hKEq)))
    (entailsOfValid _ (validCong (Protop.Proof.ass (containsGen r₁ r₂) K (Mor.bang _)) (validSubst (Mor.bang _) hKGen)))
  entailsCong (Protop.Proof.refl _)
    (memCong (Protop.Proof.sym Proof.pairEta) (Protop.Proof.refl E') ⟫
     memK Mor.fst Mor.snd)
    hMem

def coeqLift {R X Z : Ob} (r₁ r₂ : R ⟶ X) (h : X ⟶ Z) (hp : (h ∘ r₁) ≅ (h ∘ r₂)) :
    coeqOb r₁ r₂ ⟶ Z :=
  let E := equivClosure r₁ r₂
  quotLift E h (coeqResp r₁ r₂ h hp)

def coeqBeta {R X Z : Ob} (r₁ r₂ : R ⟶ X) (h : X ⟶ Z) (hp : (h ∘ r₁) ≅ (h ∘ r₂)) :
    (coeqLift r₁ r₂ h hp ∘ coeqProj r₁ r₂) ≅ h :=
  let E := equivClosure r₁ r₂
  quotBeta E h (coeqResp r₁ r₂ h hp)

def coeqUnique {R X Z : Ob} (r₁ r₂ : R ⟶ X) (h : X ⟶ Z) (hp : (h ∘ r₁) ≅ (h ∘ r₂))
    {u : coeqOb r₁ r₂ ⟶ Z} (hu : (u ∘ coeqProj r₁ r₂) ≅ h) :
    u ≅ coeqLift r₁ r₂ h hp :=
  let E := equivClosure r₁ r₂
  quotUnique E h (coeqResp r₁ r₂ h hp) hu

-- ============================================================
-- 5. Pushouts
-- ============================================================

def pushoutOb {S X Y : Ob} (f : S ⟶ X) (g : S ⟶ Y) : Ob :=
  coeqOb (inl (X := X) (Y := Y) ∘ f) (inr (X := X) (Y := Y) ∘ g)

def pushoutInl {S X Y : Ob} (f : S ⟶ X) (g : S ⟶ Y) : X ⟶ pushoutOb f g :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  coeqProj (iL ∘ f) (iR ∘ g) ∘ iL

def pushoutInr {S X Y : Ob} (f : S ⟶ X) (g : S ⟶ Y) : Y ⟶ pushoutOb f g :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  coeqProj (iL ∘ f) (iR ∘ g) ∘ iR

def pushoutComm {S X Y : Ob} (f : S ⟶ X) (g : S ⟶ Y) :
    (pushoutInl f g ∘ f) ≅ (pushoutInr f g ∘ g) :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let r₁ := iL ∘ f
  let r₂ := iR ∘ g
  let qP := coeqProj r₁ r₂
  Protop.Proof.ass qP iL f ⟫
  coeqComm r₁ r₂ ⟫
  Protop.Proof.sym (Protop.Proof.ass qP iR g)

private def pushoutEqGenOf {S X Y Z : Ob} (f : S ⟶ X) (g : S ⟶ Y)
    (iL : X ⟶ (X +ₜ Y)) (iR : Y ⟶ (X +ₜ Y))
    (c : (X +ₜ Y) ⟶ Z) {u : X ⟶ Z} {v : Y ⟶ Z}
    (p : (u ∘ f) ≅ (v ∘ g))
    (p₁ : (c ∘ iL) ≅ u) (p₂ : (c ∘ iR) ≅ v) :
    (c ∘ (iL ∘ f)) ≅ (c ∘ (iR ∘ g)) :=
  Protop.Proof.sym (Protop.Proof.ass c iL f) ⟫
  Proof.compCongL p₁ f ⟫
  p ⟫
  Proof.compCongL (Protop.Proof.sym p₂) g ⟫
  Protop.Proof.ass c iR g

private def pushoutEqGen {S X Y Z : Ob} (f : S ⟶ X) (g : S ⟶ Y)
    (u : X ⟶ Z) (v : Y ⟶ Z) (p : (u ∘ f) ≅ (v ∘ g)) :
    (copair u v ∘ (inl ∘ f)) ≅ (copair u v ∘ (inr ∘ g)) :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let R := copairRel u v
  let hEx := copairEx u v
  let hUniq := copairUniq u v
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hInL : Valid (R ∘ Mor.pair iL u) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId u)))
      (copairRelInlValid u v (Mor.id (X := X)))
  let hInR : Valid (R ∘ Mor.pair iR v) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId v)))
      (copairRelInrValid u v (Mor.id (X := Y)))
  let p₁ := copair1Of u c iL R hSpec hInL hUniq
  let p₂ := copair2Of v c iR R hSpec hInR hUniq
  pushoutEqGenOf f g iL iR c p p₁ p₂

def pushoutLift {S X Y Z : Ob} (f : S ⟶ X) (g : S ⟶ Y)
    (u : X ⟶ Z) (v : Y ⟶ Z) (p : (u ∘ f) ≅ (v ∘ g)) :
    pushoutOb f g ⟶ Z :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let R := copairRel u v
  let hEx := copairEx u v
  let hUniq := copairUniq u v
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hInL : Valid (R ∘ Mor.pair iL u) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId u)))
      (copairRelInlValid u v (Mor.id (X := X)))
  let hInR : Valid (R ∘ Mor.pair iR v) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId v)))
      (copairRelInrValid u v (Mor.id (X := Y)))
  let p₁ := copair1Of u c iL R hSpec hInL hUniq
  let p₂ := copair2Of v c iR R hSpec hInR hUniq
  let eqGen := pushoutEqGenOf f g iL iR c p p₁ p₂
  coeqLift (iL ∘ f) (iR ∘ g) c eqGen

def pushoutBeta1 {S X Y Z : Ob} (f : S ⟶ X) (g : S ⟶ Y)
    (u : X ⟶ Z) (v : Y ⟶ Z) (p : (u ∘ f) ≅ (v ∘ g)) :
    (pushoutLift f g u v p ∘ pushoutInl f g) ≅ u :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let R := copairRel u v
  let hEx := copairEx u v
  let hUniq := copairUniq u v
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hInL : Valid (R ∘ Mor.pair iL u) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId u)))
      (copairRelInlValid u v (Mor.id (X := X)))
  let hInR : Valid (R ∘ Mor.pair iR v) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId v)))
      (copairRelInrValid u v (Mor.id (X := Y)))
  let p₁ := copair1Of u c iL R hSpec hInL hUniq
  let p₂ := copair2Of v c iR R hSpec hInR hUniq
  let eqGen := pushoutEqGenOf f g iL iR c p p₁ p₂
  Protop.Proof.sym (Protop.Proof.ass (coeqLift (iL ∘ f) (iR ∘ g) c eqGen) (coeqProj (iL ∘ f) (iR ∘ g)) iL) ⟫
  Proof.compCongL (coeqBeta (iL ∘ f) (iR ∘ g) c eqGen) iL ⟫
  p₁

def pushoutBeta2 {S X Y Z : Ob} (f : S ⟶ X) (g : S ⟶ Y)
    (u : X ⟶ Z) (v : Y ⟶ Z) (p : (u ∘ f) ≅ (v ∘ g)) :
    (pushoutLift f g u v p ∘ pushoutInr f g) ≅ v :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let R := copairRel u v
  let hEx := copairEx u v
  let hUniq := copairUniq u v
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hInL : Valid (R ∘ Mor.pair iL u) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId u)))
      (copairRelInlValid u v (Mor.id (X := X)))
  let hInR : Valid (R ∘ Mor.pair iR v) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId v)))
      (copairRelInrValid u v (Mor.id (X := Y)))
  let p₁ := copair1Of u c iL R hSpec hInL hUniq
  let p₂ := copair2Of v c iR R hSpec hInR hUniq
  let eqGen := pushoutEqGenOf f g iL iR c p p₁ p₂
  Protop.Proof.sym (Protop.Proof.ass (coeqLift (iL ∘ f) (iR ∘ g) c eqGen) (coeqProj (iL ∘ f) (iR ∘ g)) iR) ⟫
  Proof.compCongL (coeqBeta (iL ∘ f) (iR ∘ g) c eqGen) iR ⟫
  p₂

def pushoutUnique {S X Y Z : Ob} (f : S ⟶ X) (g : S ⟶ Y)
    (u : X ⟶ Z) (v : Y ⟶ Z) (p : (u ∘ f) ≅ (v ∘ g))
    {w : pushoutOb f g ⟶ Z} (p₁ : (w ∘ pushoutInl f g) ≅ u) (p₂ : (w ∘ pushoutInr f g) ≅ v) :
    w ≅ pushoutLift f g u v p :=
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let r₁ := iL ∘ f
  let r₂ := iR ∘ g
  let E := equivClosure r₁ r₂
  let qP := quotProj E
  let R := copairRel u v
  let hEx := copairEx u v
  let hUniq := copairUniq u v
  let m := theSubMono R hUniq
  let hS := theSurjOf R hEx m
  let c := theOf R m hS
  let hSpec := theSpecOf R m hS
  let hInL : Valid (R ∘ Mor.pair iL u) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iL) (Protop.Proof.rightId u)))
      (copairRelInlValid u v (Mor.id (X := X)))
  let hInR : Valid (R ∘ Mor.pair iR v) :=
    validCong
      (Proof.compCongR R (Protop.Proof.pairCong (Protop.Proof.rightId iR) (Protop.Proof.rightId v)))
      (copairRelInrValid u v (Mor.id (X := Y)))
  let c1 := copair1Of u c iL R hSpec hInL hUniq
  let c2 := copair2Of v c iR R hSpec hInR hUniq
  let eqGen := pushoutEqGenOf f g iL iR c p c1 c2
  let hCop : (w ∘ qP) ≅ c :=
    let ρ : Pred (X +ₜ Y) := R ∘ Mor.pair Mor.id (w ∘ qP)
    let hL : Valid (ρ ∘ iL) :=
      validCong
        (Proof.compCongR R
           (Protop.Proof.pairCong
              (Protop.Proof.rightId iL ⟫ Protop.Proof.sym (Protop.Proof.leftId iL))
              (Protop.Proof.rightId u ⟫ Protop.Proof.sym (Protop.Proof.ass w qP iL ⟫ p₁)) ⟫
            Protop.Proof.sym (Protop.Proof.pairComp Mor.id (w ∘ qP) iL)) ⟫
         Protop.Proof.sym (Protop.Proof.ass R (Mor.pair Mor.id (w ∘ qP)) iL))
        (copairRelInlValid u v (Mor.id (X := X)))
    let hR : Valid (ρ ∘ iR) :=
      validCong
        (Proof.compCongR R
           (Protop.Proof.pairCong
              (Protop.Proof.rightId iR ⟫ Protop.Proof.sym (Protop.Proof.leftId iR))
              (Protop.Proof.rightId v ⟫ Protop.Proof.sym (Protop.Proof.ass w qP iR ⟫ p₂)) ⟫
            Protop.Proof.sym (Protop.Proof.pairComp Mor.id (w ∘ qP) iR)) ⟫
         Protop.Proof.sym (Protop.Proof.ass R (Mor.pair Mor.id (w ∘ qP)) iR))
        (copairRelInrValid u v (Mor.id (X := Y)))
    theUniqueOf R m hS hUniq (coprodInd ρ hL hR)
  quotUnique E c (coeqResp r₁ r₂ c eqGen) hCop

-- Purity lemmas (`*_isPure`, zero axioms)
theorem emptyOb_isPure : emptyOb.isPure = Bool.true := by prove_pure
theorem emptyFalse_isPure : emptyFalse.isPure = Bool.true := by prove_pure
theorem absurd_isPure {X : Ob} (hx : X.isPure = Bool.true) : (absurd X).isPure = Bool.true := by prove_pure

theorem coprodOb_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (X +ₜ Y).isPure = Bool.true := by prove_pure

theorem inl_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (inl (X := X) (Y := Y)).isPure = Bool.true := by prove_pure

theorem inr_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (inr (X := X) (Y := Y)).isPure = Bool.true := by prove_pure

private theorem copair1Of_isPure {X Y Z : Ob} {f : X ⟶ Z} {c : (X +ₜ Y) ⟶ Z} {iL : X ⟶ (X +ₜ Y)}
    {R : Pred ((X +ₜ Y) ×ₜ Z)}
    {hSpec : Valid (R ∘ Mor.pair Mor.id c)}
    {hInL : Valid (R ∘ Mor.pair iL f)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hhSpec : hSpec.isPure = Bool.true) (hhInL : hInL.isPure = Bool.true)
    (hhUniq : hUniq.isPure = Bool.true) :
    (copair1Of f c iL R hSpec hInL hUniq).isPure = Bool.true := by prove_pure

private theorem copair2Of_isPure {X Y Z : Ob} {g : Y ⟶ Z} {c : (X +ₜ Y) ⟶ Z} {iR : Y ⟶ (X +ₜ Y)}
    {R : Pred ((X +ₜ Y) ×ₜ Z)}
    {hSpec : Valid (R ∘ Mor.pair Mor.id c)}
    {hInR : Valid (R ∘ Mor.pair iR g)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hhSpec : hSpec.isPure = Bool.true) (hhInR : hInR.isPure = Bool.true)
    (hhUniq : hUniq.isPure = Bool.true) :
    (copair2Of g c iR R hSpec hInR hUniq).isPure = Bool.true := by prove_pure

theorem copair_isPure {X Y Z : Ob} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (copair f g).isPure = Bool.true := by prove_pure

theorem compIncInl_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (compIncInl (X := X) (Y := Y)).isPure = Bool.true :=
  Proof.fib1_isPure (by prove_pure) Mor.true_isPure
    (Mor.pair_isPure (singleton_isPure hx) (Mor.comp_isPure (emptySet_isPure hy) (Mor.bang_isPure hx)))
    (Mor.bang_isPure hx) (Mor.fib_p_isPure (inl_isPure hx hy))

theorem compIncInr_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (compIncInr (X := X) (Y := Y)).isPure = Bool.true :=
  Proof.fib1_isPure (by prove_pure) Mor.true_isPure
    (Mor.pair_isPure (Mor.comp_isPure (emptySet_isPure hx) (Mor.bang_isPure hy)) (singleton_isPure hy))
    (Mor.bang_isPure hy) (Mor.fib_p_isPure (inr_isPure hx hy))

theorem inlNeInr_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (inlNeInr (X := X) (Y := Y)).isPure = Bool.true := by
  have _ := @compIncInl_isPure
  have _ := @compIncInr_isPure
  have _ := @singletonNeEmpty_isPure
  prove_pure

theorem eqInlNeInr_isPure {Γ X Y : Ob} {θ : Pred Γ} {a : Γ ⟶ X} {b : Γ ⟶ Y}
    {h : θ ⊢ₜ ((inl (X := X) (Y := Y) ∘ a) =ₜ (inr ∘ b))}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hh : h.isPure = Bool.true) :
    (eqInlNeInr h).isPure = Bool.true := by
  have _ := hθ
  have _ := @inlNeInr_isPure
  prove_pure

theorem coprodInd_isPure {X Y : Ob} {ρ : Pred (X +ₜ Y)}
    {hL : Valid (ρ ∘ inl)} {hR : Valid (ρ ∘ inr)}
    (hρ : ρ.isPure = Bool.true) (hhL : hL.isPure = Bool.true) (hhR : hR.isPure = Bool.true) :
    (coprodInd ρ hL hR).isPure = Bool.true := by
  have _ := @compIncInl_isPure
  have _ := @compIncInr_isPure
  prove_pure

theorem copair1_isPure {X Y Z : Ob} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (copair1 f g).isPure = Bool.true := by
  have _ := @copair1Of_isPure
  have _ := @theSubMono_isPure
  have _ := @theSurjOf_isPure
  have _ := @theOf_isPure
  have _ := @theSpecOf_isPure
  prove_pure

theorem copair2_isPure {X Y Z : Ob} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (copair2 f g).isPure = Bool.true := by
  have _ := @copair2Of_isPure
  have _ := @theSubMono_isPure
  have _ := @theSurjOf_isPure
  have _ := @theOf_isPure
  have _ := @theSpecOf_isPure
  prove_pure

theorem boolOb_isPure : boolOb.isPure = Bool.true := by prove_pure
theorem btrue_isPure : btrue.isPure = Bool.true := by prove_pure
theorem bfalse_isPure : bfalse.isPure = Bool.true := by prove_pure

theorem bcond_isPure {Z : Ob} {t f : Ob.top ⟶ Z}
    (ht : t.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (bcond t f).isPure = Bool.true := by prove_pure

theorem classMap_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (classMap E).isPure = Bool.true :=
  Mor.curry_isPure (EquivRel.rel_isPure hE)

theorem isQuotClass_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (isQuotClass E).isPure = Bool.true :=
  have _ := EquivRel.rel_isPure hE
  by prove_pure

theorem quotOb_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (quotOb E).isPure = Bool.true :=
  Comp_isPure (isQuotClass_isPure hE)

private theorem quotProjValid_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (quotProjValid E).isPure = Bool.true :=
  have _ := EquivRel.rel_isPure hE
  by prove_pure

theorem quotProj_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (quotProj E).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE
  by prove_pure

theorem quotSound_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (quotSound E).isPure = Bool.true :=
  have _ := EquivRel.symm_isPure hE
  have _ := EquivRel.trans_isPure hE
  have _ := quotProjValid_isPure hE
  by prove_pure

theorem quotRelOfProjEq_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (quotRelOfProjEq E).isPure = Bool.true :=
  have _ := EquivRel.refl_isPure hE
  have _ := quotProjValid_isPure hE
  by prove_pure

theorem quotIndParam_isPure {P X : Ob} {E : EquivRel X} {ρ : Pred (P ×ₜ quotOb E)}
    {h : Valid (ρ ∘ (Mor.id (X := P) ×ₘ quotProj E))}
    (hE : E.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (quotIndParam E ρ h).isPure = Bool.true :=
  Protop.Proof.imElimParam_isPure (classMap_isPure hE) (Mor.comp_lhs_isPure (Proof.lhs_isPure hh)) hh

theorem quotInd_isPure {X : Ob} {E : EquivRel X} {ρ : Pred (quotOb E)}
    {h : Valid (ρ ∘ quotProj E)} (hE : E.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (quotInd E ρ h).isPure = Bool.true :=
  have _ := quotProj_isPure hE
  have _ := @quotIndParam_isPure
  by prove_pure

theorem quotRel_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    (hE : E.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (quotRel E f).isPure = Bool.true :=
  have _ := EquivRel.rel_isPure hE
  by prove_pure

theorem quotRelProjValid_isPure {Γ X Z : Ob} {E : EquivRel X} {f : X ⟶ Z} {x : Γ ⟶ X}
    (hE : E.isPure = Bool.true) (hf : f.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (quotRelProjValid E f x).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE
  by prove_pure

theorem quotEx_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    (hE : E.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (quotEx E f).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE
  by prove_pure

theorem quotUniq_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    {hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotUniq E f hResp).isPure = Bool.true :=
  have _ := EquivRel.refl_isPure hE
  have _ := quotProjValid_isPure hE
  by prove_pure

theorem relOfClassMapEq_isPure {X : Ob} {E : EquivRel X} (hE : E.isPure = Bool.true) :
    (relOfClassMapEq E).isPure = Bool.true :=
  have _ := EquivRel.refl_isPure hE
  have _ := EquivRel.symm_isPure hE
  have _ := classMap_isPure hE
  by prove_pure

private theorem quotParamKerProof_isPure {P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    {hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotParamKerProof E f hResp).isPure = Bool.true :=
  have hf : f.isPure = Bool.true :=
    Mor.comp_lhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.comp_lhs_isPure (Proof.lhs_isPure hh))))
  have _ := Ob.dom_isPure_of_mor hf
  have _ := relOfClassMapEq_isPure hE
  have _ := classMap_isPure hE
  have _ := EquivRel.rel_isPure hE
  by prove_pure

theorem quotLiftParam_isPure {P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    {hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotLiftParam E f hResp).isPure = Bool.true :=
  have hf : f.isPure = Bool.true :=
    Mor.comp_lhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.comp_lhs_isPure (Proof.lhs_isPure hh))))
  Protop.Mor.imDescParam_isPure (classMap_isPure hE) hf (quotParamKerProof_isPure hE hh)

theorem quotBetaParam_isPure {P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    {hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotBetaParam E f hResp).isPure = Bool.true :=
  have hf : f.isPure = Bool.true :=
    Mor.comp_lhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.comp_lhs_isPure (Proof.lhs_isPure hh))))
  Protop.Proof.imDescParamBeta_isPure (classMap_isPure hE) hf (quotParamKerProof_isPure hE hh)

private theorem quotRespToParam_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    {hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotRespToParam E f hResp).isPure = Bool.true :=
  have _ := EquivRel.rel_isPure hE
  by prove_pure

theorem quotLift_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    {hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotLift E f hResp).isPure = Bool.true :=
  have _ := quotOb_isPure hE
  have _ := quotLiftParam_isPure hE (quotRespToParam_isPure hE hh)
  by prove_pure

private theorem quotBetaOf_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    {R : Pred (quotOb E ×ₜ Z)} {qL : quotOb E ⟶ Z}
    {hSpec : Valid (R ∘ Mor.pair Mor.id qL)}
    {hIn : Valid (R ∘ Mor.pair (quotProj E) f)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hE : E.isPure = Bool.true)
    (hhSpec : hSpec.isPure = Bool.true) (hhIn : hIn.isPure = Bool.true)
    (hhUniq : hUniq.isPure = Bool.true) :
    (quotBetaOf E f R qL hSpec hIn hUniq).isPure = Bool.true :=
  have _ := quotProj_isPure hE
  by prove_pure

theorem quotBeta_isPure {X Z : Ob} {E : EquivRel X} {f : X ⟶ Z}
    {hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotBeta E f hResp).isPure = Bool.true :=
  have hf : f.isPure = Bool.true :=
    Mor.comp_lhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.comp_lhs_isPure (Proof.lhs_isPure hh))))
  have _ := Ob.dom_isPure_of_mor hf
  have _ := quotOb_isPure hE
  have _ := quotProj_isPure hE
  have _ := quotLiftParam_isPure hE (quotRespToParam_isPure hE hh)
  have _ := quotBetaParam_isPure hE (quotRespToParam_isPure hE hh)
  by prove_pure

theorem quotInd2_isPure {X Y : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {ρ : Pred (quotOb E₁ ×ₜ quotOb E₂)}
    {h : Valid (ρ ∘ (quotProj E₁ ×ₘ quotProj E₂))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (quotInd2 E₁ E₂ ρ h).isPure = Bool.true :=
  have _ := quotProj_isPure hE₁
  have _ := quotProj_isPure hE₂
  have _ := @quotIndParam_isPure
  by prove_pure

theorem quotInd3_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y} {E₃ : EquivRel Z}
    {ρ : Pred ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ quotOb E₃)}
    {h : Valid (ρ ∘ ((quotProj E₁ ×ₘ quotProj E₂) ×ₘ quotProj E₃))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true) (hE₃ : E₃.isPure = Bool.true)
    (hh : h.isPure = Bool.true) :
    (quotInd3 E₁ E₂ E₃ ρ h).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE₁
  have _ := quotProjValid_isPure hE₂
  have _ := quotProjValid_isPure hE₃
  by prove_pure

private theorem theBetaEq_isPure {Γ Z : Ob} {R : Pred (Γ ×ₜ Z)}
    {hEx : Valid (existsₜ R)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    {Δ : Ob} {σ : Δ ⟶ Γ} {f : Δ ⟶ Z}
    {hIn : Valid (R ∘ Mor.pair σ f)}
    (hhEx : hEx.isPure = Bool.true) (hhUniq : hUniq.isPure = Bool.true)
    (hhIn : hIn.isPure = Bool.true) :
    (theBetaEq R hEx hUniq σ f hIn).isPure = Bool.true := by
  prove_pure

private theorem quotParamRel_isPure {P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    (hE : E.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (quotParamRel E f).isPure = Bool.true :=
  have _ := EquivRel.rel_isPure hE
  by prove_pure

private theorem quotParamRelProjValid_isPure {Γ P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    {p : Γ ⟶ P} {x : Γ ⟶ X}
    (hE : E.isPure = Bool.true) (hf : f.isPure = Bool.true)
    (hp : p.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (quotParamRelProjValid E f p x).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE
  by prove_pure

private theorem quotParamEx_isPure {P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    (hE : E.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (quotParamEx E f).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE
  have _ := @quotParamRelProjValid_isPure
  have _ := @quotIndParam_isPure
  by prove_pure

private theorem quotParamUniq_isPure {P X Z : Ob} {E : EquivRel X} {f : (P ×ₜ X) ⟶ Z}
    {hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE : E.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (quotParamUniq E f hResp).isPure = Bool.true :=
  have _ := EquivRel.refl_isPure hE
  have _ := quotProjValid_isPure hE
  have _ := @quotParamRel_isPure
  by prove_pure

private theorem quotRel2_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {f : (X ×ₜ Y) ⟶ Z}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (quotRel2 E₁ E₂ f).isPure = Bool.true :=
  have _ := EquivRel.rel_isPure hE₁
  have _ := EquivRel.rel_isPure hE₂
  by prove_pure

private theorem quotRel2ProjValid_isPure {Γ X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {f : (X ×ₜ Y) ⟶ Z} {x : Γ ⟶ X} {y : Γ ⟶ Y}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true) (hf : f.isPure = Bool.true)
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (quotRel2ProjValid E₁ E₂ f x y).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE₁
  have _ := quotProjValid_isPure hE₂
  by prove_pure

private theorem quotEx2_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {f : (X ×ₜ Y) ⟶ Z}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (quotEx2 E₁ E₂ f).isPure = Bool.true :=
  have _ := quotProjValid_isPure hE₁
  have _ := quotProjValid_isPure hE₂
  have _ := @quotRel2ProjValid_isPure
  have _ := @quotInd2_isPure
  by prove_pure

private theorem quotUniq2_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {f : (X ×ₜ Y) ⟶ Z}
    {hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true)
    (hh₁ : hResp₁.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotUniq2 E₁ E₂ f hResp₁ hResp₂).isPure = Bool.true :=
  have _ := EquivRel.refl_isPure hE₁
  have _ := EquivRel.refl_isPure hE₂
  have _ := quotProjValid_isPure hE₁
  have _ := quotProjValid_isPure hE₂
  have _ := @quotRel2_isPure
  by prove_pure

private theorem quotLift2Stage1_isPure {X Y Z : Ob} {E₂ : EquivRel Y} {f : (X ×ₜ Y) ⟶ Z}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₂ : E₂.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotLift2Stage1 E₂ f hResp₂).isPure = Bool.true :=
  have _ := quotLiftParam_isPure hE₂ hh₂
  by prove_pure

private theorem quotLift2Stage1Beta_isPure {X Y Z : Ob} {E₂ : EquivRel Y} {f : (X ×ₜ Y) ⟶ Z}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₂ : E₂.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotLift2Stage1Beta E₂ f hResp₂).isPure = Bool.true :=
  have _ := quotLiftParam_isPure hE₂ hh₂
  have _ := quotBetaParam_isPure hE₂ hh₂
  have _ := quotProj_isPure hE₂
  by prove_pure

private theorem quotLift2Resp1_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y} {f : (X ×ₜ Y) ⟶ Z}
    {hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true)
    (hh₁ : hResp₁.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotLift2Resp1 E₁ E₂ f hResp₁ hResp₂).isPure = Bool.true :=
  have hf : f.isPure = Bool.true :=
    Mor.comp_lhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.comp_lhs_isPure (Proof.lhs_isPure hh₁))))
  have _ := Ob.dom_isPure_of_mor hf
  have _ := EquivRel.rel_isPure hE₁
  have _ := quotProj_isPure hE₂
  have _ := quotOb_isPure hE₂
  have _ := quotLiftParam_isPure hE₂ hh₂
  have _ := quotBetaParam_isPure hE₂ hh₂
  have _ := @quotIndParam_isPure
  by prove_pure

theorem quotLift2_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {f : (X ×ₜ Y) ⟶ Z}
    {hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true)
    (hh₁ : hResp₁.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotLift2 E₁ E₂ f hResp₁ hResp₂).isPure = Bool.true :=
  have _ := quotLiftParam_isPure hE₁ (quotLift2Resp1_isPure hE₁ hE₂ hh₁ hh₂)
  by prove_pure

theorem quotBeta2_isPure {X Y Z : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {f : (X ×ₜ Y) ⟶ Z}
    {hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true)
    (hh₁ : hResp₁.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotBeta2 E₁ E₂ f hResp₁ hResp₂).isPure = Bool.true :=
  have _ := quotProj_isPure hE₁
  have _ := quotProj_isPure hE₂
  have _ := quotLift2Stage1_isPure hE₂ hh₂
  have _ := quotLift2Stage1Beta_isPure hE₂ hh₂
  have _ := quotLiftParam_isPure hE₁ (quotLift2Resp1_isPure hE₁ hE₂ hh₁ hh₂)
  have _ := quotBetaParam_isPure hE₁ (quotLift2Resp1_isPure hE₁ hE₂ hh₁ hh₂)
  by prove_pure

theorem quotPred2_isPure {X Y : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {P : Pred (X ×ₜ Y)}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true) (hP : P.isPure = Bool.true) :
    (quotPred2 E₁ E₂ P).isPure = Bool.true :=
  have _ := quotProj_isPure hE₁
  have _ := quotProj_isPure hE₂
  by prove_pure

theorem quotPred2Beta_isPure {X Y : Ob} {E₁ : EquivRel X} {E₂ : EquivRel Y}
    {P : Pred (X ×ₜ Y)}
    {hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (P ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))}
    {hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((P ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (P ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))}
    (hE₁ : E₁.isPure = Bool.true) (hE₂ : E₂.isPure = Bool.true)
    (hh₁ : hResp₁.isPure = Bool.true) (hh₂ : hResp₂.isPure = Bool.true) :
    (quotPred2Beta E₁ E₂ P hResp₁ hResp₂).isPure = Bool.true :=
  have _ : P.isPure = Bool.true :=
    Mor.comp_lhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.comp_lhs_isPure (Proof.lhs_isPure hh₁))))
  have _ := EquivRel.refl_isPure hE₁
  have _ := EquivRel.refl_isPure hE₂
  have _ := quotProjValid_isPure hE₁
  have _ := quotProjValid_isPure hE₂
  have _ := @entailsAntisym_isPure
  by prove_pure

theorem isEquivPred_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (isEquivPred X).isPure = Bool.true := by prove_pure

theorem containsGen_isPure {R X : Ob} {r₁ r₂ : R ⟶ X}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) :
    (containsGen r₁ r₂).isPure = Bool.true := by prove_pure

theorem equivClosureRel_isPure {R X : Ob} {r₁ r₂ : R ⟶ X}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) :
    (equivClosureRel r₁ r₂).isPure = Bool.true := by prove_pure

theorem equivClosureElim_isPure {Γ R X : Ob} {θ : Pred Γ} {r₁ r₂ : R ⟶ X}
    {p : Γ ⟶ (X ×ₜ X)} {hRel : θ ⊢ₜ (equivClosureRel r₁ r₂ ∘ p)}
    {E : Γ ⟶ (Ob.omega ^ₜ (X ×ₜ X))} {hEq : θ ⊢ₜ (isEquivPred X ∘ E)}
    {hGen : θ ⊢ₜ (containsGen r₁ r₂ ∘ E)}
    (hhRel : hRel.isPure = Bool.true) (hhEq : hEq.isPure = Bool.true) (hhGen : hGen.isPure = Bool.true) :
    (equivClosureElim r₁ r₂ hRel E hEq hGen).isPure = Bool.true := by prove_pure

theorem equivClosureIntro_isPure {Γ R X : Ob} {θ : Pred Γ} {r₁ r₂ : R ⟶ X}
    {p : Γ ⟶ (X ×ₜ X)}
    {h : ((θ ∘ Mor.fst) ∧ₜ ((isEquivPred X ∘ Mor.snd) ∧ₜ (containsGen r₁ r₂ ∘ Mor.snd))) ⊢ₜ
         ((p ∘ Mor.fst) ∈ₜ Mor.snd)}
    (hh : h.isPure = Bool.true) :
    (equivClosureIntro r₁ r₂ p h).isPure = Bool.true := by prove_pure

private theorem stepBack_isPure {Γ A B : Ob} {σ : Γ ⟶ A} {t : Γ ⟶ B}
    (hσ : σ.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (stepBack σ t).isPure = Bool.true := by prove_pure

private theorem stepHere_isPure {Γ A B : Ob} {σ : Γ ⟶ A} {t : Γ ⟶ B}
    (hσ : σ.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (stepHere σ t).isPure = Bool.true := by prove_pure

theorem equivClosure_isPure {R X : Ob} {r₁ r₂ : R ⟶ X}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) :
    (equivClosure r₁ r₂).isPure = Bool.true :=
  EquivRel.mk_isPure
    (equivClosureRel_isPure hr₁ hr₂)
    (by prove_pure)
    (by prove_pure)
    (by prove_pure)

theorem coeqOb_isPure {R X : Ob} {r₁ r₂ : R ⟶ X}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) :
    (coeqOb r₁ r₂).isPure = Bool.true :=
  quotOb_isPure (equivClosure_isPure hr₁ hr₂)

theorem coeqProj_isPure {R X : Ob} {r₁ r₂ : R ⟶ X}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) :
    (coeqProj r₁ r₂).isPure = Bool.true :=
  quotProj_isPure (equivClosure_isPure hr₁ hr₂)

private theorem coeqResp_isPure {R X Z : Ob} {r₁ r₂ : R ⟶ X} {h : X ⟶ Z}
    {hp : (h ∘ r₁) ≅ (h ∘ r₂)}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) (hhp : hp.isPure = Bool.true) :
    (coeqResp r₁ r₂ h hp).isPure = Bool.true := by prove_pure

theorem coeqLift_isPure {R X Z : Ob} {r₁ r₂ : R ⟶ X} {h : X ⟶ Z}
    {hp : (h ∘ r₁) ≅ (h ∘ r₂)}
    (hr₁ : r₁.isPure = Bool.true) (hr₂ : r₂.isPure = Bool.true) (hhp : hp.isPure = Bool.true) :
    (coeqLift r₁ r₂ h hp).isPure = Bool.true :=
  quotLift_isPure (equivClosure_isPure hr₁ hr₂) (coeqResp_isPure hr₁ hr₂ hhp)

theorem pushoutOb_isPure {S X Y : Ob} {f : S ⟶ X} {g : S ⟶ Y}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (pushoutOb f g).isPure = Bool.true := by prove_pure

theorem pushoutInl_isPure {S X Y : Ob} {f : S ⟶ X} {g : S ⟶ Y}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (pushoutInl f g).isPure = Bool.true := by prove_pure

theorem pushoutInr_isPure {S X Y : Ob} {f : S ⟶ X} {g : S ⟶ Y}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (pushoutInr f g).isPure = Bool.true := by prove_pure

private theorem pushoutEqGenOf_isPure {S X Y Z : Ob} {f : S ⟶ X} {g : S ⟶ Y}
    {iL : X ⟶ (X +ₜ Y)} {iR : Y ⟶ (X +ₜ Y)}
    {c : (X +ₜ Y) ⟶ Z} {u : X ⟶ Z} {v : Y ⟶ Z}
    {hp : (u ∘ f) ≅ (v ∘ g)}
    {p₁ : (c ∘ iL) ≅ u} {p₂ : (c ∘ iR) ≅ v}
    (hhp : hp.isPure = Bool.true) (hp₁ : p₁.isPure = Bool.true) (hp₂ : p₂.isPure = Bool.true) :
    (pushoutEqGenOf f g iL iR c hp p₁ p₂).isPure = Bool.true := by prove_pure

private theorem pushoutEqGen_isPure {S X Y Z : Ob} {f : S ⟶ X} {g : S ⟶ Y}
    {u : X ⟶ Z} {v : Y ⟶ Z} {hp : (u ∘ f) ≅ (v ∘ g)}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) (hhp : hp.isPure = Bool.true) :
    (pushoutEqGen f g u v hp).isPure = Bool.true :=
  have _ := @copair1Of_isPure
  have _ := @copair2Of_isPure
  have _ := @pushoutEqGenOf_isPure
  have _ := @theSubMono_isPure
  have _ := @theSurjOf_isPure
  have _ := @theOf_isPure
  have _ := @theSpecOf_isPure
  by prove_pure

theorem pushoutLift_isPure {S X Y Z : Ob} {f : S ⟶ X} {g : S ⟶ Y}
    {u : X ⟶ Z} {v : Y ⟶ Z} {hp : (u ∘ f) ≅ (v ∘ g)}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) (hhp : hp.isPure = Bool.true) :
    (pushoutLift f g u v hp).isPure = Bool.true :=
  have _ := pushoutEqGen_isPure hf hg hhp
  have _ := @copair1Of_isPure
  have _ := @copair2Of_isPure
  have _ := @pushoutEqGenOf_isPure
  have _ := @theSubMono_isPure
  have _ := @theSurjOf_isPure
  have _ := @theOf_isPure
  have _ := @theSpecOf_isPure
  by prove_pure

-- ============================================================
-- O(1) Shape and Extensional-Equality Lemmas
-- ============================================================

theorem compLiftUnique_extEq {Δ Γ : Ob} (φ : Pred Γ) {a b : Δ ⟶ Comp φ}
    (p : (compInc φ ∘ a) ≅ (compInc φ ∘ b)) :
    (compLiftUnique φ p).extEq = false := by
  dsimp only [compLiftUnique]
  exact Proof.toMonic_extEq (compIncMono φ) p rfl (compIncMono_extEq φ)

theorem quotIndParam_extEq {P X : Ob} (E : EquivRel X) (ρ : Pred (P ×ₜ quotOb E))
    (h : Valid (ρ ∘ (Mor.id (X := P) ×ₘ quotProj E))) :
    (quotIndParam E ρ h).extEq = false :=
  Protop.Proof.imElimParam_extEq _ _ _

theorem quotInd_extEq {X : Ob} (E : EquivRel X) (ρ : Pred (quotOb E))
    (h : Valid (ρ ∘ quotProj E)) :
    (quotInd E ρ h).extEq = false := by
  dsimp only [quotInd]
  exact validCong_extEq_of_h _ _ (validSubst_extEq _ _ (quotIndParam_extEq _ _ _))

theorem quotInd2_extEq {X Y : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y)
    (ρ : Pred (quotOb E₁ ×ₜ quotOb E₂))
    (h : Valid (ρ ∘ (quotProj E₁ ×ₘ quotProj E₂))) :
    (quotInd2 E₁ E₂ ρ h).extEq = false :=
  quotIndParam_extEq E₂ ρ _

theorem quotInd3_extEq {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (E₃ : EquivRel Z)
    (ρ : Pred ((quotOb E₁ ×ₜ quotOb E₂) ×ₜ quotOb E₃))
    (h : Valid (ρ ∘ ((quotProj E₁ ×ₘ quotProj E₂) ×ₘ quotProj E₃))) :
    (quotInd3 E₁ E₂ E₃ ρ h).extEq = false :=
  quotIndParam_extEq E₃ ρ _

theorem quotUniq_extEq {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :
    (quotUniq E f hResp).extEq = false := rfl

private theorem quotParamUniq_extEq {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotParamUniq E f hResp).extEq = false := rfl

private theorem quotUniq2_extEq {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotUniq2 E₁ E₂ f hResp₁ hResp₂).extEq = false := rfl

theorem quotLift_shape {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd))) :
    (quotLift E f hResp).shape = .other :=
  Mor.comp_shape_other _ _ (Mor.imDescParam_shape_other _ _ _)

theorem quotLiftParam_shape {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotLiftParam E f hResp).shape = .other :=
  Mor.imDescParam_shape_other _ _ _

theorem quotLift2_shape {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))) :
    (quotLift2 E₁ E₂ f hResp₁ hResp₂).shape = .other :=
  Mor.comp_shape_other _ _ (Mor.imDescParam_shape_other _ _ _)

theorem quotBetaParam_extEq {P X Z : Ob} (E : EquivRel X) (f : (P ×ₜ X) ⟶ Z)
    (hResp : (E.rel ∘ Mor.snd : Pred (P ×ₜ (X ×ₜ X))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))
    (hZ : Z.kind.isDiscrete = false) :
    (quotBetaParam E f hResp).extEq = false :=
  hZ

theorem quotBeta_extEq {X Z : Ob} (E : EquivRel X) (f : X ⟶ Z)
    (hResp : E.rel ⊢ₜ ((f ∘ Mor.fst) =ₜ (f ∘ Mor.snd)))
    (hZ : Z.kind.isDiscrete = false) :
    (quotBeta E f hResp).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ hZ
    (Protop.Proof.trans_extEq_of_right _ _ hZ
      (Protop.Proof.trans_extEq_of_right _ _ hZ
        (Protop.Proof.trans_extEq_of_left _ _ hZ
          (Protop.Proof.cong_extEq_of_left _ _ hZ (quotBetaParam_extEq E (f ∘ Mor.snd) (quotRespToParam E f hResp) hZ)))))

theorem quotBeta2_extEq {X Y Z : Ob} (E₁ : EquivRel X) (E₂ : EquivRel Y) (f : (X ×ₜ Y) ⟶ Z)
    (hResp₁ : (E₁.rel ∘ Mor.fst : Pred ((X ×ₜ X) ×ₜ Y)) ⊢ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (f ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)))
    (hResp₂ : (E₂.rel ∘ Mor.snd : Pred (X ×ₜ (Y ×ₜ Y))) ⊢ₜ
      ((f ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (f ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))
    (hZ : Z.kind.isDiscrete = false) :
    (quotBeta2 E₁ E₂ f hResp₁ hResp₂).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ hZ
    (Protop.Proof.trans_extEq_of_right _ _ hZ
      (Protop.Proof.trans_extEq_of_right _ _ hZ
        (Protop.Proof.trans_extEq_of_left _ _ hZ
          (Protop.Proof.cong_extEq_of_left _ _ hZ
            (Protop.Proof.trans_extEq_of_right _ _ hZ
              (Protop.Proof.trans_extEq_of_left _ _ hZ
                (Protop.Proof.cong_extEq_of_left _ _ hZ
                  (quotBetaParam_extEq E₁ (quotLift2Stage1 E₂ f hResp₂) (quotLift2Resp1 E₁ E₂ f hResp₁ hResp₂) hZ))))))))

end Protop.Internal
