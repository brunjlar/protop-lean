import Protop.Internal.Core

set_option relaxedAutoImplicit false

namespace Protop.Internal

open Protop

-- ============================================================
-- 1. Truth (⊤) and Conjunction (∧ₜ)
-- ============================================================

def tt {Γ : Ob} : Pred Γ :=
  Mor.true ∘ Mor.bang Γ

def ttValid (Γ : Ob) : Valid (tt (Γ := Γ)) :=
  Protop.Proof.refl _

def ttIntro {Γ : Ob} (φ : Pred Γ) : φ ⊢ₜ tt :=
  entailsOfValid φ (ttValid Γ)

def ttSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (tt (Γ := Γ) ∘ σ) ≅ tt :=
  Protop.Proof.ass Mor.true (Mor.bang Γ) σ ⟫
  Proof.compCongR Mor.true (Proof.bangComp σ)

def validOfTtEntails {Γ : Ob} {φ : Pred Γ} (h : tt ⊢ₜ φ) : Valid φ :=
  validOfEntails (ttValid Γ) h

def truePair : Ob.top ⟶ (Ob.omega ×ₜ Ob.omega) :=
  Mor.pair Mor.true Mor.true

def truePairMono : Mor.pi1 truePair truePair ≅ Mor.pi2 truePair truePair :=
  Protop.Proof.term _ _

def andOp : (Ob.omega ×ₜ Ob.omega) ⟶ Ob.omega :=
  Mor.chi truePairMono

def and {Γ : Ob} (φ ψ : Pred Γ) : Pred Γ :=
  andOp ∘ Mor.pair φ ψ

scoped infixr:35 " ∧ₜ " => and

def andSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (φ ψ : Pred Γ) :
    ((φ ∧ₜ ψ) ∘ σ) ≅ ((φ ∘ σ) ∧ₜ (ψ ∘ σ)) :=
  Protop.Proof.ass andOp (Mor.pair φ ψ) σ ⟫
  Proof.compCongR andOp (Protop.Proof.pairComp φ ψ σ)

def andCong {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ} (hφ : φ₁ ≅ φ₂) (hψ : ψ₁ ≅ ψ₂) :
    (φ₁ ∧ₜ ψ₁) ≅ (φ₂ ∧ₜ ψ₂) :=
  Proof.compCongR andOp (Protop.Proof.pairCong hφ hψ)

def andIntroValid {Γ : Ob} {φ ψ : Pred Γ} (hφ : Valid φ) (hψ : Valid ψ) :
    Valid (φ ∧ₜ ψ) :=
  let pairEq : Mor.pair φ ψ ≅ (truePair ∘ Mor.bang Γ) :=
    Protop.Proof.pairCong hφ hψ ⟫
    Protop.Proof.sym (Protop.Proof.pairComp Mor.true Mor.true (Mor.bang Γ))
  Proof.compCongR andOp pairEq ⟫
  Protop.Proof.sym (Protop.Proof.ass andOp truePair (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.chiComm truePairMono) (Mor.bang Γ) ⟫
  Protop.Proof.ass Mor.true (Mor.bang Ob.top) (Mor.bang Γ) ⟫
  Proof.compCongR Mor.true (Protop.Proof.term _ _)

theorem andIntroValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (hφ : Valid φ) (hψ : Valid ψ) :
    (andIntroValid hφ hψ).extEq = false := by
  dsimp only [andIntroValid]
  refine Protop.Proof.trans_extEq_of_right _ _ rfl ?_
  refine Protop.Proof.trans_extEq_of_right _ _ rfl ?_
  refine Protop.Proof.trans_extEq_of_left _ _ rfl ?_
  exact Protop.Proof.cong_extEq_of_left _ _ rfl (Protop.Proof.chiComm_extEq truePairMono)

def andIntro {Γ : Ob} {θ φ ψ : Pred Γ} (hφ : θ ⊢ₜ φ) (hψ : θ ⊢ₜ ψ) :
    θ ⊢ₜ (φ ∧ₜ ψ) :=
  validCong (Protop.Proof.sym (andSubst (compInc θ) φ ψ)) (andIntroValid hφ hψ)

def andProj1 : Valid (Mor.fst ∘ compInc andOp) :=
  let i := compInc andOp
  let w := Mor.omegaOf truePairMono i (compIncValid andOp)
  let comm : (truePair ∘ w) ≅ i :=
    Protop.Proof.omegaOfComm truePairMono i (compIncValid andOp)
  Proof.compCongR Mor.fst (Protop.Proof.sym comm) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.fst truePair w) ⟫
  Proof.compCongL (Protop.Proof.pair1 Mor.true Mor.true) w ⟫
  Proof.compCongR Mor.true (Protop.Proof.term _ _)

def andProj2 : Valid (Mor.snd ∘ compInc andOp) :=
  let i := compInc andOp
  let w := Mor.omegaOf truePairMono i (compIncValid andOp)
  let comm : (truePair ∘ w) ≅ i :=
    Protop.Proof.omegaOfComm truePairMono i (compIncValid andOp)
  Proof.compCongR Mor.snd (Protop.Proof.sym comm) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd truePair w) ⟫
  Proof.compCongL (Protop.Proof.pair2 Mor.true Mor.true) w ⟫
  Proof.compCongR Mor.true (Protop.Proof.term _ _)

def andElim1Valid {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ∧ₜ ψ)) : Valid φ :=
  let lft := compLift andOp (Mor.pair φ ψ) h
  Protop.Proof.sym (Protop.Proof.pair1 φ ψ) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.sym (compLiftComm andOp (Mor.pair φ ψ) h)) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.fst (compInc andOp) lft) ⟫
  Proof.compCongL andProj1 lft ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp andOp)) lft ⟫
  Proof.compCongR Mor.true (Proof.bangComp lft)

def andElim2Valid {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ∧ₜ ψ)) : Valid ψ :=
  let lft := compLift andOp (Mor.pair φ ψ) h
  Protop.Proof.sym (Protop.Proof.pair2 φ ψ) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.sym (compLiftComm andOp (Mor.pair φ ψ) h)) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd (compInc andOp) lft) ⟫
  Proof.compCongL andProj2 lft ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp andOp)) lft ⟫
  Proof.compCongR Mor.true (Proof.bangComp lft)

def andElim1 {Γ : Ob} (φ ψ : Pred Γ) : (φ ∧ₜ ψ) ⊢ₜ φ :=
  andElim1Valid (validCong (andSubst (compInc (φ ∧ₜ ψ)) φ ψ) (compIncValid (φ ∧ₜ ψ)))

def andElim2 {Γ : Ob} (φ ψ : Pred Γ) : (φ ∧ₜ ψ) ⊢ₜ ψ :=
  andElim2Valid (validCong (andSubst (compInc (φ ∧ₜ ψ)) φ ψ) (compIncValid (φ ∧ₜ ψ)))

def andElim1Ctx {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ∧ₜ ψ)) : θ ⊢ₜ φ :=
  entailsTrans h (andElim1 φ ψ)

def andElim2Ctx {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ∧ₜ ψ)) : θ ⊢ₜ ψ :=
  entailsTrans h (andElim2 φ ψ)

def andSymm {Γ : Ob} (φ ψ : Pred Γ) : (φ ∧ₜ ψ) ⊢ₜ (ψ ∧ₜ φ) :=
  andIntro (andElim2 φ ψ) (andElim1 φ ψ)

def andAssocL {Γ : Ob} (φ ψ ρ : Pred Γ) : (φ ∧ₜ (ψ ∧ₜ ρ)) ⊢ₜ ((φ ∧ₜ ψ) ∧ₜ ρ) :=
  andIntro
    (andIntro (andElim1 φ (ψ ∧ₜ ρ)) (andElim1Ctx (andElim2 φ (ψ ∧ₜ ρ))))
    (andElim2Ctx (andElim2 φ (ψ ∧ₜ ρ)))

def andAssocR {Γ : Ob} (φ ψ ρ : Pred Γ) : ((φ ∧ₜ ψ) ∧ₜ ρ) ⊢ₜ (φ ∧ₜ (ψ ∧ₜ ρ)) :=
  andIntro
    (andElim1Ctx (andElim1 (φ ∧ₜ ψ) ρ))
    (andIntro (andElim2Ctx (andElim1 (φ ∧ₜ ψ) ρ)) (andElim2 (φ ∧ₜ ψ) ρ))

def andMono {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    (h₁ : φ₁ ⊢ₜ φ₂) (h₂ : ψ₁ ⊢ₜ ψ₂) : (φ₁ ∧ₜ ψ₁) ⊢ₜ (φ₂ ∧ₜ ψ₂) :=
  andIntro (entailsTrans (andElim1 φ₁ ψ₁) h₁) (entailsTrans (andElim2 φ₁ ψ₁) h₂)

def compAndLift {Δ Γ : Ob} (φ ψ : Pred Γ) (u : Δ ⟶ Γ)
    (hφ : Valid (φ ∘ u)) (hψ : Valid (ψ ∘ u)) : Δ ⟶ Comp (φ ∧ₜ ψ) :=
  compLift (φ ∧ₜ ψ) u (validCong (Protop.Proof.sym (andSubst u φ ψ)) (andIntroValid hφ hψ))

-- ============================================================
-- 2. Internal Equality (=ₜ)
-- ============================================================

def diagMono (X : Ob) : Mor.pi1 (diag X) (diag X) ≅ Mor.pi2 (diag X) (diag X) :=
  let p₁ := Mor.pi1 (diag X) (diag X)
  let p₂ := Mor.pi2 (diag X) (diag X)
  let h₁ : p₁ ≅ (Mor.fst ∘ (diag X ∘ p₁)) :=
    Protop.Proof.sym (Protop.Proof.leftId p₁) ⟫
    Proof.compCongL (Protop.Proof.sym (Protop.Proof.pair1 Mor.id Mor.id)) p₁ ⟫
    Protop.Proof.ass Mor.fst (diag X) p₁
  let h₂ : (Mor.fst ∘ (diag X ∘ p₂)) ≅ p₂ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (diag X) p₂) ⟫
    Proof.compCongL (Protop.Proof.pair1 Mor.id Mor.id) p₂ ⟫
    Protop.Proof.leftId p₂
  h₁ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pi1Pi2 (diag X) (diag X)) ⟫ h₂

def eqOp (X : Ob) : (X ×ₜ X) ⟶ Ob.omega :=
  Mor.chi (diagMono X)

def eq {Γ X : Ob} (t u : Γ ⟶ X) : Pred Γ :=
  eqOp X ∘ Mor.pair t u

scoped infix:50 " =ₜ " => eq

def eqSubstMap {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (t u : Γ ⟶ X) :
    ((t =ₜ u) ∘ σ) ≅ ((t ∘ σ) =ₜ (u ∘ σ)) :=
  Protop.Proof.ass (eqOp X) (Mor.pair t u) σ ⟫
  Proof.compCongR (eqOp X) (Protop.Proof.pairComp t u σ)

def eqCongTerm {Γ X : Ob} {t₁ t₂ u₁ u₂ : Γ ⟶ X}
    (pt : t₁ ≅ t₂) (pu : u₁ ≅ u₂) : (t₁ =ₜ u₁) ≅ (t₂ =ₜ u₂) :=
  Proof.compCongR (eqOp X) (Protop.Proof.pairCong pt pu)

def eqRefl {Γ X : Ob} (t : Γ ⟶ X) : Valid (t =ₜ t) :=
  let pairDiag : Mor.pair t t ≅ (diag X ∘ t) :=
    Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.leftId t))
      (Protop.Proof.sym (Protop.Proof.leftId t)) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp Mor.id Mor.id t)
  Proof.compCongR (eqOp X) pairDiag ⟫
  Protop.Proof.sym (Protop.Proof.ass (eqOp X) (diag X) t) ⟫
  Proof.compCongL (Protop.Proof.chiComm (diagMono X)) t ⟫
  Protop.Proof.ass Mor.true (Mor.bang X) t ⟫
  Proof.compCongR Mor.true (Proof.bangComp t)

def eqReflEntails {Γ X : Ob} (φ : Pred Γ) (t : Γ ⟶ X) : φ ⊢ₜ (t =ₜ t) :=
  entailsOfValid φ (eqRefl t)

def eqOfProof {Γ X : Ob} {t u : Γ ⟶ X} (p : t ≅ u) : Valid (t =ₜ u) :=
  validCong (eqCongTerm (Protop.Proof.refl t) p) (eqRefl t)

def eqProjEq (X : Ob) :
    (Mor.fst ∘ compInc (eqOp X)) ≅ (Mor.snd ∘ compInc (eqOp X)) :=
  let i := compInc (eqOp X)
  let w := Mor.omegaOf (diagMono X) i (compIncValid (eqOp X))
  let comm : (diag X ∘ w) ≅ i :=
    Protop.Proof.omegaOfComm (diagMono X) i (compIncValid (eqOp X))
  let hw₁ : (Mor.fst ∘ i) ≅ w :=
    Proof.compCongR Mor.fst (Protop.Proof.sym comm) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (diag X) w) ⟫
    Proof.compCongL (Protop.Proof.pair1 Mor.id Mor.id) w ⟫
    Protop.Proof.leftId w
  let hw₂ : w ≅ (Mor.snd ∘ i) :=
    Protop.Proof.sym (Protop.Proof.leftId w) ⟫
    Proof.compCongL (Protop.Proof.sym (Protop.Proof.pair2 Mor.id Mor.id)) w ⟫
    Protop.Proof.ass Mor.snd (diag X) w ⟫
    Proof.compCongR Mor.snd comm
  hw₁ ⟫ hw₂

def proofOfEq {Γ X : Ob} {t u : Γ ⟶ X} (h : Valid (t =ₜ u)) : t ≅ u :=
  Protop.Proof.diagElim (diagMono X) t u h

def eqElim {Γ X : Ob} {φ : Pred Γ} {t u : Γ ⟶ X} (h : φ ⊢ₜ (t =ₜ u)) :
    (t ∘ compInc φ) ≅ (u ∘ compInc φ) :=
  proofOfEq (validCong (eqSubstMap (compInc φ) t u) h)

def eqSymm {Γ X : Ob} {φ : Pred Γ} {t u : Γ ⟶ X} (h : φ ⊢ₜ (t =ₜ u)) :
    φ ⊢ₜ (u =ₜ t) :=
  let p := Protop.Proof.sym (eqElim h)
  validCong (Protop.Proof.sym (eqSubstMap (compInc φ) u t)) (eqOfProof p)

def eqTrans {Γ X : Ob} {φ : Pred Γ} {t u v : Γ ⟶ X}
    (h₁ : φ ⊢ₜ (t =ₜ u)) (h₂ : φ ⊢ₜ (u =ₜ v)) : φ ⊢ₜ (t =ₜ v) :=
  let p := eqElim h₁ ⟫ eqElim h₂
  validCong (Protop.Proof.sym (eqSubstMap (compInc φ) t v)) (eqOfProof p)

def eqCong {Γ X Y : Ob} {φ : Pred Γ} (f : X ⟶ Y) {t u : Γ ⟶ X}
    (h : φ ⊢ₜ (t =ₜ u)) : φ ⊢ₜ ((f ∘ t) =ₜ (f ∘ u)) :=
  let p := Protop.Proof.ass f t (compInc φ) ⟫
    Proof.compCongR f (eqElim h) ⟫
    Protop.Proof.sym (Protop.Proof.ass f u (compInc φ))
  validCong (Protop.Proof.sym (eqSubstMap (compInc φ) (f ∘ t) (f ∘ u))) (eqOfProof p)

def eqSubstPred {Γ X : Ob} {θ : Pred Γ} (P : Pred (Γ ×ₜ X)) {t u : Γ ⟶ X}
    (heq : θ ⊢ₜ (t =ₜ u)) (hp : θ ⊢ₜ (P ∘ Mor.pair Mor.id t)) :
    θ ⊢ₜ (P ∘ Mor.pair Mor.id u) :=
  let i := compInc θ
  let pairEq : (Mor.pair Mor.id u ∘ i) ≅ (Mor.pair Mor.id t ∘ i) :=
    Protop.Proof.pairComp Mor.id u i ⟫
    Protop.Proof.pairCong (Protop.Proof.refl (Mor.id ∘ i)) (Protop.Proof.sym (eqElim heq)) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp Mor.id t i)
  Protop.Proof.ass P (Mor.pair Mor.id u) i ⟫
  Proof.compCongR P pairEq ⟫
  Protop.Proof.sym (Protop.Proof.ass P (Mor.pair Mor.id t) i) ⟫
  hp

-- ============================================================
-- 3. Implication (⇒ₜ) and Bi-implication (⇔ₜ)
-- ============================================================

def impOp : (Ob.omega ×ₜ Ob.omega) ⟶ Ob.omega :=
  eqOp Ob.omega ∘ Mor.pair andOp Mor.fst

def imp {Γ : Ob} (φ ψ : Pred Γ) : Pred Γ :=
  impOp ∘ Mor.pair φ ψ

scoped infixr:25 " ⇒ₜ " => imp

def impSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (φ ψ : Pred Γ) :
    ((φ ⇒ₜ ψ) ∘ σ) ≅ ((φ ∘ σ) ⇒ₜ (ψ ∘ σ)) :=
  Protop.Proof.ass impOp (Mor.pair φ ψ) σ ⟫
  Proof.compCongR impOp (Protop.Proof.pairComp φ ψ σ)

def impCong {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ} (hφ : φ₁ ≅ φ₂) (hψ : ψ₁ ≅ ψ₂) :
    (φ₁ ⇒ₜ ψ₁) ≅ (φ₂ ⇒ₜ ψ₂) :=
  Proof.compCongR impOp (Protop.Proof.pairCong hφ hψ)

def impAsEq {Γ : Ob} (φ ψ : Pred Γ) : (φ ⇒ₜ ψ) ≅ ((φ ∧ₜ ψ) =ₜ φ) :=
  Protop.Proof.ass (eqOp Ob.omega) (Mor.pair andOp Mor.fst) (Mor.pair φ ψ) ⟫
  Proof.compCongR (eqOp Ob.omega)
    (Protop.Proof.pairComp andOp Mor.fst (Mor.pair φ ψ) ⟫
     Protop.Proof.pairCong (Protop.Proof.refl (φ ∧ₜ ψ)) (Protop.Proof.pair1 φ ψ))

def impIntro {Γ : Ob} {θ φ ψ : Pred Γ} (h : (θ ∧ₜ φ) ⊢ₜ ψ) :
    θ ⊢ₜ (φ ⇒ₜ ψ) :=
  let i := compInc θ
  let j := compInc (φ ∘ i)
  let hθij : Valid (θ ∘ (i ∘ j)) :=
    Protop.Proof.sym (Protop.Proof.ass θ i j) ⟫
    validSubst j (compIncValid θ)
  let hφij : Valid (φ ∘ (i ∘ j)) :=
    Protop.Proof.sym (Protop.Proof.ass φ i j) ⟫
    compIncValid (φ ∘ i)
  let lift : Comp (φ ∘ i) ⟶ Comp (θ ∧ₜ φ) := compAndLift θ φ (i ∘ j) hθij hφij
  let hψij : (φ ∘ i) ⊢ₜ (ψ ∘ i) :=
    Protop.Proof.ass ψ i j ⟫
    Proof.compCongR ψ (Protop.Proof.sym (compLiftComm (θ ∧ₜ φ) (i ∘ j) _)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ψ (compInc (θ ∧ₜ φ)) lift) ⟫
    Proof.compCongL h lift ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Comp (θ ∧ₜ φ))) lift ⟫
    Proof.compCongR Mor.true (Proof.bangComp lift)
  let fwd : ((φ ∘ i) ∧ₜ (ψ ∘ i)) ⊢ₜ (φ ∘ i) := andElim1 (φ ∘ i) (ψ ∘ i)
  let bwd : (φ ∘ i) ⊢ₜ ((φ ∘ i) ∧ₜ (ψ ∘ i)) := andIntro (entailsRefl (φ ∘ i)) hψij
  let eqAnd : ((φ ∘ i) ∧ₜ (ψ ∘ i)) ≅ (φ ∘ i) := entailsAntisym fwd bwd
  let hValidEq : Valid (((φ ∧ₜ ψ) ∘ i) =ₜ (φ ∘ i)) :=
    validCong (eqCongTerm (Protop.Proof.sym (andSubst i φ ψ)) (Protop.Proof.refl (φ ∘ i)))
      (eqOfProof eqAnd)
  validCong
    (eqCongTerm (Protop.Proof.refl ((φ ∧ₜ ψ) ∘ i)) (Protop.Proof.refl (φ ∘ i)) ⟫
     Protop.Proof.sym (eqSubstMap i (φ ∧ₜ ψ) φ) ⟫
     Proof.compCongL (Protop.Proof.sym (impAsEq φ ψ)) i)
    hValidEq

private def impIntroSwap {Γ : Ob} {θ φ ψ : Pred Γ} (h : (φ ∧ₜ θ) ⊢ₜ ψ) :
    θ ⊢ₜ (φ ⇒ₜ ψ) :=
  let i := compInc θ
  let j := compInc (φ ∘ i)
  let hθij : Valid (θ ∘ (i ∘ j)) :=
    Protop.Proof.sym (Protop.Proof.ass θ i j) ⟫
    validSubst j (compIncValid θ)
  let hφij : Valid (φ ∘ (i ∘ j)) :=
    Protop.Proof.sym (Protop.Proof.ass φ i j) ⟫
    compIncValid (φ ∘ i)
  let lift : Comp (φ ∘ i) ⟶ Comp (φ ∧ₜ θ) := compAndLift φ θ (i ∘ j) hφij hθij
  let hψij : (φ ∘ i) ⊢ₜ (ψ ∘ i) :=
    Protop.Proof.ass ψ i j ⟫
    Proof.compCongR ψ (Protop.Proof.sym (compLiftComm (φ ∧ₜ θ) (i ∘ j) _)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ψ (compInc (φ ∧ₜ θ)) lift) ⟫
    Proof.compCongL h lift ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Comp (φ ∧ₜ θ))) lift ⟫
    Proof.compCongR Mor.true (Proof.bangComp lift)
  let fwd : ((φ ∘ i) ∧ₜ (ψ ∘ i)) ⊢ₜ (φ ∘ i) := andElim1 (φ ∘ i) (ψ ∘ i)
  let bwd : (φ ∘ i) ⊢ₜ ((φ ∘ i) ∧ₜ (ψ ∘ i)) := andIntro (entailsRefl (φ ∘ i)) hψij
  let eqAnd : ((φ ∘ i) ∧ₜ (ψ ∘ i)) ≅ (φ ∘ i) := entailsAntisym fwd bwd
  let hValidEq : Valid (((φ ∧ₜ ψ) ∘ i) =ₜ (φ ∘ i)) :=
    validCong (eqCongTerm (Protop.Proof.sym (andSubst i φ ψ)) (Protop.Proof.refl (φ ∘ i)))
      (eqOfProof eqAnd)
  validCong
    (eqCongTerm (Protop.Proof.refl ((φ ∧ₜ ψ) ∘ i)) (Protop.Proof.refl (φ ∘ i)) ⟫
     Protop.Proof.sym (eqSubstMap i (φ ∧ₜ ψ) φ) ⟫
     Proof.compCongL (Protop.Proof.sym (impAsEq φ ψ)) i)
    hValidEq

def impElimValid {Γ : Ob} {φ ψ : Pred Γ} (himp : Valid (φ ⇒ₜ ψ)) (hφ : Valid φ) :
    Valid ψ :=
  let eqAnd : (φ ∧ₜ ψ) ≅ φ := proofOfEq (validCong (impAsEq φ ψ) himp)
  andElim2Valid (validCong (Protop.Proof.sym eqAnd) hφ)

def impElim {Γ : Ob} {θ φ ψ : Pred Γ} (himp : θ ⊢ₜ (φ ⇒ₜ ψ)) (hφ : θ ⊢ₜ φ) :
    θ ⊢ₜ ψ :=
  impElimValid (validCong (impSubst (compInc θ) φ ψ) himp) hφ

def impElimMod {Γ : Ob} (φ ψ : Pred Γ) : (φ ∧ₜ (φ ⇒ₜ ψ)) ⊢ₜ ψ :=
  impElim (andElim2 φ (φ ⇒ₜ ψ)) (andElim1 φ (φ ⇒ₜ ψ))

def impRefl {Γ : Ob} (φ : Pred Γ) : Valid (φ ⇒ₜ φ) :=
  let eqAnd : (φ ∧ₜ φ) ≅ φ :=
    entailsAntisym (andElim1 φ φ) (andIntro (entailsRefl φ) (entailsRefl φ))
  validCong (Protop.Proof.sym (impAsEq φ φ)) (eqOfProof eqAnd)

def impTrans {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    (h₁ : θ ⊢ₜ (φ ⇒ₜ ψ)) (h₂ : θ ⊢ₜ (ψ ⇒ₜ ρ)) : θ ⊢ₜ (φ ⇒ₜ ρ) :=
  impIntro (impElim (entailsTrans (andElim1 θ φ) h₂)
    (impElim (entailsTrans (andElim1 θ φ) h₁) (andElim2 θ φ)))

def impIntroValid {Γ : Ob} {φ ψ : Pred Γ} (h : φ ⊢ₜ ψ) : Valid (φ ⇒ₜ ψ) :=
  let eqAnd : (φ ∧ₜ ψ) ≅ φ :=
    entailsAntisym (andElim1 φ ψ) (andIntro (entailsRefl φ) h)
  validCong (Protop.Proof.sym (impAsEq φ ψ)) (eqOfProof eqAnd)

def entailsOfImpValid {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ⇒ₜ ψ)) : φ ⊢ₜ ψ :=
  impElim (entailsOfValid φ h) (entailsRefl φ)

def iff {Γ : Ob} (φ ψ : Pred Γ) : Pred Γ :=
  (φ ⇒ₜ ψ) ∧ₜ (ψ ⇒ₜ φ)

scoped infix:20 " ⇔ₜ " => iff

def iffSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (φ ψ : Pred Γ) :
    ((φ ⇔ₜ ψ) ∘ σ) ≅ ((φ ∘ σ) ⇔ₜ (ψ ∘ σ)) :=
  andSubst σ (φ ⇒ₜ ψ) (ψ ⇒ₜ φ) ⟫
  andCong (impSubst σ φ ψ) (impSubst σ ψ φ)

def iffCong {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ} (hφ : φ₁ ≅ φ₂) (hψ : ψ₁ ≅ ψ₂) :
    (φ₁ ⇔ₜ ψ₁) ≅ (φ₂ ⇔ₜ ψ₂) :=
  andCong (impCong hφ hψ) (impCong hψ hφ)

def iffIntro {Γ : Ob} {θ φ ψ : Pred Γ}
    (h₁ : (θ ∧ₜ φ) ⊢ₜ ψ) (h₂ : (θ ∧ₜ ψ) ⊢ₜ φ) : θ ⊢ₜ (φ ⇔ₜ ψ) :=
  andIntro (impIntro h₁) (impIntro h₂)

def iffElim1 {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ⇔ₜ ψ)) : θ ⊢ₜ (φ ⇒ₜ ψ) :=
  andElim1Ctx h

def iffElim2 {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ⇔ₜ ψ)) : θ ⊢ₜ (ψ ⇒ₜ φ) :=
  andElim2Ctx h

def iffToEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ⇔ₜ ψ)) : φ ≅ ψ :=
  let h₁ : φ ⊢ₜ ψ := entailsOfImpValid (andElim1Valid h)
  let h₂ : ψ ⊢ₜ φ := entailsOfImpValid (andElim2Valid h)
  entailsAntisym h₁ h₂

def iffToEqEntails {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ⇔ₜ ψ)) :
    θ ⊢ₜ (φ =ₜ ψ) :=
  let i := compInc θ
  let hi : Valid ((φ ∘ i) ⇔ₜ (ψ ∘ i)) := validCong (iffSubst i φ ψ) h
  validCong (Protop.Proof.sym (eqSubstMap i φ ψ)) (eqOfProof (iffToEq hi))

-- ============================================================
-- 4. Universal Quantification (∀)
-- ============================================================

def allTrue (X : Ob) : Ob.top ⟶ (Ob.omega ^ₜ X) :=
  Mor.curry (Mor.true ∘ Mor.bang (Ob.top ×ₜ X))

def forallOp (X : Ob) : (Ob.omega ^ₜ X) ⟶ Ob.omega :=
  eqOp (Ob.omega ^ₜ X) ∘ Mor.pair Mor.id (allTrue X ∘ Mor.bang (Ob.omega ^ₜ X))

def forallₜ {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) : Pred Γ :=
  forallOp X ∘ Mor.curry φ

def forallAsEq {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) :
    forallₜ φ ≅ (Mor.curry φ =ₜ (allTrue X ∘ Mor.bang Γ)) :=
  Protop.Proof.ass (eqOp (Ob.omega ^ₜ X))
    (Mor.pair Mor.id (allTrue X ∘ Mor.bang (Ob.omega ^ₜ X))) (Mor.curry φ) ⟫
  Proof.compCongR (eqOp (Ob.omega ^ₜ X))
    (Protop.Proof.pairComp Mor.id (allTrue X ∘ Mor.bang (Ob.omega ^ₜ X)) (Mor.curry φ) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.leftId (Mor.curry φ))
       (Protop.Proof.ass (allTrue X) (Mor.bang (Ob.omega ^ₜ X)) (Mor.curry φ) ⟫
        Proof.compCongR (allTrue X) (Proof.bangComp (Mor.curry φ))))

def forallSubst {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (φ : Pred (Γ ×ₜ X)) :
    (forallₜ φ ∘ σ) ≅ forallₜ (φ ∘ (σ ×ₘ Mor.id)) :=
  Protop.Proof.ass (forallOp X) (Mor.curry φ) σ ⟫
  Proof.compCongR (forallOp X) (Proof.curryComp φ σ)

def forallCong {Γ X : Ob} {φ₁ φ₂ : Pred (Γ ×ₜ X)} (h : φ₁ ≅ φ₂) :
    forallₜ φ₁ ≅ forallₜ φ₂ :=
  Proof.compCongR (forallOp X) (Proof.curryCong h)

def forallIntro {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (h : (θ ∘ Mor.fst) ⊢ₜ φ) : θ ⊢ₜ forallₜ φ :=
  let i := compInc θ
  let u : (Comp θ ×ₜ X) ⟶ (Γ ×ₜ X) := i ×ₘ Mor.id
  let hValidAnt : Valid ((θ ∘ Mor.fst) ∘ u) :=
    Protop.Proof.ass θ Mor.fst u ⟫
    Proof.compCongR θ (Proof.fstProdMap i Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass θ i Mor.fst) ⟫
    Proof.compCongL (compIncValid θ) Mor.fst ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Comp θ)) Mor.fst ⟫
    Proof.compCongR Mor.true (Proof.bangComp Mor.fst)
  let lft := compLift (θ ∘ Mor.fst) u hValidAnt
  let hφu : Valid (φ ∘ u) :=
    Proof.compCongR φ (Protop.Proof.sym (compLiftComm (θ ∘ Mor.fst) u hValidAnt)) ⟫
    Protop.Proof.sym (Protop.Proof.ass φ (compInc (θ ∘ Mor.fst)) lft) ⟫
    Proof.compCongL h lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Comp (θ ∘ Mor.fst))) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  let hUncurry : Mor.uncurry (allTrue X ∘ Mor.bang (Comp θ)) ≅ (φ ∘ u) :=
    Proof.compCongR Mor.eval
      (Protop.Proof.pairCong
        (Protop.Proof.ass (allTrue X) (Mor.bang (Comp θ)) Mor.fst)
        (Protop.Proof.refl Mor.snd)) ⟫
    Protop.Proof.betaExp (Mor.true ∘ Mor.bang (Ob.top ×ₜ X))
      (Mor.bang (Comp θ) ∘ Mor.fst) Mor.snd ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ X)) _ ⟫
    Proof.compCongR Mor.true (Proof.bangComp _) ⟫
    Protop.Proof.sym hφu
  let eqCurry : (Mor.curry φ ∘ i) ≅ (allTrue X ∘ Mor.bang (Comp θ)) :=
    Proof.curryComp φ i ⟫
    Protop.Proof.sym (Protop.Proof.curryUnique (φ ∘ u) (allTrue X ∘ Mor.bang (Comp θ)) (p := hUncurry))
  validCong
    (eqCongTerm (Protop.Proof.refl (Mor.curry φ ∘ i))
       (Protop.Proof.sym (Protop.Proof.ass (allTrue X) (Mor.bang Γ) i ⟫
        Proof.compCongR (allTrue X) (Proof.bangComp i))) ⟫
     Protop.Proof.sym (eqSubstMap i (Mor.curry φ) (allTrue X ∘ Mor.bang Γ)) ⟫
     Proof.compCongL (Protop.Proof.sym (forallAsEq φ)) i)
    (eqOfProof eqCurry)

theorem eqRefl_extEq {Γ X : Ob} (t : Γ ⟶ X) :
    (eqRefl t).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl
        (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _))))

theorem eqOfProof_extEq {Γ X : Ob} {t u : Γ ⟶ X} (p : t ≅ u) :
    (eqOfProof p).extEq = false :=
  validCong_extEq_of_h _ _ (eqRefl_extEq t)

theorem forallIntro_extEq {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (h : (θ ∘ Mor.fst) ⊢ₜ φ) :
    (forallIntro h).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

def forallIntroValid {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (h : Valid φ) :
    Valid (forallₜ φ) :=
  let hUncurry : Mor.uncurry (allTrue X ∘ Mor.bang Γ) ≅ φ :=
    Proof.compCongR Mor.eval
      (Protop.Proof.pairCong
        (Protop.Proof.ass (allTrue X) (Mor.bang Γ) Mor.fst)
        (Protop.Proof.refl Mor.snd)) ⟫
    Protop.Proof.betaExp (Mor.true ∘ Mor.bang (Ob.top ×ₜ X)) (Mor.bang Γ ∘ Mor.fst) Mor.snd ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ X)) _ ⟫
    Proof.compCongR Mor.true (Proof.bangComp _) ⟫
    Protop.Proof.sym h
  let eqCurry : Mor.curry φ ≅ (allTrue X ∘ Mor.bang Γ) :=
    Protop.Proof.sym (Protop.Proof.curryUnique φ (allTrue X ∘ Mor.bang Γ) (p := hUncurry))
  validCong (Protop.Proof.sym (forallAsEq φ)) (eqOfProof eqCurry)

def forallOpElimValid {Γ X : Ob} {g : Γ ⟶ (Ob.omega ^ₜ X)}
    (h : Valid (forallOp X ∘ g)) (t : Γ ⟶ X) :
    Valid (Mor.eval ∘ Mor.pair g t) :=
  let hEq : Valid (g =ₜ (allTrue X ∘ Mor.bang Γ)) :=
    validCong
      (Protop.Proof.ass (eqOp (Ob.omega ^ₜ X))
         (Mor.pair Mor.id (allTrue X ∘ Mor.bang (Ob.omega ^ₜ X))) g ⟫
       Proof.compCongR (eqOp (Ob.omega ^ₜ X))
         (Protop.Proof.pairComp Mor.id (allTrue X ∘ Mor.bang (Ob.omega ^ₜ X)) g ⟫
          Protop.Proof.pairCong
            (Protop.Proof.leftId g)
            (Protop.Proof.ass (allTrue X) (Mor.bang (Ob.omega ^ₜ X)) g ⟫
             Proof.compCongR (allTrue X) (Proof.bangComp g))))
      h
  let eqG : g ≅ (allTrue X ∘ Mor.bang Γ) := proofOfEq hEq
  let rhsEq : (Mor.eval ∘ Mor.pair (allTrue X ∘ Mor.bang Γ) t) ≅ (Mor.true ∘ Mor.bang Γ) :=
    Protop.Proof.betaExp (Mor.true ∘ Mor.bang (Ob.top ×ₜ X)) (Mor.bang Γ) t ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ X)) _ ⟫
    Proof.compCongR Mor.true (Proof.bangComp _)
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqG (Protop.Proof.refl t)) ⟫ rhsEq

def forallElim {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (h : θ ⊢ₜ forallₜ φ) (t : Γ ⟶ X) : θ ⊢ₜ (φ ∘ Mor.pair Mor.id t) :=
  let i := compInc θ
  let hEqValid : Valid ((Mor.curry φ ∘ i) =ₜ (allTrue X ∘ Mor.bang (Comp θ))) :=
    validCong
      (Proof.compCongL (forallAsEq φ) i ⟫
       eqSubstMap i (Mor.curry φ) (allTrue X ∘ Mor.bang Γ) ⟫
       eqCongTerm (Protop.Proof.refl (Mor.curry φ ∘ i))
         (Protop.Proof.ass (allTrue X) (Mor.bang Γ) i ⟫
          Proof.compCongR (allTrue X) (Proof.bangComp i)))
      h
  let eqCurry : (Mor.curry φ ∘ i) ≅ (allTrue X ∘ Mor.bang (Comp θ)) := proofOfEq hEqValid
  let lhsEq : (Mor.eval ∘ Mor.pair (Mor.curry φ ∘ i) (t ∘ i)) ≅ ((φ ∘ Mor.pair Mor.id t) ∘ i) :=
    Protop.Proof.betaExp φ i (t ∘ i) ⟫
    Proof.compCongR φ
      (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.leftId i)) (Protop.Proof.refl (t ∘ i)) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp Mor.id t i)) ⟫
    Protop.Proof.sym (Protop.Proof.ass φ (Mor.pair Mor.id t) i)
  let rhsEq : (Mor.eval ∘ Mor.pair (allTrue X ∘ Mor.bang (Comp θ)) (t ∘ i)) ≅
      (Mor.true ∘ Mor.bang (Comp θ)) :=
    Protop.Proof.betaExp (Mor.true ∘ Mor.bang (Ob.top ×ₜ X)) (Mor.bang (Comp θ)) (t ∘ i) ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ X)) _ ⟫
    Proof.compCongR Mor.true (Proof.bangComp _)
  Protop.Proof.sym lhsEq ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqCurry (Protop.Proof.refl (t ∘ i))) ⟫
  rhsEq

def forallElimValid {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (h : Valid (forallₜ φ)) (t : Γ ⟶ X) :
    Valid (φ ∘ Mor.pair Mor.id t) :=
  let hEval := forallOpElimValid (g := Mor.curry φ) h t
  let hCong : (Mor.eval ∘ Mor.pair (Mor.curry φ) t) ≅ (φ ∘ Mor.pair Mor.id t) :=
    Proof.compCongR Mor.eval
      (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.rightId (Mor.curry φ))) (Protop.Proof.refl t)) ⟫
    Protop.Proof.betaExp φ Mor.id t
  validCong hCong hEval

def forallMono {Γ X : Ob} {φ ψ : Pred (Γ ×ₜ X)} (h : φ ⊢ₜ ψ) :
    forallₜ φ ⊢ₜ forallₜ ψ :=
  let θ := forallₜ φ
  let step1 : (θ ∘ Mor.fst) ⊢ₜ forallₜ (φ ∘ (Mor.fst ×ₘ Mor.id)) :=
    entailsCong
      (Protop.Proof.refl (θ ∘ Mor.fst))
      (forallSubst Mor.fst φ)
      (entailsRefl (θ ∘ Mor.fst))
  let elim : (θ ∘ Mor.fst) ⊢ₜ ((φ ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) :=
    forallElim step1 Mor.snd
  let bodyEq : ((φ ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) ≅ φ :=
    Protop.Proof.ass φ (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
    Proof.compCongR φ
      (Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫
       Proof.pairEta) ⟫
    Protop.Proof.rightId φ
  let step2 : (θ ∘ Mor.fst) ⊢ₜ φ :=
    entailsCong (Protop.Proof.refl (θ ∘ Mor.fst)) bodyEq elim
  forallIntro (entailsTrans step2 h)

-- ============================================================
-- 5. Falsehood (⊥), Negation (¬ₜ), and Disjunction (∨ₜ)
-- ============================================================

def ffOp : Ob.top ⟶ Ob.omega :=
  forallₜ (Γ := Ob.top) (X := Ob.omega) Mor.snd

def ff {Γ : Ob} : Pred Γ :=
  ffOp ∘ Mor.bang Γ

def ffSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (ff (Γ := Γ) ∘ σ) ≅ ff :=
  Protop.Proof.ass ffOp (Mor.bang Γ) σ ⟫
  Proof.compCongR ffOp (Proof.bangComp σ)

def ffElim {Γ : Ob} (ψ : Pred Γ) : ff ⊢ₜ ψ :=
  let i := compInc ff
  let hff : Valid (forallₜ (Γ := Comp ff) (X := Ob.omega) (Mor.snd ∘ (Mor.bang (Comp ff) ×ₘ Mor.id))) :=
    validCong
      (Protop.Proof.ass ffOp (Mor.bang Γ) i ⟫
       Proof.compCongR ffOp (Proof.bangComp i) ⟫
       forallSubst (Mor.bang (Comp ff)) (Mor.snd : (Ob.top ×ₜ Ob.omega) ⟶ Ob.omega))
      (compIncValid ff)
  let helim := forallElimValid hff (ψ ∘ i)
  Protop.Proof.sym (Protop.Proof.pair2 Mor.id (ψ ∘ i)) ⟫
  Proof.compCongL (Protop.Proof.sym (Protop.Proof.leftId Mor.snd)) (Mor.pair Mor.id (ψ ∘ i)) ⟫
  Proof.compCongL (Protop.Proof.sym (Proof.sndProdMap (Mor.bang (Comp ff)) Mor.id)) (Mor.pair Mor.id (ψ ∘ i)) ⟫
  helim

def ffElimCtx {Γ : Ob} {θ : Pred Γ} (h : θ ⊢ₜ ff) (ψ : Pred Γ) : θ ⊢ₜ ψ :=
  entailsTrans h (ffElim ψ)

def not {Γ : Ob} (φ : Pred Γ) : Pred Γ :=
  φ ⇒ₜ ff

scoped prefix:40 "¬ₜ" => not

def notSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (φ : Pred Γ) :
    ((¬ₜφ) ∘ σ) ≅ ¬ₜ(φ ∘ σ) :=
  impSubst σ φ ff ⟫ impCong (Protop.Proof.refl (φ ∘ σ)) (ffSubst σ)

def notCong {Γ : Ob} {φ₁ φ₂ : Pred Γ} (h : φ₁ ≅ φ₂) : (¬ₜφ₁) ≅ ¬ₜφ₂ :=
  impCong h (Protop.Proof.refl ff)

def notIntro {Γ : Ob} {θ φ : Pred Γ} (h : (θ ∧ₜ φ) ⊢ₜ ff) : θ ⊢ₜ (¬ₜφ) :=
  impIntro h

def notElim {Γ : Ob} {θ φ : Pred Γ} (hn : θ ⊢ₜ (¬ₜφ)) (hφ : θ ⊢ₜ φ) (ψ : Pred Γ) :
    θ ⊢ₜ ψ :=
  ffElimCtx (impElim hn hφ) ψ

def orBody : Pred ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) :=
  ((Mor.fst ∘ Mor.fst) ⇒ₜ Mor.snd) ⇒ₜ (((Mor.snd ∘ Mor.fst) ⇒ₜ Mor.snd) ⇒ₜ Mor.snd)

def orBodyU : Pred ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) :=
  (((Mor.fst ∘ Mor.fst) ⇒ₜ Mor.snd) ∧ₜ ((Mor.snd ∘ Mor.fst) ⇒ₜ Mor.snd)) ⇒ₜ Mor.snd

def orOp : (Ob.omega ×ₜ Ob.omega) ⟶ Ob.omega :=
  forallₜ (Γ := Ob.omega ×ₜ Ob.omega) (X := Ob.omega) orBodyU

def or {Γ : Ob} (φ ψ : Pred Γ) : Pred Γ :=
  orOp ∘ Mor.pair φ ψ

scoped infixr:30 " ∨ₜ " => or

def orSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (φ ψ : Pred Γ) :
    ((φ ∨ₜ ψ) ∘ σ) ≅ ((φ ∘ σ) ∨ₜ (ψ ∘ σ)) :=
  Protop.Proof.ass orOp (Mor.pair φ ψ) σ ⟫
  Proof.compCongR orOp (Protop.Proof.pairComp φ ψ σ)

def orCong {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ} (hφ : φ₁ ≅ φ₂) (hψ : ψ₁ ≅ ψ₂) :
    (φ₁ ∨ₜ ψ₁) ≅ (φ₂ ∨ₜ ψ₂) :=
  Proof.compCongR orOp (Protop.Proof.pairCong hφ hψ)

def orOpIntro1 : (Mor.fst : Pred (Ob.omega ×ₜ Ob.omega)) ⊢ₜ orOp := Protop.Proof.delayFalse (fun () =>
  let Ω2 := Ob.omega ×ₜ Ob.omega
  let pD : Pred (Ω2 ×ₜ Ob.omega) := Mor.fst ∘ Mor.fst
  let qD : Pred (Ω2 ×ₜ Ob.omega) := Mor.snd ∘ Mor.fst
  let rD : Pred (Ω2 ×ₜ Ob.omega) := Mor.snd
  let GD : Pred (Ω2 ×ₜ Ob.omega) := (pD ⇒ₜ rD) ∧ₜ (qD ⇒ₜ rD)
  let hBody : (pD ∧ₜ GD) ⊢ₜ rD :=
    let i := compInc (pD ∧ₜ GD)
    let hPair := validCong (andSubst i pD GD) (compIncValid (pD ∧ₜ GD))
    let hp := andElim1Valid hPair
    let hG := validCong (andSubst i (pD ⇒ₜ rD) (qD ⇒ₜ rD)) (andElim2Valid hPair)
    impElimValid (validCong (impSubst i pD rD) (andElim1Valid hG)) hp
  forallIntro (impIntro hBody)) (by exact forallIntro_extEq _)

def orOpIntro2 : (Mor.snd : Pred (Ob.omega ×ₜ Ob.omega)) ⊢ₜ orOp := Protop.Proof.delayFalse (fun () =>
  let Ω2 := Ob.omega ×ₜ Ob.omega
  let pD : Pred (Ω2 ×ₜ Ob.omega) := Mor.fst ∘ Mor.fst
  let qD : Pred (Ω2 ×ₜ Ob.omega) := Mor.snd ∘ Mor.fst
  let rD : Pred (Ω2 ×ₜ Ob.omega) := Mor.snd
  let GD : Pred (Ω2 ×ₜ Ob.omega) := (pD ⇒ₜ rD) ∧ₜ (qD ⇒ₜ rD)
  let hBody : (qD ∧ₜ GD) ⊢ₜ rD :=
    let i := compInc (qD ∧ₜ GD)
    let hPair := validCong (andSubst i qD GD) (compIncValid (qD ∧ₜ GD))
    let hq := andElim1Valid hPair
    let hG := validCong (andSubst i (pD ⇒ₜ rD) (qD ⇒ₜ rD)) (andElim2Valid hPair)
    impElimValid (validCong (impSubst i qD rD) (andElim2Valid hG)) hq
  forallIntro (impIntro hBody)) (by exact forallIntro_extEq _)

def orIntro1Valid {Γ : Ob} {φ ψ : Pred Γ} (h : Valid φ) : Valid (φ ∨ₜ ψ) :=
  let fstP : Pred (Ob.omega ×ₜ Ob.omega) := Mor.fst
  let p : Γ ⟶ (Ob.omega ×ₜ Ob.omega) := Mor.pair φ ψ
  let hFst : Valid (fstP ∘ p) := Protop.Proof.pair1 φ ψ ⟫ h
  let lft := compLift fstP p hFst
  Proof.compCongR orOp (Protop.Proof.sym (compLiftComm fstP p hFst)) ⟫
  Protop.Proof.sym (Protop.Proof.ass orOp (compInc fstP) lft) ⟫
  Proof.compCongL orOpIntro1 lft ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp fstP)) lft ⟫
  Proof.compCongR Mor.true (Proof.bangComp lft)

def orIntro2Valid {Γ : Ob} {φ ψ : Pred Γ} (h : Valid ψ) : Valid (φ ∨ₜ ψ) :=
  let sndP : Pred (Ob.omega ×ₜ Ob.omega) := Mor.snd
  let p : Γ ⟶ (Ob.omega ×ₜ Ob.omega) := Mor.pair φ ψ
  let hSnd : Valid (sndP ∘ p) := Protop.Proof.pair2 φ ψ ⟫ h
  let lft := compLift sndP p hSnd
  Proof.compCongR orOp (Protop.Proof.sym (compLiftComm sndP p hSnd)) ⟫
  Protop.Proof.sym (Protop.Proof.ass orOp (compInc sndP) lft) ⟫
  Proof.compCongL orOpIntro2 lft ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp sndP)) lft ⟫
  Proof.compCongR Mor.true (Proof.bangComp lft)

def orIntro1 {Γ : Ob} (φ ψ : Pred Γ) : φ ⊢ₜ (φ ∨ₜ ψ) :=
  validCong (Protop.Proof.sym (orSubst (compInc φ) φ ψ)) (orIntro1Valid (compIncValid φ))

def orIntro2 {Γ : Ob} (φ ψ : Pred Γ) : ψ ⊢ₜ (φ ∨ₜ ψ) :=
  validCong (Protop.Proof.sym (orSubst (compInc ψ) φ ψ)) (orIntro2Valid (compIncValid ψ))

def orIntro1Ctx {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ φ) : θ ⊢ₜ (φ ∨ₜ ψ) :=
  entailsTrans h (orIntro1 φ ψ)

def orIntro2Ctx {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ ψ) : θ ⊢ₜ (φ ∨ₜ ψ) :=
  entailsTrans h (orIntro2 φ ψ)

def orElimValid {Γ : Ob} {φ ψ ρ : Pred Γ}
    (hOr : Valid (φ ∨ₜ ψ)) (h₁ : φ ⊢ₜ ρ) (h₂ : ψ ⊢ₜ ρ) : Valid ρ :=
  let p : Γ ⟶ (Ob.omega ×ₜ Ob.omega) := Mor.pair φ ψ
  let d : Γ ⟶ ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) := Mor.pair p ρ
  let hInst0 := forallElimValid (validCong (forallSubst p orBodyU) hOr) ρ
  let eqArg : ((orBodyU ∘ (p ×ₘ Mor.id)) ∘ Mor.pair Mor.id ρ) ≅ (orBodyU ∘ d) :=
    Protop.Proof.ass orBodyU (p ×ₘ Mor.id) (Mor.pair Mor.id ρ) ⟫
    Proof.compCongR orBodyU
      (Proof.prodMapPair p Mor.id Mor.id ρ ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId p) (Protop.Proof.leftId ρ))
  let eqP : ((Mor.fst ∘ Mor.fst) ∘ d) ≅ φ :=
    Protop.Proof.ass Mor.fst Mor.fst d ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 p ρ) ⟫ Protop.Proof.pair1 φ ψ
  let eqQ : ((Mor.snd ∘ Mor.fst) ∘ d) ≅ ψ :=
    Protop.Proof.ass Mor.snd Mor.fst d ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p ρ) ⟫ Protop.Proof.pair2 φ ψ
  let eqR : (Mor.snd ∘ d) ≅ ρ := Protop.Proof.pair2 p ρ
  let eqBody : ((orBodyU ∘ (p ×ₘ Mor.id)) ∘ Mor.pair Mor.id ρ) ≅ (((φ ⇒ₜ ρ) ∧ₜ (ψ ⇒ₜ ρ)) ⇒ₜ ρ) :=
    eqArg ⟫ impSubst d _ _ ⟫ impCong
      (andSubst d _ _ ⟫ andCong (impSubst d _ _ ⟫ impCong eqP eqR) (impSubst d _ _ ⟫ impCong eqQ eqR))
      eqR
  impElimValid (validCong eqBody hInst0) (andIntroValid (impIntroValid h₁) (impIntroValid h₂))

def orElim {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    (h₁ : (θ ∧ₜ φ) ⊢ₜ ρ) (h₂ : (θ ∧ₜ ψ) ⊢ₜ ρ) :
    (θ ∧ₜ (φ ∨ₜ ψ)) ⊢ₜ ρ :=
  let i := compInc (θ ∧ₜ (φ ∨ₜ ψ))
  let hPair : Valid ((θ ∘ i) ∧ₜ ((φ ∨ₜ ψ) ∘ i)) :=
    validCong (andSubst i θ (φ ∨ₜ ψ)) (compIncValid (θ ∧ₜ (φ ∨ₜ ψ)))
  let hθ : Valid (θ ∘ i) := andElim1Valid hPair
  let hOr : Valid ((φ ∘ i) ∨ₜ (ψ ∘ i)) :=
    validCong (orSubst i φ ψ) (andElim2Valid hPair)
  let branch1 : (φ ∘ i) ⊢ₜ (ρ ∘ i) :=
    let j := compInc (φ ∘ i)
    let lft := compAndLift θ φ (i ∘ j)
      (Protop.Proof.sym (Protop.Proof.ass θ i j) ⟫ validSubst j hθ)
      (Protop.Proof.sym (Protop.Proof.ass φ i j) ⟫ compIncValid (φ ∘ i))
    Protop.Proof.ass ρ i j ⟫
    Proof.compCongR ρ (Protop.Proof.sym (compLiftComm (θ ∧ₜ φ) (i ∘ j) _)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ (compInc (θ ∧ₜ φ)) lft) ⟫
    Proof.compCongL h₁ lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  let branch2 : (ψ ∘ i) ⊢ₜ (ρ ∘ i) :=
    let j := compInc (ψ ∘ i)
    let lft := compAndLift θ ψ (i ∘ j)
      (Protop.Proof.sym (Protop.Proof.ass θ i j) ⟫ validSubst j hθ)
      (Protop.Proof.sym (Protop.Proof.ass ψ i j) ⟫ compIncValid (ψ ∘ i))
    Protop.Proof.ass ρ i j ⟫
    Proof.compCongR ρ (Protop.Proof.sym (compLiftComm (θ ∧ₜ ψ) (i ∘ j) _)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ (compInc (θ ∧ₜ ψ)) lft) ⟫
    Proof.compCongL h₂ lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  orElimValid hOr branch1 branch2

def orElimCtx {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    (hOr : θ ⊢ₜ (φ ∨ₜ ψ)) (h₁ : (θ ∧ₜ φ) ⊢ₜ ρ) (h₂ : (θ ∧ₜ ψ) ⊢ₜ ρ) :
    θ ⊢ₜ ρ :=
  let i := compInc θ
  let hθ := compIncValid θ
  let hOrI : Valid ((φ ∘ i) ∨ₜ (ψ ∘ i)) := validCong (orSubst i φ ψ) hOr
  let branch1 : (φ ∘ i) ⊢ₜ (ρ ∘ i) :=
    let j := compInc (φ ∘ i)
    let lft := compAndLift θ φ (i ∘ j)
      (Protop.Proof.sym (Protop.Proof.ass θ i j) ⟫ validSubst j hθ)
      (Protop.Proof.sym (Protop.Proof.ass φ i j) ⟫ compIncValid (φ ∘ i))
    Protop.Proof.ass ρ i j ⟫
    Proof.compCongR ρ (Protop.Proof.sym (compLiftComm (θ ∧ₜ φ) (i ∘ j) _)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ (compInc (θ ∧ₜ φ)) lft) ⟫
    Proof.compCongL h₁ lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  let branch2 : (ψ ∘ i) ⊢ₜ (ρ ∘ i) :=
    let j := compInc (ψ ∘ i)
    let lft := compAndLift θ ψ (i ∘ j)
      (Protop.Proof.sym (Protop.Proof.ass θ i j) ⟫ validSubst j hθ)
      (Protop.Proof.sym (Protop.Proof.ass ψ i j) ⟫ compIncValid (ψ ∘ i))
    Protop.Proof.ass ρ i j ⟫
    Proof.compCongR ρ (Protop.Proof.sym (compLiftComm (θ ∧ₜ ψ) (i ∘ j) _)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ρ (compInc (θ ∧ₜ ψ)) lft) ⟫
    Proof.compCongL h₂ lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  orElimValid hOrI branch1 branch2

def orUnfold {Γ : Ob} (φ ψ : Pred Γ) :
    (φ ∨ₜ ψ) ≅
      forallₜ (Γ := Γ) (X := Ob.omega)
        (((φ ∘ Mor.fst) ⇒ₜ Mor.snd) ⇒ₜ (((ψ ∘ Mor.fst) ⇒ₜ Mor.snd) ⇒ₜ Mor.snd)) :=
  let allBody : Pred (Γ ×ₜ Ob.omega) :=
    ((φ ∘ Mor.fst) ⇒ₜ Mor.snd) ⇒ₜ (((ψ ∘ Mor.fst) ⇒ₜ Mor.snd) ⇒ₜ Mor.snd)
  let rhs := forallₜ (Γ := Γ) (X := Ob.omega) allBody
  let hOrFst : (φ ∨ₜ ψ) ∘ Mor.fst ⊢ₜ ((φ ∘ Mor.fst) ∨ₜ (ψ ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl _) (orSubst Mor.fst φ ψ) (entailsRefl ((φ ∨ₜ ψ) ∘ Mor.fst))
  let hFwd : (φ ∨ₜ ψ) ⊢ₜ rhs :=
    forallIntro
      (orElimCtx hOrFst
        (impIntro (impIntro (impElim (entailsTrans (andElim1 _ _) (andElim2 _ _))
          (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _))))))
        (impIntro (impIntro (impElim (andElim2 _ _)
          (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _)))))))
  let σ : Γ ⟶ (Γ ×ₜ Ob.omega) := Mor.pair Mor.id (φ ∨ₜ ψ)
  let eqAllBody : (allBody ∘ σ) ≅ ((φ ⇒ₜ (φ ∨ₜ ψ)) ⇒ₜ ((ψ ⇒ₜ (φ ∨ₜ ψ)) ⇒ₜ (φ ∨ₜ ψ))) :=
    let pφ : ((φ ∘ Mor.fst) ∘ σ) ≅ φ :=
      Protop.Proof.ass φ Mor.fst σ ⟫ Proof.compCongR φ (Protop.Proof.pair1 Mor.id (φ ∨ₜ ψ)) ⟫ Protop.Proof.rightId φ
    let pψ : ((ψ ∘ Mor.fst) ∘ σ) ≅ ψ :=
      Protop.Proof.ass ψ Mor.fst σ ⟫ Proof.compCongR ψ (Protop.Proof.pair1 Mor.id (φ ∨ₜ ψ)) ⟫ Protop.Proof.rightId ψ
    let pR : (Mor.snd ∘ σ) ≅ (φ ∨ₜ ψ) := Protop.Proof.pair2 Mor.id (φ ∨ₜ ψ)
    impSubst σ _ _ ⟫ impCong (impSubst σ _ _ ⟫ impCong pφ pR) (impSubst σ _ _ ⟫ impCong (impSubst σ _ _ ⟫ impCong pψ pR) pR)
  let hBwd : rhs ⊢ₜ (φ ∨ₜ ψ) :=
    let hInst : rhs ⊢ₜ ((φ ⇒ₜ (φ ∨ₜ ψ)) ⇒ₜ ((ψ ⇒ₜ (φ ∨ₜ ψ)) ⇒ₜ (φ ∨ₜ ψ))) :=
      entailsCong (Protop.Proof.refl rhs) eqAllBody (forallElim (entailsRefl rhs) (φ ∨ₜ ψ))
    impElim
      (impElim hInst (entailsOfValid rhs (impIntroValid (orIntro1 φ ψ))))
      (entailsOfValid rhs (impIntroValid (orIntro2 φ ψ)))
  entailsAntisym hFwd hBwd

-- ============================================================
-- 6. Power Objects (∈ₜ, singleton, emptySet, extensionality)
-- ============================================================

def mem {Γ X : Ob} (x : Γ ⟶ X) (S : Γ ⟶ (Ob.omega ^ₜ X)) : Pred Γ :=
  Mor.eval ∘ Mor.pair S x

scoped infix:50 " ∈ₜ " => mem

def memSubst {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ X) (S : Γ ⟶ (Ob.omega ^ₜ X)) :
    ((x ∈ₜ S) ∘ σ) ≅ ((x ∘ σ) ∈ₜ (S ∘ σ)) :=
  Protop.Proof.ass Mor.eval (Mor.pair S x) σ ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp S x σ)

def memCong {Γ X : Ob} {x₁ x₂ : Γ ⟶ X} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    (px : x₁ ≅ x₂) (pS : S₁ ≅ S₂) : (x₁ ∈ₜ S₁) ≅ (x₂ ∈ₜ S₂) :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong pS px)

def memCurry {Δ Γ X : Ob} (φ : Pred (Γ ×ₜ X)) (u : Δ ⟶ Γ) (t : Δ ⟶ X) :
    (t ∈ₜ (Mor.curry φ ∘ u)) ≅ (φ ∘ Mor.pair u t) :=
  Protop.Proof.betaExp φ u t

def singleton (X : Ob) : X ⟶ (Ob.omega ^ₜ X) :=
  Mor.curry (eqOp X)

def emptySet (X : Ob) : Ob.top ⟶ (Ob.omega ^ₜ X) :=
  Mor.curry (ff (Γ := Ob.top ×ₜ X))

def memSingleton {Γ X : Ob} (x y : Γ ⟶ X) :
    (y ∈ₜ (singleton X ∘ x)) ≅ (x =ₜ y) :=
  memCurry (eqOp X) x y

def memEmptySet {Γ X : Ob} (x : Γ ⟶ X) :
    (x ∈ₜ (emptySet X ∘ Mor.bang Γ)) ≅ ff :=
  memCurry (ff (Γ := Ob.top ×ₜ X)) (Mor.bang Γ) x ⟫
  ffSubst (Mor.pair (Mor.bang Γ) x)

def singletonMono (X : Ob) :
    Mor.pi1 (singleton X) (singleton X) ≅ Mor.pi2 (singleton X) (singleton X) :=
  let p₁ := Mor.pi1 (singleton X) (singleton X)
  let p₂ := Mor.pi2 (singleton X) (singleton X)
  let heq : (p₁ ∈ₜ (singleton X ∘ p₁)) ≅ (p₁ ∈ₜ (singleton X ∘ p₂)) :=
    memCong (Protop.Proof.refl p₁) (Protop.Proof.pi1Pi2 (singleton X) (singleton X))
  let hValid : Valid (p₂ =ₜ p₁) :=
    validCong (Protop.Proof.sym (memSingleton p₁ p₁) ⟫ heq ⟫ memSingleton p₂ p₁) (eqRefl p₁)
  Protop.Proof.sym (proofOfEq hValid)

def singletonNeEmpty {Γ X : Ob} (x : Γ ⟶ X) :
    ((singleton X ∘ x) =ₜ (emptySet X ∘ Mor.bang Γ)) ⊢ₜ ff :=
  let i := compInc ((singleton X ∘ x) =ₜ (emptySet X ∘ Mor.bang Γ))
  let eqSet : ((singleton X ∘ x) ∘ i) ≅ ((emptySet X ∘ Mor.bang Γ) ∘ i) :=
    eqElim (entailsRefl ((singleton X ∘ x) =ₜ (emptySet X ∘ Mor.bang Γ)))
  let hValidS : Valid ((x ∘ i) ∈ₜ ((singleton X ∘ x) ∘ i)) :=
    validCong
      (Protop.Proof.sym (memSingleton (x ∘ i) (x ∘ i)) ⟫
       memCong (Protop.Proof.refl (x ∘ i)) (Protop.Proof.sym (Protop.Proof.ass (singleton X) x i)))
      (eqRefl (x ∘ i))
  validCong
    (memCong (Protop.Proof.refl (x ∘ i))
      (Protop.Proof.ass (emptySet X) (Mor.bang Γ) i ⟫
       Proof.compCongR (emptySet X) (Proof.bangComp i)) ⟫
     memEmptySet (x ∘ i) ⟫
     Protop.Proof.sym (ffSubst i))
    (validCong (memCong (Protop.Proof.refl (x ∘ i)) eqSet) hValidS)

def powExt {Γ X : Ob} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    (h₁ : (Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⊢ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)))
    (h₂ : (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) ⊢ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))) :
    S₁ ≅ S₂ :=
  Proof.curryExt (entailsAntisym h₁ h₂)

def powExtCtx {Γ X : Ob} {θ : Pred Γ} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    (h₁ : ((θ ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))) ⊢ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)))
    (h₂ : ((θ ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))) ⊢ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))) :
    θ ⊢ₜ (S₁ =ₜ S₂) :=
  let i := compInc θ
  let stepFwd : (Mor.snd ∈ₜ ((S₁ ∘ i) ∘ Mor.fst)) ⊢ₜ (Mor.snd ∈ₜ ((S₂ ∘ i) ∘ Mor.fst)) :=
    let ψ₁ := Mor.snd ∈ₜ ((S₁ ∘ i) ∘ Mor.fst)
    let j := compInc ψ₁
    let u := (i ×ₘ Mor.id) ∘ j
    let hθu : Valid ((θ ∘ Mor.fst) ∘ u) :=
      Protop.Proof.ass θ Mor.fst u ⟫
      Proof.compCongR θ (Protop.Proof.sym (Protop.Proof.ass Mor.fst (i ×ₘ Mor.id) j)) ⟫
      Proof.compCongR θ (Proof.compCongL (Proof.fstProdMap i Mor.id) j) ⟫
      Proof.compCongR θ (Protop.Proof.ass i Mor.fst j) ⟫
      Protop.Proof.sym (Protop.Proof.ass θ i (Mor.fst ∘ j)) ⟫
      Proof.compCongL (compIncValid θ) (Mor.fst ∘ j) ⟫
      Protop.Proof.ass Mor.true (Mor.bang (Comp θ)) (Mor.fst ∘ j) ⟫
      Proof.compCongR Mor.true (Proof.bangComp _)
    let memEq1 : ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ∘ (i ×ₘ Mor.id)) ≅ ψ₁ :=
      memSubst (i ×ₘ Mor.id) Mor.snd (S₁ ∘ Mor.fst) ⟫
      memCong
        (Proof.sndProdMap i Mor.id ⟫ Protop.Proof.leftId Mor.snd)
        (Protop.Proof.ass S₁ Mor.fst (i ×ₘ Mor.id) ⟫
         Proof.compCongR S₁ (Proof.fstProdMap i Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass S₁ i Mor.fst))
    let memEq2 : ((Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) ∘ (i ×ₘ Mor.id)) ≅ (Mor.snd ∈ₜ ((S₂ ∘ i) ∘ Mor.fst)) :=
      memSubst (i ×ₘ Mor.id) Mor.snd (S₂ ∘ Mor.fst) ⟫
      memCong
        (Proof.sndProdMap i Mor.id ⟫ Protop.Proof.leftId Mor.snd)
        (Protop.Proof.ass S₂ Mor.fst (i ×ₘ Mor.id) ⟫
         Proof.compCongR S₂ (Proof.fstProdMap i Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass S₂ i Mor.fst))
    let hM1 : Valid ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ∘ u) :=
      Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) (i ×ₘ Mor.id) j) ⟫
      Proof.compCongL memEq1 j ⟫
      compIncValid ψ₁
    let lft := compAndLift (θ ∘ Mor.fst) (Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) u hθu hM1
    let hGoal :=
      Proof.compCongR (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))
        (Protop.Proof.sym (compLiftComm ((θ ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))) u _)) ⟫
      Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) _ lft) ⟫
      Proof.compCongL h₁ lft ⟫
      Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
      Proof.compCongR Mor.true (Proof.bangComp lft)
    Protop.Proof.sym (Proof.compCongL memEq2 j) ⟫
    Protop.Proof.ass (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) (i ×ₘ Mor.id) j ⟫
    hGoal
  let stepBwd : (Mor.snd ∈ₜ ((S₂ ∘ i) ∘ Mor.fst)) ⊢ₜ (Mor.snd ∈ₜ ((S₁ ∘ i) ∘ Mor.fst)) :=
    let ψ₂ := Mor.snd ∈ₜ ((S₂ ∘ i) ∘ Mor.fst)
    let j := compInc ψ₂
    let u := (i ×ₘ Mor.id) ∘ j
    let hθu : Valid ((θ ∘ Mor.fst) ∘ u) :=
      Protop.Proof.ass θ Mor.fst u ⟫
      Proof.compCongR θ (Protop.Proof.sym (Protop.Proof.ass Mor.fst (i ×ₘ Mor.id) j)) ⟫
      Proof.compCongR θ (Proof.compCongL (Proof.fstProdMap i Mor.id) j) ⟫
      Proof.compCongR θ (Protop.Proof.ass i Mor.fst j) ⟫
      Protop.Proof.sym (Protop.Proof.ass θ i (Mor.fst ∘ j)) ⟫
      Proof.compCongL (compIncValid θ) (Mor.fst ∘ j) ⟫
      Protop.Proof.ass Mor.true (Mor.bang (Comp θ)) (Mor.fst ∘ j) ⟫
      Proof.compCongR Mor.true (Proof.bangComp _)
    let memEq1 : ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ∘ (i ×ₘ Mor.id)) ≅ (Mor.snd ∈ₜ ((S₁ ∘ i) ∘ Mor.fst)) :=
      memSubst (i ×ₘ Mor.id) Mor.snd (S₁ ∘ Mor.fst) ⟫
      memCong
        (Proof.sndProdMap i Mor.id ⟫ Protop.Proof.leftId Mor.snd)
        (Protop.Proof.ass S₁ Mor.fst (i ×ₘ Mor.id) ⟫
         Proof.compCongR S₁ (Proof.fstProdMap i Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass S₁ i Mor.fst))
    let memEq2 : ((Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) ∘ (i ×ₘ Mor.id)) ≅ ψ₂ :=
      memSubst (i ×ₘ Mor.id) Mor.snd (S₂ ∘ Mor.fst) ⟫
      memCong
        (Proof.sndProdMap i Mor.id ⟫ Protop.Proof.leftId Mor.snd)
        (Protop.Proof.ass S₂ Mor.fst (i ×ₘ Mor.id) ⟫
         Proof.compCongR S₂ (Proof.fstProdMap i Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass S₂ i Mor.fst))
    let hM2 : Valid ((Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) ∘ u) :=
      Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) (i ×ₘ Mor.id) j) ⟫
      Proof.compCongL memEq2 j ⟫
      compIncValid ψ₂
    let lft := compAndLift (θ ∘ Mor.fst) (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) u hθu hM2
    let hGoal :=
      Proof.compCongR (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))
        (Protop.Proof.sym (compLiftComm ((θ ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))) u _)) ⟫
      Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) _ lft) ⟫
      Proof.compCongL h₂ lft ⟫
      Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
      Proof.compCongR Mor.true (Proof.bangComp lft)
    Protop.Proof.sym (Proof.compCongL memEq1 j) ⟫
    Protop.Proof.ass (Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) (i ×ₘ Mor.id) j ⟫
    hGoal
  validCong (Protop.Proof.sym (eqSubstMap i S₁ S₂)) (eqOfProof (powExt stepFwd stepBwd))

def powExtForall {Γ X : Ob} {θ : Pred Γ} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    (h : θ ⊢ₜ forallₜ ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⇔ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)))) :
    θ ⊢ₜ (S₁ =ₜ S₂) :=
  let stepIff : ((θ ∘ Mor.fst) ⊢ₜ ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⇔ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)))) :=
    let hfst := entailsSubst (Mor.fst (X := Γ) (Y := X)) h
    let helim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) hfst) Mor.snd
    let argEq :
        ((((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⇔ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))) ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) ≅
          ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⇔ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))) :=
      Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
      Proof.compCongR _
        (Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫
         Proof.pairEta) ⟫
      Protop.Proof.rightId _
    entailsCong (Protop.Proof.refl (θ ∘ Mor.fst)) argEq helim
  powExtCtx
    (impElim (entailsTrans (andElim1 _ _) (iffElim1 stepIff)) (andElim2 _ _))
    (impElim (entailsTrans (andElim1 _ _) (iffElim2 stepIff)) (andElim2 _ _))

def funExt {Γ X Y : Ob} {f₁ f₂ : Γ ⟶ (Y ^ₜ X)}
    (h : Valid ((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
                (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd))) :
    f₁ ≅ f₂ :=
  Proof.curryExt (proofOfEq h)

def funExtCtx {Γ X Y : Ob} {θ : Pred Γ} {f₁ f₂ : Γ ⟶ (Y ^ₜ X)}
    (h : (θ ∘ Mor.fst) ⊢ₜ
         ((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
          (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd))) :
    θ ⊢ₜ (f₁ =ₜ f₂) :=
  let i := compInc θ
  let m : (Comp θ ×ₜ X) ⟶ (Γ ×ₜ X) := i ×ₘ Mor.id
  let hθm : Valid ((θ ∘ Mor.fst) ∘ m) :=
    Protop.Proof.ass θ Mor.fst m ⟫
    Proof.compCongR θ (Proof.fstProdMap i Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass θ i Mor.fst) ⟫
    Proof.compCongL (compIncValid θ) Mor.fst ⟫
    Protop.Proof.ass Mor.true (Mor.bang (Comp θ)) Mor.fst ⟫
    Proof.compCongR Mor.true (Proof.bangComp Mor.fst)
  let lft := compLift (θ ∘ Mor.fst) m hθm
  let hEqAtM : Valid (((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
                       (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd)) ∘ m) :=
    Proof.compCongR _ (Protop.Proof.sym (compLiftComm (θ ∘ Mor.fst) m hθm)) ⟫
    Protop.Proof.sym (Protop.Proof.ass _ (compInc (θ ∘ Mor.fst)) lft) ⟫
    Proof.compCongL h lft ⟫
    Protop.Proof.ass Mor.true (Mor.bang _) lft ⟫
    Proof.compCongR Mor.true (Proof.bangComp lft)
  let termEq (f : Γ ⟶ (Y ^ₜ X)) :
      ((Mor.eval ∘ Mor.pair (f ∘ Mor.fst) Mor.snd) ∘ m) ≅
        (Mor.eval ∘ Mor.pair ((f ∘ i) ∘ Mor.fst) Mor.snd) :=
    Protop.Proof.ass Mor.eval (Mor.pair (f ∘ Mor.fst) Mor.snd) m ⟫
    Proof.compCongR Mor.eval
      (Protop.Proof.pairComp (f ∘ Mor.fst) Mor.snd m ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass f Mor.fst m ⟫
          Proof.compCongR f (Proof.fstProdMap i Mor.id) ⟫
          Protop.Proof.sym (Protop.Proof.ass f i Mor.fst))
         (Proof.sndProdMap i Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  let hUncurry : Valid ((Mor.eval ∘ Mor.pair ((f₁ ∘ i) ∘ Mor.fst) Mor.snd) =ₜ
                        (Mor.eval ∘ Mor.pair ((f₂ ∘ i) ∘ Mor.fst) Mor.snd)) :=
    validCong
      (eqSubstMap m (Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd)
         (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd) ⟫
       eqCongTerm (termEq f₁) (termEq f₂))
      hEqAtM
  validCong (Protop.Proof.sym (eqSubstMap i f₁ f₂)) (eqOfProof (funExt hUncurry))

def funExtForall {Γ X Y : Ob} {θ : Pred Γ} {f₁ f₂ : Γ ⟶ (Y ^ₜ X)}
    (h : θ ⊢ₜ forallₜ ((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
                       (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd))) :
    θ ⊢ₜ (f₁ =ₜ f₂) :=
  let body : Pred (Γ ×ₜ X) :=
    (Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
    (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd)
  let hfst := entailsSubst (Mor.fst (X := Γ) (Y := X)) h
  let helim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) hfst) Mor.snd
  let argEq : ((body ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) ≅ body :=
    Protop.Proof.ass body (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
    Proof.compCongR body
      (Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫
       Proof.pairEta) ⟫
    Protop.Proof.rightId body
  funExtCtx (entailsCong (Protop.Proof.refl (θ ∘ Mor.fst)) argEq helim)

-- ============================================================
-- 7. Existential Quantification (∃), ∃!, and Definite Description
-- ============================================================

def existsₜ {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) : Pred Γ :=
  Mor.im (Mor.fst ∘ compInc φ)

def existsIntroValidAt {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (σ : Δ ⟶ Γ) (t : Δ ⟶ X)
    (h : Valid (φ ∘ Mor.pair σ t)) : Valid (existsₜ φ ∘ σ) :=
  let p : Comp φ ⟶ Γ := Mor.fst ∘ compInc φ
  let lft : Δ ⟶ Comp φ := compLift φ (Mor.pair σ t) h
  let hp : (p ∘ lft) ≅ σ :=
    Protop.Proof.ass Mor.fst (compInc φ) lft ⟫
    Proof.compCongR Mor.fst (compLiftComm φ (Mor.pair σ t) h) ⟫
    Protop.Proof.pair1 σ t
  Proof.compCongR (existsₜ φ) (Protop.Proof.sym hp) ⟫
  Protop.Proof.sym (Protop.Proof.ass (existsₜ φ) p lft) ⟫
  Proof.compCongL (Protop.Proof.imIntro p) lft ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp φ)) lft ⟫
  Proof.compCongR Mor.true (Proof.bangComp lft)

def existsIntroValid {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X)
    (h : Valid (φ ∘ Mor.pair Mor.id t)) : Valid (existsₜ φ) :=
  Protop.Proof.sym (Protop.Proof.rightId (existsₜ φ)) ⟫ existsIntroValidAt Mor.id t h

def existsIntro {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X) :
    (φ ∘ Mor.pair Mor.id t) ⊢ₜ existsₜ φ :=
  let i := compInc (φ ∘ Mor.pair Mor.id t)
  let hBody : Valid (φ ∘ Mor.pair i (t ∘ i)) :=
    Proof.compCongR φ
      (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.leftId i)) (Protop.Proof.refl (t ∘ i)) ⟫
       Protop.Proof.sym (Protop.Proof.pairComp Mor.id t i)) ⟫
    Protop.Proof.sym (Protop.Proof.ass φ (Mor.pair Mor.id t) i) ⟫
    compIncValid (φ ∘ Mor.pair Mor.id t)
  existsIntroValidAt i (t ∘ i) hBody

def existsIntroCtx {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X)
    (h : θ ⊢ₜ (φ ∘ Mor.pair Mor.id t)) : θ ⊢ₜ existsₜ φ :=
  entailsTrans h (existsIntro t)

def existsElimValid {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Γ}
    (hEx : Valid (existsₜ φ)) (h : φ ⊢ₜ (ψ ∘ Mor.fst)) : Valid ψ :=
  let p : Comp φ ⟶ Γ := Mor.fst ∘ compInc φ
  let hBody : (ψ ∘ p) ≅ (Mor.true ∘ Mor.bang (Comp φ)) :=
    Protop.Proof.sym (Protop.Proof.ass ψ Mor.fst (compInc φ)) ⟫ h
  validOfEntails hEx (Protop.Proof.imElim p ψ hBody)

def existsElim {Γ X : Ob} {θ ψ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (h : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (ψ ∘ Mor.fst)) :
    (θ ∧ₜ existsₜ φ) ⊢ₜ ψ :=
  let hImp : φ ⊢ₜ ((θ ∘ Mor.fst) ⇒ₜ (ψ ∘ Mor.fst)) :=
    impIntroSwap h
  let hImpPred : φ ⊢ₜ ((θ ⇒ₜ ψ) ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (impSubst Mor.fst θ ψ)) hImp
  let p : Comp φ ⟶ Γ := Mor.fst ∘ compInc φ
  let hBody : ((θ ⇒ₜ ψ) ∘ p) ≅ (Mor.true ∘ Mor.bang (Comp φ)) :=
    Protop.Proof.sym (Protop.Proof.ass (θ ⇒ₜ ψ) Mor.fst (compInc φ)) ⟫ hImpPred
  let hExImp : existsₜ φ ⊢ₜ (θ ⇒ₜ ψ) := Protop.Proof.imElim p (θ ⇒ₜ ψ) hBody
  impElim
    (entailsTrans (andElim2 θ (existsₜ φ)) hExImp)
    (andElim1 θ (existsₜ φ))

def existsElimCtx {Γ X : Ob} {θ ψ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (hEx : θ ⊢ₜ existsₜ φ) (h : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  let i := compInc θ
  let hImp : φ ⊢ₜ ((θ ∘ Mor.fst) ⇒ₜ (ψ ∘ Mor.fst)) :=
    impIntroSwap h
  let hImpPred : φ ⊢ₜ ((θ ⇒ₜ ψ) ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (impSubst Mor.fst θ ψ)) hImp
  let p : Comp φ ⟶ Γ := Mor.fst ∘ compInc φ
  let hBody : ((θ ⇒ₜ ψ) ∘ p) ≅ (Mor.true ∘ Mor.bang (Comp φ)) :=
    Protop.Proof.sym (Protop.Proof.ass (θ ⇒ₜ ψ) Mor.fst (compInc φ)) ⟫ hImpPred
  let hExImp : existsₜ φ ⊢ₜ (θ ⇒ₜ ψ) := Protop.Proof.imElim p (θ ⇒ₜ ψ) hBody
  impElimValid (validCong (impSubst i θ ψ) (entailsTrans hEx hExImp)) (compIncValid θ)

def existsElimValidAt {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Δ} (σ : Δ ⟶ Γ)
    (hEx : Valid (existsₜ φ ∘ σ)) (h : (φ ∘ (σ ×ₘ Mor.id)) ⊢ₜ (ψ ∘ Mor.fst)) :
    Valid ψ :=
  let C₀ := Comp φ
  let p : C₀ ⟶ Γ := Mor.fst ∘ compInc φ
  let incIm : Comp (existsₜ φ) ⟶ Γ := compInc (existsₜ φ)
  let ρ : Pred (Δ ×ₜ Comp (existsₜ φ)) := ((σ ∘ Mor.fst) =ₜ (incIm ∘ Mor.snd)) ⇒ₜ (ψ ∘ Mor.fst)
  let pLift : C₀ ⟶ Comp (existsₜ φ) := Mor.fib (Mor.im p) Mor.true p (Mor.bang C₀) (Protop.Proof.imIntro p)
  let pLiftComm : (incIm ∘ pLift) ≅ p := Protop.Proof.fib1 (Mor.im p) Mor.true p (Mor.bang C₀) (Protop.Proof.imIntro p)
  let mapP : (Δ ×ₜ C₀) ⟶ (Δ ×ₜ Comp (existsₜ φ)) := Mor.id ×ₘ pLift
  let hParam : Valid (ρ ∘ mapP) :=
    let E : Pred (Δ ×ₜ C₀) := (σ ∘ Mor.fst) =ₜ (p ∘ Mor.snd)
    let iE := compInc E
    let hEq : (σ ∘ (Mor.fst ∘ iE)) ≅ (p ∘ (Mor.snd ∘ iE)) :=
      Protop.Proof.sym (Protop.Proof.ass σ Mor.fst iE) ⟫
      proofOfEq (validCong (eqSubstMap iE (σ ∘ Mor.fst) (p ∘ Mor.snd)) (compIncValid E)) ⟫
      Protop.Proof.ass p Mor.snd iE
    let incPhiEq : (compInc φ ∘ (Mor.snd ∘ iE)) ≅ Mor.pair (p ∘ (Mor.snd ∘ iE)) (Mor.snd ∘ compInc φ ∘ (Mor.snd ∘ iE)) :=
      Protop.Proof.sym (Protop.Proof.leftId _) ⟫
      Proof.compCongL (Protop.Proof.sym Proof.pairEta) _ ⟫
      Protop.Proof.pairComp Mor.fst Mor.snd _ ⟫
      Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass Mor.fst (compInc φ) _)) (Protop.Proof.refl _)
    let xProj : Comp E ⟶ X := Mor.snd ∘ compInc φ ∘ (Mor.snd ∘ iE)
    let u : Comp E ⟶ (Δ ×ₜ X) := Mor.pair (Mor.fst ∘ iE) xProj
    let prodEq : ((σ ×ₘ Mor.id (X := X)) ∘ u) ≅ (compInc φ ∘ (Mor.snd ∘ iE)) :=
      Proof.prodMapPair σ Mor.id (Mor.fst ∘ iE) xProj ⟫
      Protop.Proof.pairCong hEq (Protop.Proof.leftId xProj) ⟫
      Protop.Proof.sym incPhiEq
    let hValidPhi : Valid ((φ ∘ (σ ×ₘ Mor.id (X := X))) ∘ u) :=
      Protop.Proof.ass φ (σ ×ₘ Mor.id) u ⟫
      Proof.compCongR φ prodEq ⟫
      Protop.Proof.sym (Protop.Proof.ass φ (compInc φ) (Mor.snd ∘ iE)) ⟫
      Proof.compCongL (compIncValid φ) (Mor.snd ∘ iE) ⟫
      Protop.Proof.ass Mor.true (Mor.bang C₀) (Mor.snd ∘ iE) ⟫
      Proof.compCongR Mor.true (Proof.bangComp (Mor.snd ∘ iE))
    let lft : Comp E ⟶ Comp (φ ∘ (σ ×ₘ Mor.id (X := X))) := compLift _ u hValidPhi
    let hPsiLft : Valid ((ψ ∘ Mor.fst) ∘ u) :=
      Proof.compCongR (ψ ∘ Mor.fst) (Protop.Proof.sym (compLiftComm _ u hValidPhi)) ⟫
      Protop.Proof.sym (Protop.Proof.ass (ψ ∘ Mor.fst) (compInc _) lft) ⟫
      Proof.compCongL h lft ⟫
      Protop.Proof.ass Mor.true _ lft ⟫
      Proof.compCongR Mor.true (Proof.bangComp lft)
    let hPsiE : E ⊢ₜ (ψ ∘ Mor.fst) :=
      Protop.Proof.ass ψ Mor.fst iE ⟫
      Proof.compCongR ψ (Protop.Proof.sym (Protop.Proof.pair1 (Mor.fst ∘ iE) xProj)) ⟫
      Protop.Proof.sym (Protop.Proof.ass ψ Mor.fst u) ⟫
      hPsiLft
    let eqρ : (ρ ∘ mapP) ≅ (E ⇒ₜ (ψ ∘ Mor.fst)) :=
      impSubst mapP _ _ ⟫ impCong
        (eqSubstMap mapP (σ ∘ Mor.fst) (incIm ∘ Mor.snd) ⟫ eqCongTerm
          (Protop.Proof.ass σ Mor.fst mapP ⟫ Proof.compCongR σ (Proof.fstProdMap Mor.id pLift ⟫ Protop.Proof.leftId Mor.fst))
          (Protop.Proof.ass incIm Mor.snd mapP ⟫ Proof.compCongR incIm (Proof.sndProdMap Mor.id pLift) ⟫
           Protop.Proof.sym (Protop.Proof.ass incIm pLift Mor.snd) ⟫ Proof.compCongL pLiftComm Mor.snd))
        (Protop.Proof.ass ψ Mor.fst mapP ⟫ Proof.compCongR ψ (Proof.fstProdMap Mor.id pLift ⟫ Protop.Proof.leftId Mor.fst))
    validCong (Protop.Proof.sym eqρ) (impIntroValid hPsiE)
  let hIm : Valid ρ := Protop.Proof.imElimParam p ρ hParam
  let lft : Δ ⟶ Comp (existsₜ φ) := compLift (existsₜ φ) σ hEx
  let s : Δ ⟶ (Δ ×ₜ Comp (existsₜ φ)) := Mor.pair Mor.id lft
  let hSub : Valid (ρ ∘ s) := validSubst s hIm
  let eqInst : (ρ ∘ s) ≅ ((σ =ₜ σ) ⇒ₜ ψ) :=
    impSubst s _ _ ⟫ impCong
      (eqSubstMap s (σ ∘ Mor.fst) (incIm ∘ Mor.snd) ⟫ eqCongTerm
        (Protop.Proof.ass σ Mor.fst s ⟫ Proof.compCongR σ (Protop.Proof.pair1 Mor.id lft) ⟫ Protop.Proof.rightId σ)
        (Protop.Proof.ass incIm Mor.snd s ⟫ Proof.compCongR incIm (Protop.Proof.pair2 Mor.id lft) ⟫ compLiftComm (existsₜ φ) σ hEx))
      (Protop.Proof.ass ψ Mor.fst s ⟫ Proof.compCongR ψ (Protop.Proof.pair1 Mor.id lft) ⟫ Protop.Proof.rightId ψ)
  impElimValid (validCong eqInst hSub) (eqRefl σ)

def existsSubst {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (φ : Pred (Γ ×ₜ X)) :
    (existsₜ φ ∘ σ) ≅ existsₜ (φ ∘ (σ ×ₘ Mor.id)) :=
  let lhs := existsₜ φ ∘ σ
  let rhs := existsₜ (φ ∘ (σ ×ₘ Mor.id))
  let hFwd : lhs ⊢ₜ rhs :=
    let i := compInc lhs
    let hEx : Valid (existsₜ φ ∘ (σ ∘ i)) :=
      Protop.Proof.sym (Protop.Proof.ass (existsₜ φ) σ i) ⟫ compIncValid lhs
    let ψ := rhs ∘ i
    let hStep : (φ ∘ ((σ ∘ i) ×ₘ Mor.id (X := X))) ⊢ₜ (ψ ∘ Mor.fst) :=
      let C := φ ∘ ((σ ∘ i) ×ₘ Mor.id (X := X))
      let j := compInc C
      let p : Comp C ⟶ (Δ ×ₜ X) := Mor.pair (i ∘ (Mor.fst ∘ j)) (Mor.snd ∘ j)
      let jEq : (((σ ∘ i) ×ₘ Mor.id (X := X)) ∘ j) ≅ ((σ ×ₘ Mor.id (X := X)) ∘ p) :=
        Proof.compCongR ((σ ∘ i) ×ₘ Mor.id)
          (Protop.Proof.sym (Protop.Proof.leftId j) ⟫
           Proof.compCongL (Protop.Proof.sym Proof.pairEta) j ⟫
           Protop.Proof.pairComp Mor.fst Mor.snd j) ⟫
        Proof.prodMapPair (σ ∘ i) Mor.id (Mor.fst ∘ j) (Mor.snd ∘ j) ⟫
        Protop.Proof.pairCong
          (Protop.Proof.ass σ i (Mor.fst ∘ j))
          (Protop.Proof.leftId (Mor.snd ∘ j) ⟫ Protop.Proof.sym (Protop.Proof.leftId (Mor.snd ∘ j))) ⟫
        Protop.Proof.sym (Proof.prodMapPair σ Mor.id (i ∘ (Mor.fst ∘ j)) (Mor.snd ∘ j))
      let hWit : Valid ((φ ∘ (σ ×ₘ Mor.id (X := X))) ∘ p) :=
        Protop.Proof.ass φ (σ ×ₘ Mor.id) p ⟫
        Proof.compCongR φ (Protop.Proof.sym jEq) ⟫
        Protop.Proof.sym (Protop.Proof.ass φ ((σ ∘ i) ×ₘ Mor.id) j) ⟫
        compIncValid C
      let hExRhs : Valid (rhs ∘ (i ∘ (Mor.fst ∘ j))) :=
        existsIntroValidAt (φ := φ ∘ (σ ×ₘ Mor.id)) (i ∘ (Mor.fst ∘ j)) (Mor.snd ∘ j) hWit
      Protop.Proof.ass ψ Mor.fst j ⟫
      Protop.Proof.ass rhs i (Mor.fst ∘ j) ⟫
      hExRhs
    existsElimValidAt (σ ∘ i) hEx hStep
  let hBwd : rhs ⊢ₜ lhs :=
    let inc' := compInc (φ ∘ (σ ×ₘ Mor.id))
    let p' := Mor.fst ∘ inc'
    let qEq : Mor.pair (σ ∘ p') (Mor.snd ∘ inc') ≅ ((σ ×ₘ Mor.id (X := X)) ∘ inc') :=
      Protop.Proof.pairCong
        (Protop.Proof.refl (σ ∘ p'))
        (Protop.Proof.sym (Protop.Proof.leftId (Mor.snd ∘ inc'))) ⟫
      Protop.Proof.sym (Proof.prodMapPair σ Mor.id (Mor.fst ∘ inc') (Mor.snd ∘ inc')) ⟫
      Proof.compCongR (σ ×ₘ Mor.id)
        (Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd inc') ⟫
         Proof.compCongL Proof.pairEta inc' ⟫
         Protop.Proof.leftId inc')
    let hWit : Valid (φ ∘ Mor.pair (σ ∘ p') (Mor.snd ∘ inc')) :=
      Proof.compCongR φ qEq ⟫
      Protop.Proof.sym (Protop.Proof.ass φ (σ ×ₘ Mor.id) inc') ⟫
      compIncValid (φ ∘ (σ ×ₘ Mor.id))
    let hBody : (lhs ∘ p') ≅ (Mor.true ∘ Mor.bang (Comp (φ ∘ (σ ×ₘ Mor.id)))) :=
      Protop.Proof.ass (existsₜ φ) σ p' ⟫
      existsIntroValidAt (φ := φ) (σ ∘ p') (Mor.snd ∘ inc') hWit
    Protop.Proof.imElim p' lhs hBody
  entailsAntisym hFwd hBwd

private def existsCongMono {Γ X : Ob} {φ₁ φ₂ : Pred (Γ ×ₜ X)} (h : φ₁ ≅ φ₂) :
    existsₜ φ₁ ⊢ₜ existsₜ φ₂ :=
  let inc₁ := compInc φ₁
  let p₁ := Mor.fst ∘ inc₁
  let hPair : Mor.pair p₁ (Mor.snd ∘ inc₁) ≅ inc₁ :=
    Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd inc₁) ⟫
    Proof.compCongL Proof.pairEta inc₁ ⟫
    Protop.Proof.leftId inc₁
  let hWit : Valid (φ₂ ∘ Mor.pair p₁ (Mor.snd ∘ inc₁)) :=
    Proof.compCongR φ₂ hPair ⟫
    Proof.compCongL (Protop.Proof.sym h) inc₁ ⟫
    compIncValid φ₁
  Protop.Proof.imElim p₁ (existsₜ φ₂) (existsIntroValidAt p₁ (Mor.snd ∘ inc₁) hWit)

def existsCong {Γ X : Ob} {φ₁ φ₂ : Pred (Γ ×ₜ X)} (h : φ₁ ≅ φ₂) :
    existsₜ φ₁ ≅ existsₜ φ₂ :=
  entailsAntisym (existsCongMono h) (existsCongMono (Protop.Proof.sym h))

def existsUnfold {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) :
    existsₜ φ ≅
      forallₜ (Γ := Γ) (X := Ob.omega)
        ((forallₜ (Γ := Γ ×ₜ Ob.omega) (X := X)
          ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ (Mor.snd ∘ Mor.fst))) ⇒ₜ
         Mor.snd) :=
  let allHyp : Pred (Γ ×ₜ Ob.omega) :=
    forallₜ (Γ := Γ ×ₜ Ob.omega) (X := X)
      ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ (Mor.snd ∘ Mor.fst))
  let rhs : Pred Γ := forallₜ (Γ := Γ) (X := Ob.omega) (allHyp ⇒ₜ Mor.snd)
  let hFwd : existsₜ φ ⊢ₜ rhs :=
    let σ := Mor.fst (X := Γ) (Y := Ob.omega)
    let m : ((Γ ×ₜ Ob.omega) ×ₜ X) ⟶ (Γ ×ₜ X) := σ ×ₘ Mor.id
    let mEq : m ≅ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd :=
      Protop.Proof.sym (Protop.Proof.rightId m) ⟫
      Proof.compCongR m (Protop.Proof.sym Proof.pairEta) ⟫
      Proof.prodMapPair σ Mor.id Mor.fst Mor.snd ⟫
      Protop.Proof.pairCong (Protop.Proof.refl (σ ∘ Mor.fst)) (Protop.Proof.leftId Mor.snd)
    let exSub : (existsₜ φ ∘ σ) ≅ existsₜ (φ ∘ m) := existsSubst σ φ
    let hBody : (((allHyp ∘ Mor.fst) ∧ₜ (φ ∘ m)) ⊢ₜ (Mor.snd ∘ Mor.fst)) :=
      let inner : Pred ((Γ ×ₜ Ob.omega) ×ₜ X) :=
        (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ (Mor.snd ∘ Mor.fst)
      let hAllInst :=
        forallElim
          (entailsCong (Protop.Proof.refl _) (forallSubst (Mor.fst : ((Γ ×ₜ Ob.omega) ×ₜ X) ⟶ (Γ ×ₜ Ob.omega)) inner)
            (andElim1 (allHyp ∘ Mor.fst) (φ ∘ m)))
          Mor.snd
      let argEq : ((inner ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) ≅ inner :=
        Protop.Proof.ass inner (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
        Proof.compCongR inner
          (Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫
           Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫
           Proof.pairEta) ⟫
        Protop.Proof.rightId inner
      let hImp : ((allHyp ∘ Mor.fst) ∧ₜ (φ ∘ m)) ⊢ₜ ((φ ∘ m) ⇒ₜ (Mor.snd ∘ Mor.fst)) :=
        entailsCong (Protop.Proof.refl _)
          (argEq ⟫ impCong (Proof.compCongR φ (Protop.Proof.sym mEq)) (Protop.Proof.refl (Mor.snd ∘ Mor.fst)))
          hAllInst
      impElim hImp (andElim2 (allHyp ∘ Mor.fst) (φ ∘ m))
    let hImpEx : (existsₜ φ ∘ σ) ⊢ₜ (allHyp ⇒ₜ Mor.snd) :=
      impIntro
        (entailsCong (andCong (Protop.Proof.sym exSub) (Protop.Proof.refl allHyp)) (Protop.Proof.refl Mor.snd)
          (entailsTrans (andSymm (existsₜ (φ ∘ m)) allHyp) (existsElim hBody)))
    forallIntro hImpEx
  let hBwd : rhs ⊢ₜ existsₜ φ :=
    let i := compInc rhs
    let s : Comp rhs ⟶ (Γ ×ₜ Ob.omega) := Mor.pair i (existsₜ φ ∘ i)
    let j : (Comp rhs ×ₜ Ob.omega) ⟶ (Γ ×ₜ Ob.omega) := i ×ₘ Mor.id
    let jPairEq : (j ∘ Mor.pair Mor.id (existsₜ φ ∘ i)) ≅ s :=
      Proof.prodMapPair i Mor.id Mor.id (existsₜ φ ∘ i) ⟫
      Protop.Proof.pairCong (Protop.Proof.rightId i) (Protop.Proof.leftId (existsₜ φ ∘ i))
    let bodyInst : Valid ((allHyp ⇒ₜ Mor.snd) ∘ s) :=
      validCong
        (Protop.Proof.ass (allHyp ⇒ₜ Mor.snd) j (Mor.pair Mor.id (existsₜ φ ∘ i)) ⟫
         Proof.compCongR (allHyp ⇒ₜ Mor.snd) jPairEq)
        (forallElimValid
          (validCong (forallSubst i (allHyp ⇒ₜ Mor.snd)) (compIncValid rhs))
          (existsₜ φ ∘ i))
    let sx : (Comp rhs ×ₜ X) ⟶ ((Γ ×ₜ Ob.omega) ×ₜ X) := s ×ₘ Mor.id
    let hPairX : (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd ∘ sx) ≅ Mor.pair (i ∘ Mor.fst) Mor.snd :=
      Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd sx ⟫
      Protop.Proof.pairCong
        (Protop.Proof.ass Mor.fst Mor.fst sx ⟫
         Proof.compCongR Mor.fst (Proof.fstProdMap s Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.fst s Mor.fst) ⟫
         Proof.compCongL (Protop.Proof.pair1 i (existsₜ φ ∘ i)) Mor.fst)
        (Proof.sndProdMap s Mor.id ⟫ Protop.Proof.leftId Mor.snd)
    let hExEq : ((Mor.snd ∘ Mor.fst) ∘ sx) ≅ existsₜ (φ ∘ ((i ∘ Mor.fst) ×ₘ Mor.id)) :=
      Protop.Proof.ass Mor.snd Mor.fst sx ⟫
      Proof.compCongR Mor.snd (Proof.fstProdMap s Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd s Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair2 i (existsₜ φ ∘ i)) Mor.fst ⟫
      Protop.Proof.ass (existsₜ φ) i Mor.fst ⟫
      existsSubst (i ∘ Mor.fst) φ
    let hWit : ((φ ∘ ((i ∘ Mor.fst) ×ₘ Mor.id)) ∘ Mor.pair Mor.id (Mor.snd : (Comp rhs ×ₜ X) ⟶ X)) ≅
        (φ ∘ Mor.pair (i ∘ Mor.fst) Mor.snd) :=
      Protop.Proof.ass φ ((i ∘ Mor.fst) ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
      Proof.compCongR φ
        (Proof.prodMapPair (i ∘ Mor.fst) Mor.id Mor.id Mor.snd ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId (i ∘ Mor.fst)) (Protop.Proof.leftId Mor.snd))
    let hStep : (φ ∘ Mor.pair (i ∘ Mor.fst) Mor.snd) ⊢ₜ ((Mor.snd ∘ Mor.fst) ∘ sx) :=
      entailsCong hWit (Protop.Proof.sym hExEq)
        (existsIntro (φ := φ ∘ ((i ∘ Mor.fst) ×ₘ Mor.id)) (Mor.snd : (Comp rhs ×ₜ X) ⟶ X))
    let hAnt : Valid (allHyp ∘ s) :=
      validCong
        (Protop.Proof.sym
          (forallSubst s ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ (Mor.snd ∘ Mor.fst)) ⟫
           forallCong
             (impSubst sx _ (Mor.snd ∘ Mor.fst) ⟫
              impCong
                (Protop.Proof.ass φ (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) sx ⟫ Proof.compCongR φ hPairX)
                (Protop.Proof.refl ((Mor.snd ∘ Mor.fst) ∘ sx)))))
        (forallIntroValid (impIntroValid hStep))
    let hConseq : Valid ((allHyp ∘ s) ⇒ₜ (existsₜ φ ∘ i)) :=
      validCong
        (impSubst s allHyp Mor.snd ⟫
         impCong (Protop.Proof.refl (allHyp ∘ s)) (Protop.Proof.pair2 i (existsₜ φ ∘ i)))
        bodyInst
    impElimValid hConseq hAnt
  entailsAntisym hFwd hBwd

def existsMono {Γ X : Ob} {φ ψ : Pred (Γ ×ₜ X)} (h : φ ⊢ₜ ψ) :
    existsₜ φ ⊢ₜ existsₜ ψ :=
  let inc₁ := compInc φ
  let p₁ := Mor.fst ∘ inc₁
  let hPair : Mor.pair p₁ (Mor.snd ∘ inc₁) ≅ inc₁ :=
    Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd inc₁) ⟫
    Proof.compCongL Proof.pairEta inc₁ ⟫
    Protop.Proof.leftId inc₁
  let hWit : Valid (ψ ∘ Mor.pair p₁ (Mor.snd ∘ inc₁)) :=
    Proof.compCongR ψ hPair ⟫ h
  Protop.Proof.imElim p₁ (existsₜ ψ) (existsIntroValidAt p₁ (Mor.snd ∘ inc₁) hWit)

def existsUniqueₜ {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) : Pred Γ :=
  existsₜ
    (φ ∧ₜ
     forallₜ (Γ := Γ ×ₜ X) (X := X)
       ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)))

def existsUniqueToExists {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) :
    existsUniqueₜ φ ⊢ₜ existsₜ φ :=
  let hbody :
      (φ ∧ₜ
       forallₜ (Γ := Γ ×ₜ X) (X := X)
         ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))) ⊢ₜ
      (existsₜ φ ∘ Mor.fst) :=
    let step1 := andElim1 φ
      (forallₜ (Γ := Γ ×ₜ X) (X := X)
        ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)))
    let exIntro := existsIntro (φ := φ ∘ (Mor.fst ×ₘ Mor.id)) (Mor.snd : (Γ ×ₜ X) ⟶ X)
    let argEq : ((φ ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id Mor.snd) ≅ φ :=
      Protop.Proof.ass φ (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
      Proof.compCongR φ
        (Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫
         Proof.pairEta) ⟫
      Protop.Proof.rightId φ
    let step2 : φ ⊢ₜ (existsₜ φ ∘ Mor.fst) :=
      entailsCong argEq (Protop.Proof.sym (existsSubst Mor.fst φ)) exIntro
    entailsTrans step1 step2
  existsElimCtx (entailsRefl (existsUniqueₜ φ)) (entailsTrans (andElim2 _ _) hbody)

def existsUniqueEx {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (h : Valid (existsUniqueₜ φ)) :
    Valid (existsₜ φ) :=
  validOfEntails h (existsUniqueToExists φ)

def existsUniqueUniq {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (h : Valid (existsUniqueₜ φ)) :
    ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) :=
  let Δ := (Γ ×ₜ X) ×ₜ X
  let x₁ : Δ ⟶ X := Mor.snd ∘ Mor.fst
  let x₂ : Δ ⟶ X := Mor.snd
  let gProj : Δ ⟶ Γ := Mor.fst ∘ Mor.fst
  let φ₁ : Pred Δ := φ ∘ Mor.pair gProj x₁
  let φ₂ : Pred Δ := φ ∘ Mor.pair gProj x₂
  let θ := φ₁ ∧ₜ φ₂
  let body : Pred (Γ ×ₜ X) :=
    φ ∧ₜ
    forallₜ (Γ := Γ ×ₜ X) (X := X)
      ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
  let hExΔ : θ ⊢ₜ existsₜ (body ∘ (gProj ×ₘ Mor.id)) :=
    entailsCong
      (Protop.Proof.refl θ)
      (existsSubst gProj body)
      (entailsOfValid θ (validSubst gProj h))
  let x : (Δ ×ₜ X) ⟶ X := Mor.snd
  let gProj' : (Δ ×ₜ X) ⟶ Γ := gProj ∘ Mor.fst
  let x₁' : (Δ ×ₜ X) ⟶ X := x₁ ∘ Mor.fst
  let x₂' : (Δ ×ₜ X) ⟶ X := x₂ ∘ Mor.fst
  let allEq := forallₜ (Γ := Γ ×ₜ X) (X := X)
    ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
  let stepBody : ((θ ∘ Mor.fst) ∧ₜ (body ∘ (gProj ×ₘ Mor.id))) ⊢ₜ ((x₁ =ₜ x₂) ∘ Mor.fst) :=
    let C := (θ ∘ Mor.fst) ∧ₜ (body ∘ (gProj ×ₘ Mor.id))
    let hφ₁ : C ⊢ₜ (φ ∘ Mor.pair gProj' x₁') :=
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.ass φ (Mor.pair gProj x₁) Mor.fst ⟫
         Proof.compCongR φ (Protop.Proof.pairComp gProj x₁ Mor.fst))
        (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 φ₁ φ₂)))
    let hφ₂ : C ⊢ₜ (φ ∘ Mor.pair gProj' x₂') :=
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.ass φ (Mor.pair gProj x₂) Mor.fst ⟫
         Proof.compCongR φ (Protop.Proof.pairComp gProj x₂ Mor.fst))
        (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 φ₁ φ₂)))
    let hAllRaw : C ⊢ₜ (allEq ∘ (gProj ×ₘ Mor.id)) :=
      entailsTrans (andElim2 _ _) (entailsSubst (gProj ×ₘ Mor.id) (andElim2 φ allEq))
    let hAll : C ⊢ₜ forallₜ (Γ := Δ ×ₜ X) (X := X)
        (((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) ∘
          ((gProj ×ₘ Mor.id) ×ₘ Mor.id)) :=
      entailsCong (Protop.Proof.refl C) (forallSubst (gProj ×ₘ Mor.id) _) hAllRaw
    let instEq (t : (Δ ×ₜ X) ⟶ X) :
        C ⊢ₜ ((φ ∘ Mor.pair gProj' t) ⇒ₜ (x =ₜ t)) :=
      let raw := forallElim hAll t
      let m := ((gProj ×ₘ Mor.id) ×ₘ Mor.id (X := X)) ∘ Mor.pair Mor.id t
      let hm1 : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ gProj' :=
        Protop.Proof.ass Mor.fst Mor.fst m ⟫
        Proof.compCongR Mor.fst
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst ((gProj ×ₘ Mor.id) ×ₘ Mor.id) (Mor.pair Mor.id t)) ⟫
           Proof.compCongL (Proof.fstProdMap (gProj ×ₘ Mor.id) Mor.id) (Mor.pair Mor.id t) ⟫
           Protop.Proof.ass (gProj ×ₘ Mor.id) Mor.fst (Mor.pair Mor.id t) ⟫
           Proof.compCongR (gProj ×ₘ Mor.id) (Protop.Proof.pair1 Mor.id t) ⟫
           Protop.Proof.rightId (gProj ×ₘ Mor.id)) ⟫
        Proof.fstProdMap gProj Mor.id
      let hm2 : (Mor.snd ∘ m) ≅ t :=
        Protop.Proof.sym (Protop.Proof.ass Mor.snd ((gProj ×ₘ Mor.id) ×ₘ Mor.id) (Mor.pair Mor.id t)) ⟫
        Proof.compCongL (Proof.sndProdMap (gProj ×ₘ Mor.id) Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Mor.pair Mor.id t) ⟫
        Protop.Proof.pair2 Mor.id t
      let hmSndFst : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ x :=
        Protop.Proof.ass Mor.snd Mor.fst m ⟫
        Proof.compCongR Mor.snd
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst ((gProj ×ₘ Mor.id) ×ₘ Mor.id) (Mor.pair Mor.id t)) ⟫
           Proof.compCongL (Proof.fstProdMap (gProj ×ₘ Mor.id) Mor.id) (Mor.pair Mor.id t) ⟫
           Protop.Proof.ass (gProj ×ₘ Mor.id) Mor.fst (Mor.pair Mor.id t) ⟫
           Proof.compCongR (gProj ×ₘ Mor.id) (Protop.Proof.pair1 Mor.id t) ⟫
           Protop.Proof.rightId (gProj ×ₘ Mor.id)) ⟫
        Proof.sndProdMap gProj Mor.id ⟫
        Protop.Proof.leftId x
      let innerPred : Pred (((Γ ×ₜ X) ×ₜ X)) :=
        (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)
      let argBody :
          ((innerPred ∘ ((gProj ×ₘ Mor.id) ×ₘ Mor.id)) ∘ Mor.pair Mor.id t) ≅
          ((φ ∘ Mor.pair gProj' t) ⇒ₜ (x =ₜ t)) :=
        Protop.Proof.ass innerPred ((gProj ×ₘ Mor.id) ×ₘ Mor.id) (Mor.pair Mor.id t) ⟫
        impSubst m _ _ ⟫
        impCong
          (Protop.Proof.ass φ (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) m ⟫
           Proof.compCongR φ (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd m ⟫
             Protop.Proof.pairCong hm1 hm2))
          (eqSubstMap m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ eqCongTerm hmSndFst hm2)
      entailsCong (Protop.Proof.refl C) argBody raw
    let heq1 : C ⊢ₜ (x =ₜ x₁') := impElim (instEq x₁') hφ₁
    let heq2 : C ⊢ₜ (x =ₜ x₂') := impElim (instEq x₂') hφ₂
    let hFin : C ⊢ₜ (x₁' =ₜ x₂') := eqTrans (eqSymm heq1) heq2
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubstMap Mor.fst x₁ x₂)) hFin
  existsElimCtx hExΔ stepBody

def existsUniqueIntro {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X)
    (ht : θ ⊢ₜ (φ ∘ Mor.pair Mor.id t))
    (hUniq : ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    θ ⊢ₜ existsUniqueₜ φ :=
  let allEq := forallₜ (Γ := Γ ×ₜ X) (X := X)
    ((φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⇒ₜ ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
  let uniqInst : φ ⊢ₜ allEq :=
    forallIntro
      (impIntro
        (let Δ := (Γ ×ₜ X) ×ₜ X
         let u := (φ ∘ Mor.fst) ∧ₜ (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)
         let phi1 : u ⊢ₜ (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) :=
           let pEq : (Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ≅ (Mor.fst : Δ ⟶ (Γ ×ₜ X)) :=
             Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd (Mor.fst : Δ ⟶ (Γ ×ₜ X))) ⟫
             Proof.compCongR (Mor.pair Mor.fst Mor.snd) (Protop.Proof.refl _) ⟫
             Proof.compCongL Proof.pairEta Mor.fst ⟫
             Protop.Proof.leftId Mor.fst
           entailsCong (Protop.Proof.refl u)
             (Proof.compCongR φ (Protop.Proof.sym pEq))
             (andElim1 _ _)
         let phi2 : u ⊢ₜ (φ ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) :=
           andElim2 _ _
         entailsTrans (andIntro phi1 phi2) hUniq))
  let bodyProof : θ ⊢ₜ ((φ ∧ₜ allEq) ∘ Mor.pair Mor.id t) :=
    entailsCong
      (Protop.Proof.refl θ)
      (Protop.Proof.sym (andSubst (Mor.pair Mor.id t) φ allEq))
      (andIntro ht (entailsTrans ht (entailsSubst (Mor.pair Mor.id t) uniqInst)))
  existsIntroCtx t bodyProof

-- ============================================================
-- Definite Description (the / ω-extraction from ∃!)
-- ============================================================

def theSubMono {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
      Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) :=
  Protop.Proof.delayFalse
    (fun () =>
      let G := Comp R
      let inc := compInc R
      let pΓ : G ⟶ Γ := Mor.fst ∘ inc
      let pY : G ⟶ Y := Mor.snd ∘ inc
      let F := Ob.fib pΓ pΓ
      let q₁ := Mor.pi1 pΓ pΓ
      let q₂ := Mor.pi2 pΓ pΓ
      let hΓEq : (pΓ ∘ q₁) ≅ (pΓ ∘ q₂) := Protop.Proof.pi1Pi2 pΓ pΓ
      let u : F ⟶ ((Γ ×ₜ Y) ×ₜ Y) := Mor.pair (Mor.pair (pΓ ∘ q₁) (pY ∘ q₁)) (pY ∘ q₂)
      let hPair1 : (Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∘ u) ≅ (inc ∘ q₁) :=
        Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) u ⟫
        Protop.Proof.pairCong
          (Protop.Proof.ass Mor.fst Mor.fst u ⟫
           Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫
           Protop.Proof.pair1 _ _ ⟫
           Protop.Proof.ass Mor.fst inc q₁)
          (Protop.Proof.ass Mor.snd Mor.fst u ⟫
           Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
           Protop.Proof.pair2 _ _ ⟫
           Protop.Proof.ass Mor.snd inc q₁) ⟫
        Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ q₁)) ⟫
        Proof.compCongL Proof.pairEta (inc ∘ q₁) ⟫
        Protop.Proof.leftId (inc ∘ q₁)
      let hPair2 : (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd ∘ u) ≅ (inc ∘ q₂) :=
        Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd u ⟫
        Protop.Proof.pairCong
          (Protop.Proof.ass Mor.fst Mor.fst u ⟫
           Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫
           Protop.Proof.pair1 _ _ ⟫
           hΓEq ⟫
           Protop.Proof.ass Mor.fst inc q₂)
          (Protop.Proof.pair2 _ _ ⟫ Protop.Proof.ass Mor.snd inc q₂) ⟫
        Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ q₂)) ⟫
        Proof.compCongL Proof.pairEta (inc ∘ q₂) ⟫
        Protop.Proof.leftId (inc ∘ q₂)
      let hR1 : Valid ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∘ u) :=
        Protop.Proof.ass R _ u ⟫
        Proof.compCongR R hPair1 ⟫
        Protop.Proof.sym (Protop.Proof.ass R inc q₁) ⟫
        Proof.compCongL (compIncValid R) q₁ ⟫
        Protop.Proof.ass Mor.true (Mor.bang G) q₁ ⟫
        Proof.compCongR Mor.true (Proof.bangComp q₁)
      let hR2 : Valid ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ u) :=
        Protop.Proof.ass R _ u ⟫
        Proof.compCongR R hPair2 ⟫
        Protop.Proof.sym (Protop.Proof.ass R inc q₂) ⟫
        Proof.compCongL (compIncValid R) q₂ ⟫
        Protop.Proof.ass Mor.true (Mor.bang G) q₂ ⟫
        Proof.compCongR Mor.true (Proof.bangComp q₂)
      let hAnt : Valid (((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
                         (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ u) :=
        validCong (Protop.Proof.sym (andSubst u _ _)) (andIntroValid hR1 hR2)
      let hEqVal : Valid (((pY ∘ q₁) =ₜ (pY ∘ q₂))) :=
        validCong
          (eqSubstMap u (Mor.snd ∘ Mor.fst) Mor.snd ⟫
           eqCongTerm
             (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 _ _)
             (Protop.Proof.pair2 _ _))
          (validOfEntails hAnt (entailsSubst u hUniq))
      let hYEq : (pY ∘ q₁) ≅ (pY ∘ q₂) := proofOfEq hEqVal
      let hIncEq : (inc ∘ q₁) ≅ (inc ∘ q₂) :=
        Protop.Proof.sym (Protop.Proof.leftId (inc ∘ q₁)) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) (inc ∘ q₁) ⟫
        Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ q₁) ⟫
        Protop.Proof.pairCong
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst inc q₁) ⟫ hΓEq ⟫ Protop.Proof.ass Mor.fst inc q₂)
          (Protop.Proof.sym (Protop.Proof.ass Mor.snd inc q₁) ⟫ hYEq ⟫ Protop.Proof.ass Mor.snd inc q₂) ⟫
        Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd (inc ∘ q₂)) ⟫
        Proof.compCongL Proof.pairEta (inc ∘ q₂) ⟫
        Protop.Proof.leftId (inc ∘ q₂)
      Protop.Proof.toMonic (compIncMono R) hIncEq)
    (by dsimp only; exact Proof.toMonic_extEq (compIncMono R) _ rfl (compIncMono_extEq R))

def theSurjOf {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R)) :
    Valid (Mor.chi m) :=
  existsElimValid hEx
    (Protop.Proof.ass (Mor.chi m) Mor.fst (compInc R) ⟫
     Protop.Proof.chiComm m)

def theSurj {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    Valid (Mor.chi (theSubMono R hUniq)) :=
  theSurjOf R hEx (theSubMono R hUniq)

def theOf {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R))
    (hSurj : Valid (Mor.chi m)) :
    Γ ⟶ Y :=
  let sec := Mor.omegaOf m Mor.id
    (Protop.Proof.rightId (Mor.chi m) ⟫ hSurj)
  (Mor.snd ∘ compInc R) ∘ sec

def the {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    Γ ⟶ Y :=
  let m := theSubMono R hUniq
  let hSurj := theSurjOf R hEx m
  theOf R m hSurj

def theSpecOf {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R))
    (hSurj : Valid (Mor.chi m)) :
    Valid (R ∘ Mor.pair Mor.id (theOf R m hSurj)) :=
  let pSec := Protop.Proof.rightId (Mor.chi m) ⟫ hSurj
  let sec := Mor.omegaOf m Mor.id pSec
  let f := (Mor.snd ∘ compInc R) ∘ sec
  let comm : ((Mor.fst ∘ compInc R) ∘ sec) ≅ Mor.id :=
    Protop.Proof.omegaOfComm m Mor.id pSec
  let hPair : Mor.pair Mor.id f ≅ (compInc R ∘ sec) :=
    Protop.Proof.pairCong (Protop.Proof.sym comm) (Protop.Proof.refl f) ⟫
    Protop.Proof.pairCong (Protop.Proof.ass Mor.fst (compInc R) sec) (Protop.Proof.ass Mor.snd (compInc R) sec) ⟫
    Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd (compInc R ∘ sec)) ⟫
    Proof.compCongL Proof.pairEta (compInc R ∘ sec) ⟫
    Protop.Proof.leftId (compInc R ∘ sec)
  Proof.compCongR R hPair ⟫
  Protop.Proof.sym (Protop.Proof.ass R (compInc R) sec) ⟫
  Proof.compCongL (compIncValid R) sec ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp R)) sec ⟫
  Proof.compCongR Mor.true (Proof.bangComp sec)

def theSpec {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    Valid (R ∘ Mor.pair Mor.id (the R hEx hUniq)) :=
  let m := theSubMono R hUniq
  let hSurj := theSurjOf R hEx m
  theSpecOf R m hSurj

def theUniqueOf {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R))
    (hSurj : Valid (Mor.chi m))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
    {g : Γ ⟶ Y} (hg : Valid (R ∘ Mor.pair Mor.id g)) :
    g ≅ theOf R m hSurj :=
  let f := theOf R m hSurj
  let u : Γ ⟶ ((Γ ×ₜ Y) ×ₜ Y) := Mor.pair (Mor.pair Mor.id g) f
  let h1 : (Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∘ u) ≅ Mor.pair Mor.id g :=
    Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) u ⟫
    Protop.Proof.pairCong
      (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 Mor.id g)
      (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 Mor.id g)
  let h2 : (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd ∘ u) ≅ Mor.pair Mor.id f :=
    Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd u ⟫
    Protop.Proof.pairCong
      (Protop.Proof.ass Mor.fst Mor.fst u ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 Mor.id g)
      (Protop.Proof.pair2 _ _)
  let hR1 : Valid ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∘ u) :=
    Protop.Proof.ass R _ u ⟫ Proof.compCongR R h1 ⟫ hg
  let hR2 : Valid ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ u) :=
    Protop.Proof.ass R _ u ⟫ Proof.compCongR R h2 ⟫ theSpecOf R m hSurj
  let hAnt : Valid (((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
                     (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ u) :=
    validCong (Protop.Proof.sym (andSubst u _ _)) (andIntroValid hR1 hR2)
  let hEq : Valid (g =ₜ f) :=
    validCong
      (eqSubstMap u (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       eqCongTerm
         (Protop.Proof.ass Mor.snd Mor.fst u ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 Mor.id g)
         (Protop.Proof.pair2 _ _))
      (validOfEntails hAnt (entailsSubst u hUniq))
  proofOfEq hEq

def theUnique {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd))
    {g : Γ ⟶ Y} (hg : Valid (R ∘ Mor.pair Mor.id g)) :
    g ≅ the R hEx hUniq :=
  let m := theSubMono R hUniq
  let hSurj := theSurjOf R hEx m
  theUniqueOf R m hSurj hUniq hg

def theUniqueEx {Γ Y : Ob} (R : Pred (Γ ×ₜ Y)) (h : Valid (existsUniqueₜ R)) :
    Γ ⟶ Y :=
  the R (existsUniqueEx h) (existsUniqueUniq h)

def theUniqueExSpec {Γ Y : Ob} (R : Pred (Γ ×ₜ Y)) (h : Valid (existsUniqueₜ R)) :
    Valid (R ∘ Mor.pair Mor.id (theUniqueEx R h)) :=
  theSpec R (existsUniqueEx h) (existsUniqueUniq h)

def theUniqueExUnique {Γ Y : Ob} (R : Pred (Γ ×ₜ Y)) (h : Valid (existsUniqueₜ R))
    {g : Γ ⟶ Y} (hg : Valid (R ∘ Mor.pair Mor.id g)) :
    g ≅ theUniqueEx R h :=
  theUnique R (existsUniqueEx h) (existsUniqueUniq h) hg

-- Purity lemmas (`*_isPure`, zero axioms)
theorem tt_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (tt (Γ := Γ)).isPure = Bool.true := by prove_pure

theorem truePair_isPure : truePair.isPure = Bool.true := by prove_pure
theorem truePairMono_isPure : truePairMono.isPure = Bool.true := by prove_pure
theorem andOp_isPure : andOp.isPure = Bool.true := by prove_pure

theorem and_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (φ ∧ₜ ψ).isPure = Bool.true := by prove_pure

theorem diagMono_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (diagMono X).isPure = Bool.true := by prove_pure

theorem eqOp_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (eqOp X).isPure = Bool.true := by prove_pure

theorem eq_isPure {Γ X : Ob} {t u : Γ ⟶ X}
    (ht : t.isPure = Bool.true) (hu : u.isPure = Bool.true) :
    (t =ₜ u).isPure = Bool.true := by prove_pure

theorem eqOfProof_isPure {Γ X : Ob} {t u : Γ ⟶ X} {p : t ≅ u}
    (hp : p.isPure = Bool.true) :
    (eqOfProof p).isPure = Bool.true := by prove_pure

theorem proofOfEq_isPure {Γ X : Ob} {t u : Γ ⟶ X} {h : Valid (t =ₜ u)}
    (hh : h.isPure = Bool.true) :
    (proofOfEq h).isPure = Bool.true := by prove_pure

theorem impOp_isPure : impOp.isPure = Bool.true := by prove_pure

theorem imp_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (φ ⇒ₜ ψ).isPure = Bool.true := by prove_pure

theorem iff_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (φ ⇔ₜ ψ).isPure = Bool.true := by prove_pure

theorem allTrue_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (allTrue X).isPure = Bool.true := by prove_pure

theorem forallOp_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (forallOp X).isPure = Bool.true := by prove_pure

theorem forallₜ_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (hφ : φ.isPure = Bool.true) :
    (forallₜ φ).isPure = Bool.true := by prove_pure

theorem ffOp_isPure : ffOp.isPure = Bool.true := by prove_pure

theorem ff_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ff (Γ := Γ)).isPure = Bool.true := by prove_pure

theorem not_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (¬ₜφ).isPure = Bool.true := by prove_pure

theorem orBody_isPure : orBody.isPure = Bool.true := by prove_pure
theorem orBodyU_isPure : orBodyU.isPure = Bool.true := by prove_pure
theorem orOp_isPure : orOp.isPure = Bool.true := by prove_pure

theorem orOpIntro1_isPure : orOpIntro1.isPure = Bool.true := by
  have _ := orBodyU_isPure
  have _ := orOp_isPure
  prove_pure

theorem orOpIntro2_isPure : orOpIntro2.isPure = Bool.true := by
  have _ := orBodyU_isPure
  have _ := orOp_isPure
  prove_pure

theorem or_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (φ ∨ₜ ψ).isPure = Bool.true := by
  have _ := orOp_isPure
  prove_pure

theorem mem_isPure {Γ X : Ob} {x : Γ ⟶ X} {S : Γ ⟶ (Ob.omega ^ₜ X)}
    (hx : x.isPure = Bool.true) (hS : S.isPure = Bool.true) :
    (x ∈ₜ S).isPure = Bool.true := by prove_pure

theorem singleton_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (singleton X).isPure = Bool.true := by prove_pure

theorem emptySet_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (emptySet X).isPure = Bool.true := by prove_pure

theorem singletonMono_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (singletonMono X).isPure = Bool.true := by prove_pure

theorem memSingleton_isPure {Γ X : Ob} (x y : Γ ⟶ X)
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (memSingleton x y).isPure = Bool.true := by prove_pure

theorem memEmptySet_isPure {Γ X : Ob} (x : Γ ⟶ X) (hx : x.isPure = Bool.true) :
    (memEmptySet x).isPure = Bool.true := by prove_pure

theorem singletonNeEmpty_isPure {Γ X : Ob} (x : Γ ⟶ X) (hx : x.isPure = Bool.true) :
    (singletonNeEmpty x).isPure = Bool.true := by
  have _ := @memSingleton_isPure
  have _ := @memEmptySet_isPure
  prove_pure

theorem powExt_isPure {Γ X : Ob} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    {h₁ : (Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⊢ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))}
    {h₂ : (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)) ⊢ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (powExt h₁ h₂).isPure = Bool.true := by prove_pure

theorem powExtCtx_isPure {Γ X : Ob} {θ : Pred Γ} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    {h₁ : ((θ ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))) ⊢ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))}
    {h₂ : ((θ ∘ Mor.fst) ∧ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst))) ⊢ₜ (Mor.snd ∈ₜ (S₁ ∘ Mor.fst))}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (powExtCtx h₁ h₂).isPure = Bool.true := by prove_pure

theorem powExtForall_isPure {Γ X : Ob} {θ : Pred Γ} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    {h : θ ⊢ₜ forallₜ ((Mor.snd ∈ₜ (S₁ ∘ Mor.fst)) ⇔ₜ (Mor.snd ∈ₜ (S₂ ∘ Mor.fst)))}
    (hh : h.isPure = Bool.true) :
    (powExtForall h).isPure = Bool.true := by prove_pure

theorem funExt_isPure {Γ X Y : Ob} {f₁ f₂ : Γ ⟶ (Y ^ₜ X)}
    {h : Valid ((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
                (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd))}
    (hh : h.isPure = Bool.true) :
    (funExt h).isPure = Bool.true := by prove_pure

theorem funExtCtx_isPure {Γ X Y : Ob} {θ : Pred Γ} {f₁ f₂ : Γ ⟶ (Y ^ₜ X)}
    {h : (θ ∘ Mor.fst) ⊢ₜ
         ((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
          (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd))}
    (hh : h.isPure = Bool.true) :
    (funExtCtx h).isPure = Bool.true := by prove_pure

theorem funExtForall_isPure {Γ X Y : Ob} {θ : Pred Γ} {f₁ f₂ : Γ ⟶ (Y ^ₜ X)}
    {h : θ ⊢ₜ forallₜ ((Mor.eval ∘ Mor.pair (f₁ ∘ Mor.fst) Mor.snd) =ₜ
                       (Mor.eval ∘ Mor.pair (f₂ ∘ Mor.fst) Mor.snd))}
    (hh : h.isPure = Bool.true) :
    (funExtForall h).isPure = Bool.true := by prove_pure

theorem existsₜ_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (hφ : φ.isPure = Bool.true) :
    (existsₜ φ).isPure = Bool.true := by prove_pure

theorem existsElimValidAt_isPure {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Δ}
    {σ : Δ ⟶ Γ} {hEx : Valid (existsₜ φ ∘ σ)}
    {h : (φ ∘ (σ ×ₘ Mor.id)) ⊢ₜ (ψ ∘ Mor.fst)}
    (hhEx : hEx.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (existsElimValidAt σ hEx h).isPure = Bool.true := by prove_pure

theorem existsElimValid_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Γ}
    {hEx : Valid (existsₜ φ)} {h : φ ⊢ₜ (ψ ∘ Mor.fst)}
    (hhEx : hEx.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (existsElimValid hEx h).isPure = Bool.true := by prove_pure

theorem existsUniqueₜ_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (hφ : φ.isPure = Bool.true) :
    (existsUniqueₜ φ).isPure = Bool.true := by prove_pure

theorem existsUniqueEx_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {h : Valid (existsUniqueₜ φ)}
    (hh : h.isPure = Bool.true) :
    (existsUniqueEx h).isPure = Bool.true := by prove_pure

theorem existsUniqueUniq_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {h : Valid (existsUniqueₜ φ)}
    (hh : h.isPure = Bool.true) :
    (existsUniqueUniq h).isPure = Bool.true := by prove_pure

theorem theSubMono_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hhUniq : hUniq.isPure = Bool.true) :
    (theSubMono R hUniq).isPure = Bool.true := by prove_pure

theorem theSurjOf_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {hEx : Valid (existsₜ R)}
    {m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R)}
    (hhEx : hEx.isPure = Bool.true) (hm : m.isPure = Bool.true) :
    (theSurjOf R hEx m).isPure = Bool.true := by prove_pure

theorem theOf_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R)}
    {hSurj : Valid (Mor.chi m)}
    (hm : m.isPure = Bool.true) (hhSurj : hSurj.isPure = Bool.true) :
    (theOf R m hSurj).isPure = Bool.true := by prove_pure

theorem theSpecOf_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R)}
    {hSurj : Valid (Mor.chi m)}
    (hm : m.isPure = Bool.true) (hhSurj : hSurj.isPure = Bool.true) :
    (theSpecOf R m hSurj).isPure = Bool.true := by prove_pure

theorem theUniqueOf_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R)}
    {hSurj : Valid (Mor.chi m)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    {g : Γ ⟶ Y} {hg : Valid (R ∘ Mor.pair Mor.id g)}
    (hm : m.isPure = Bool.true) (hhSurj : hSurj.isPure = Bool.true)
    (hhUniq : hUniq.isPure = Bool.true) (hhg : hg.isPure = Bool.true) :
    (theUniqueOf R m hSurj hUniq hg).isPure = Bool.true := by prove_pure

theorem theSurj_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {hEx : Valid (existsₜ R)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hhEx : hEx.isPure = Bool.true) (hhUniq : hUniq.isPure = Bool.true) :
    (theSurj R hEx hUniq).isPure = Bool.true := by
  have _ := theSubMono_isPure hhUniq
  exact theSurjOf_isPure hhEx (theSubMono_isPure hhUniq)

theorem the_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {hEx : Valid (existsₜ R)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hhEx : hEx.isPure = Bool.true) (hhUniq : hUniq.isPure = Bool.true) :
    (the R hEx hUniq).isPure = Bool.true := by
  have hm := theSubMono_isPure hhUniq
  have hs := theSurjOf_isPure hhEx hm
  exact theOf_isPure hm hs

theorem theSpec_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {hEx : Valid (existsₜ R)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    (hhEx : hEx.isPure = Bool.true) (hhUniq : hUniq.isPure = Bool.true) :
    (theSpec R hEx hUniq).isPure = Bool.true := by
  have hm := theSubMono_isPure hhUniq
  have hs := theSurjOf_isPure hhEx hm
  exact theSpecOf_isPure hm hs

theorem theUnique_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)}
    {hEx : Valid (existsₜ R)}
    {hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)}
    {g : Γ ⟶ Y} {hg : Valid (R ∘ Mor.pair Mor.id g)}
    (hhEx : hEx.isPure = Bool.true) (hhUniq : hUniq.isPure = Bool.true)
    (hhg : hg.isPure = Bool.true) :
    (theUnique R hEx hUniq hg).isPure = Bool.true := by
  have hm := theSubMono_isPure hhUniq
  have hs := theSurjOf_isPure hhEx hm
  exact theUniqueOf_isPure hm hs hhUniq hhg

theorem theUniqueEx_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)} {h : Valid (existsUniqueₜ R)}
    (hh : h.isPure = Bool.true) :
    (theUniqueEx R h).isPure = Bool.true := by prove_pure

theorem theUniqueExSpec_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)} {h : Valid (existsUniqueₜ R)}
    (hh : h.isPure = Bool.true) :
    (theUniqueExSpec R h).isPure = Bool.true := by prove_pure

theorem theUniqueExUnique_isPure {Γ Y : Ob} {R : Pred (Γ ×ₜ Y)} {h : Valid (existsUniqueₜ R)}
    {g : Γ ⟶ Y} {hg : Valid (R ∘ Mor.pair Mor.id g)}
    (hh : h.isPure = Bool.true) (hhg : hg.isPure = Bool.true) :
    (theUniqueExUnique R h hg).isPure = Bool.true := by prove_pure

theorem ttValid_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ttValid Γ).isPure = Bool.true := by prove_pure

theorem ttIntro_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (ttIntro φ).isPure = Bool.true := by prove_pure

theorem ttSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (ttSubst σ).isPure = Bool.true := by prove_pure

theorem validOfTtEntails_isPure {Γ : Ob} {φ : Pred Γ} {h : tt ⊢ₜ φ}
    (hh : h.isPure = Bool.true) : (validOfTtEntails h).isPure = Bool.true := by prove_pure

theorem andSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ ψ : Pred Γ}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (andSubst σ φ ψ).isPure = Bool.true := by prove_pure

theorem andCong_isPure {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    {hφ : φ₁ ≅ φ₂} {hψ : ψ₁ ≅ ψ₂}
    (hhφ : hφ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (andCong hφ hψ).isPure = Bool.true := by prove_pure

theorem andIntroValid_isPure {Γ : Ob} {φ ψ : Pred Γ} {hφ : Valid φ} {hψ : Valid ψ}
    (hhφ : hφ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (andIntroValid hφ hψ).isPure = Bool.true := by prove_pure

theorem andIntro_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {hφ : θ ⊢ₜ φ} {hψ : θ ⊢ₜ ψ}
    (hhφ : hφ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (andIntro hφ hψ).isPure = Bool.true := by prove_pure

theorem andElim1Valid_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid (φ ∧ₜ ψ)}
    (hh : h.isPure = Bool.true) : (andElim1Valid h).isPure = Bool.true := by prove_pure

theorem andElim2Valid_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid (φ ∧ₜ ψ)}
    (hh : h.isPure = Bool.true) : (andElim2Valid h).isPure = Bool.true := by prove_pure

theorem andElim1_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (andElim1 φ ψ).isPure = Bool.true := by prove_pure

theorem andElim2_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (andElim2 φ ψ).isPure = Bool.true := by prove_pure

theorem andElim1Ctx_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ (φ ∧ₜ ψ)}
    (hh : h.isPure = Bool.true) : (andElim1Ctx h).isPure = Bool.true := by prove_pure

theorem andElim2Ctx_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ (φ ∧ₜ ψ)}
    (hh : h.isPure = Bool.true) : (andElim2Ctx h).isPure = Bool.true := by prove_pure

theorem andSymm_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (andSymm φ ψ).isPure = Bool.true := by prove_pure

theorem andAssocL_isPure {Γ : Ob} {φ ψ ρ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) (hρ : ρ.isPure = Bool.true) :
    (andAssocL φ ψ ρ).isPure = Bool.true := by prove_pure

theorem andAssocR_isPure {Γ : Ob} {φ ψ ρ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) (hρ : ρ.isPure = Bool.true) :
    (andAssocR φ ψ ρ).isPure = Bool.true := by prove_pure

theorem eqSubstMap_isPure {Δ Γ X : Ob} {σ : Δ ⟶ Γ} {t u : Γ ⟶ X}
    (hσ : σ.isPure = Bool.true) (ht : t.isPure = Bool.true) (hu : u.isPure = Bool.true) :
    (eqSubstMap σ t u).isPure = Bool.true := by prove_pure

theorem eqCongTerm_isPure {Γ X : Ob} {t₁ t₂ u₁ u₂ : Γ ⟶ X}
    {ht : t₁ ≅ t₂} {hu : u₁ ≅ u₂}
    (hht : ht.isPure = Bool.true) (hhu : hu.isPure = Bool.true) :
    (eqCongTerm ht hu).isPure = Bool.true := by prove_pure

theorem eqRefl_isPure {Γ X : Ob} {t : Γ ⟶ X} (ht : t.isPure = Bool.true) :
    (eqRefl t).isPure = Bool.true := by prove_pure

theorem eqReflEntails_isPure {Γ X : Ob} {φ : Pred Γ} {t : Γ ⟶ X}
    (hφ : φ.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (eqReflEntails φ t).isPure = Bool.true := by prove_pure

theorem eqElim_isPure {Γ X : Ob} {φ : Pred Γ} {t u : Γ ⟶ X} {h : φ ⊢ₜ (t =ₜ u)}
    (hh : h.isPure = Bool.true) : (eqElim h).isPure = Bool.true := by prove_pure

theorem eqSymm_isPure {Γ X : Ob} {φ : Pred Γ} {t u : Γ ⟶ X} {h : φ ⊢ₜ (t =ₜ u)}
    (hh : h.isPure = Bool.true) : (eqSymm h).isPure = Bool.true := by prove_pure

theorem eqTrans_isPure {Γ X : Ob} {φ : Pred Γ} {t u v : Γ ⟶ X}
    {h₁ : φ ⊢ₜ (t =ₜ u)} {h₂ : φ ⊢ₜ (u =ₜ v)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (eqTrans h₁ h₂).isPure = Bool.true := by prove_pure

theorem eqCong_isPure {Γ X Y : Ob} {φ : Pred Γ} {f : X ⟶ Y} {t u : Γ ⟶ X}
    {h : φ ⊢ₜ (t =ₜ u)} (hf : f.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (eqCong f h).isPure = Bool.true := by prove_pure

theorem eqSubstPred_isPure {Γ X : Ob} {θ : Pred Γ} {P : Pred (Γ ×ₜ X)} {t u : Γ ⟶ X}
    {heq : θ ⊢ₜ (t =ₜ u)} {ht : θ ⊢ₜ (P ∘ Mor.pair Mor.id t)}
    (hheq : heq.isPure = Bool.true) (hht : ht.isPure = Bool.true) :
    (eqSubstPred P heq ht).isPure = Bool.true := by prove_pure

theorem impSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ ψ : Pred Γ}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (impSubst σ φ ψ).isPure = Bool.true := by prove_pure

theorem impCong_isPure {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    {hφ : φ₁ ≅ φ₂} {hψ : ψ₁ ≅ ψ₂}
    (hhφ : hφ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (impCong hφ hψ).isPure = Bool.true := by prove_pure

theorem impIntro_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : (θ ∧ₜ φ) ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : (impIntro h).isPure = Bool.true := by prove_pure

private theorem impIntroSwap_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : (φ ∧ₜ θ) ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : (impIntroSwap h).isPure = Bool.true := by prove_pure

theorem impElimValid_isPure {Γ : Ob} {φ ψ : Pred Γ} {himp : Valid (φ ⇒ₜ ψ)} {hφ : Valid φ}
    (hhimp : himp.isPure = Bool.true) (hhφ : hφ.isPure = Bool.true) :
    (impElimValid himp hφ).isPure = Bool.true := by prove_pure

theorem impElim_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {himp : θ ⊢ₜ (φ ⇒ₜ ψ)} {hφ : θ ⊢ₜ φ}
    (hhimp : himp.isPure = Bool.true) (hhφ : hφ.isPure = Bool.true) :
    (impElim himp hφ).isPure = Bool.true := by prove_pure

theorem impRefl_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (impRefl φ).isPure = Bool.true := by prove_pure

theorem impTrans_isPure {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    {h₁ : θ ⊢ₜ (φ ⇒ₜ ψ)} {h₂ : θ ⊢ₜ (ψ ⇒ₜ ρ)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (impTrans h₁ h₂).isPure = Bool.true := by prove_pure

theorem impIntroValid_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : φ ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : (impIntroValid h).isPure = Bool.true := by prove_pure

theorem entailsOfImpValid_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid (φ ⇒ₜ ψ)}
    (hh : h.isPure = Bool.true) : (entailsOfImpValid h).isPure = Bool.true := by prove_pure

theorem iffSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ ψ : Pred Γ}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (iffSubst σ φ ψ).isPure = Bool.true := by prove_pure

theorem iffCong_isPure {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    {hφ : φ₁ ≅ φ₂} {hψ : ψ₁ ≅ ψ₂}
    (hhφ : hφ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (iffCong hφ hψ).isPure = Bool.true := by prove_pure

theorem iffIntro_isPure {Γ : Ob} {θ φ ψ : Pred Γ}
    {h₁ : (θ ∧ₜ φ) ⊢ₜ ψ} {h₂ : (θ ∧ₜ ψ) ⊢ₜ φ}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (iffIntro h₁ h₂).isPure = Bool.true := by prove_pure

theorem iffElim1_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ (φ ⇔ₜ ψ)}
    (hh : h.isPure = Bool.true) : (iffElim1 h).isPure = Bool.true := by prove_pure

theorem iffElim2_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ (φ ⇔ₜ ψ)}
    (hh : h.isPure = Bool.true) : (iffElim2 h).isPure = Bool.true := by prove_pure

theorem iffToEq_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid (φ ⇔ₜ ψ)}
    (hh : h.isPure = Bool.true) : (iffToEq h).isPure = Bool.true := by prove_pure

theorem iffToEqEntails_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ (φ ⇔ₜ ψ)}
    (hh : h.isPure = Bool.true) : (iffToEqEntails h).isPure = Bool.true := by prove_pure

theorem forallSubst_isPure {Δ Γ X : Ob} {σ : Δ ⟶ Γ} {φ : Pred (Γ ×ₜ X)}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) :
    (forallSubst σ φ).isPure = Bool.true := by prove_pure

theorem forallCong_isPure {Γ X : Ob} {φ₁ φ₂ : Pred (Γ ×ₜ X)} {h : φ₁ ≅ φ₂}
    (hh : h.isPure = Bool.true) : (forallCong h).isPure = Bool.true := by prove_pure

theorem forallIntro_isPure {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    {h : (θ ∘ Mor.fst) ⊢ₜ φ} (hh : h.isPure = Bool.true) :
    (forallIntro h).isPure = Bool.true := by prove_pure

theorem forallIntroValid_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {h : Valid φ}
    (hh : h.isPure = Bool.true) : (forallIntroValid h).isPure = Bool.true := by prove_pure

theorem forallElim_isPure {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    {h : θ ⊢ₜ forallₜ φ} {t : Γ ⟶ X}
    (hh : h.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (forallElim h t).isPure = Bool.true := by prove_pure

theorem forallElimValid_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)}
    {h : Valid (forallₜ φ)} {t : Γ ⟶ X}
    (hh : h.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (forallElimValid h t).isPure = Bool.true := by prove_pure

theorem forallMono_isPure {Γ X : Ob} {φ ψ : Pred (Γ ×ₜ X)} {h : φ ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : (forallMono h).isPure = Bool.true := by prove_pure

theorem ffSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (ffSubst σ).isPure = Bool.true := by prove_pure

theorem ffElim_isPure {Γ : Ob} {ψ : Pred Γ} (hψ : ψ.isPure = Bool.true) :
    (ffElim ψ).isPure = Bool.true := by prove_pure

theorem ffElimCtx_isPure {Γ : Ob} {θ : Pred Γ} {h : θ ⊢ₜ ff} {ψ : Pred Γ}
    (hh : h.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (ffElimCtx h ψ).isPure = Bool.true := by prove_pure

theorem notSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ : Pred Γ}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) :
    (notSubst σ φ).isPure = Bool.true := by prove_pure

theorem notCong_isPure {Γ : Ob} {φ₁ φ₂ : Pred Γ} {h : φ₁ ≅ φ₂}
    (hh : h.isPure = Bool.true) : (notCong h).isPure = Bool.true := by prove_pure

theorem notIntro_isPure {Γ : Ob} {θ φ : Pred Γ} {h : (θ ∧ₜ φ) ⊢ₜ ff}
    (hh : h.isPure = Bool.true) : (notIntro h).isPure = Bool.true := by prove_pure

theorem notElim_isPure {Γ : Ob} {θ φ : Pred Γ} {hn : θ ⊢ₜ (¬ₜφ)} {hφ : θ ⊢ₜ φ} {ψ : Pred Γ}
    (hhn : hn.isPure = Bool.true) (hhφ : hφ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (notElim hn hφ ψ).isPure = Bool.true := by prove_pure

theorem orSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ ψ : Pred Γ}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (orSubst σ φ ψ).isPure = Bool.true := by
  have _ := orOp_isPure; prove_pure

theorem orCong_isPure {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    {hφ : φ₁ ≅ φ₂} {hψ : ψ₁ ≅ ψ₂}
    (hhφ : hφ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (orCong hφ hψ).isPure = Bool.true := by
  have _ := orOp_isPure; prove_pure

theorem orIntro1Valid_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid φ}
    (hh : h.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (orIntro1Valid (ψ := ψ) h).isPure = Bool.true := by
  have _ := orOp_isPure; have _ := orOpIntro1_isPure; prove_pure

theorem orIntro2Valid_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid ψ}
    (hφ : φ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (orIntro2Valid (φ := φ) h).isPure = Bool.true := by
  have _ := orOp_isPure; have _ := orOpIntro2_isPure; prove_pure

theorem orIntro1_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (orIntro1 φ ψ).isPure = Bool.true := by
  have _ := orOp_isPure; have _ := orOpIntro1_isPure; prove_pure

theorem orIntro2_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (orIntro2 φ ψ).isPure = Bool.true := by
  have _ := orOp_isPure; have _ := orOpIntro2_isPure; prove_pure

theorem orIntro1Ctx_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ φ}
    (hh : h.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (orIntro1Ctx (ψ := ψ) h).isPure = Bool.true := by
  have _ := orOp_isPure; have _ := orOpIntro1_isPure; prove_pure

theorem orIntro2Ctx_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ ψ}
    (hφ : φ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (orIntro2Ctx (φ := φ) h).isPure = Bool.true := by
  have _ := orOp_isPure; have _ := orOpIntro2_isPure; prove_pure

theorem orUnfold_isPure {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : φ.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) :
    (orUnfold φ ψ).isPure = Bool.true := by
  have _ := orBodyU_isPure; have _ := orOp_isPure
  have _ := orOpIntro1_isPure; have _ := orOpIntro2_isPure
  prove_pure

theorem orElimValid_isPure {Γ : Ob} {φ ψ ρ : Pred Γ}
    {hOr : Valid (φ ∨ₜ ψ)} {h₁ : φ ⊢ₜ ρ} {h₂ : ψ ⊢ₜ ρ}
    (hhOr : hOr.isPure = Bool.true) (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (orElimValid hOr h₁ h₂).isPure = Bool.true := by
  have _ := orBodyU_isPure; have _ := orOp_isPure; prove_pure

theorem orElim_isPure {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    {h₁ : (θ ∧ₜ φ) ⊢ₜ ρ} {h₂ : (θ ∧ₜ ψ) ⊢ₜ ρ}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (orElim h₁ h₂).isPure = Bool.true := by
  have _ := orBodyU_isPure; have _ := orOp_isPure; prove_pure

theorem orElimCtx_isPure {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    {hOr : θ ⊢ₜ (φ ∨ₜ ψ)} {h₁ : (θ ∧ₜ φ) ⊢ₜ ρ} {h₂ : (θ ∧ₜ ψ) ⊢ₜ ρ}
    (hhOr : hOr.isPure = Bool.true) (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (orElimCtx hOr h₁ h₂).isPure = Bool.true := by
  have _ := orBodyU_isPure; have _ := orOp_isPure; prove_pure

theorem memSubst_isPure {Δ Γ X : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ X} {S : Γ ⟶ (Ob.omega ^ₜ X)}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hS : S.isPure = Bool.true) :
    (memSubst σ x S).isPure = Bool.true := by prove_pure

theorem memCong_isPure {Γ X : Ob} {x₁ x₂ : Γ ⟶ X} {S₁ S₂ : Γ ⟶ (Ob.omega ^ₜ X)}
    {hx : x₁ ≅ x₂} {hS : S₁ ≅ S₂}
    (hhx : hx.isPure = Bool.true) (hhS : hS.isPure = Bool.true) :
    (memCong hx hS).isPure = Bool.true := by prove_pure

theorem memCurry_isPure {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {u : Δ ⟶ Γ} {t : Δ ⟶ X}
    (hφ : φ.isPure = Bool.true) (hu : u.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (memCurry φ u t).isPure = Bool.true := by prove_pure

theorem existsSubst_isPure {Δ Γ X : Ob} {σ : Δ ⟶ Γ} {φ : Pred (Γ ×ₜ X)}
    (hσ : σ.isPure = Bool.true) (hφ : φ.isPure = Bool.true) :
    (existsSubst σ φ).isPure = Bool.true := by prove_pure

theorem existsCong_isPure {Γ X : Ob} {φ₁ φ₂ : Pred (Γ ×ₜ X)} {h : φ₁ ≅ φ₂}
    (hh : h.isPure = Bool.true) : (existsCong h).isPure = Bool.true := by prove_pure

theorem existsIntroValidAt_isPure {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {σ : Δ ⟶ Γ} {t : Δ ⟶ X}
    {h : Valid (φ ∘ Mor.pair σ t)} (hh : h.isPure = Bool.true) :
    (existsIntroValidAt σ t h).isPure = Bool.true := by prove_pure

theorem existsIntroValid_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {t : Γ ⟶ X}
    {h : Valid (φ ∘ Mor.pair Mor.id t)} (hh : h.isPure = Bool.true) :
    (existsIntroValid t h).isPure = Bool.true := by prove_pure

theorem existsIntro_isPure {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {t : Γ ⟶ X}
    (hφ : φ.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (existsIntro (φ := φ) t).isPure = Bool.true := by prove_pure

theorem existsIntroCtx_isPure {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)} {t : Γ ⟶ X}
    {h : θ ⊢ₜ (φ ∘ Mor.pair Mor.id t)} (hh : h.isPure = Bool.true) :
    (existsIntroCtx t h).isPure = Bool.true := by prove_pure

theorem existsElim_isPure {Γ X : Ob} {θ ψ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    {h : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (ψ ∘ Mor.fst)} (hh : h.isPure = Bool.true) :
    (existsElim h).isPure = Bool.true := by
  have _ := @impIntroSwap_isPure; prove_pure

theorem existsElimCtx_isPure {Γ X : Ob} {θ ψ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    {hEx : θ ⊢ₜ existsₜ φ} {h : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (ψ ∘ Mor.fst)}
    (hhEx : hEx.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (existsElimCtx hEx h).isPure = Bool.true := by
  have _ := @impIntroSwap_isPure; prove_pure

theorem existsMono_isPure {Γ X : Ob} {φ ψ : Pred (Γ ×ₜ X)} {h : φ ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : (existsMono h).isPure = Bool.true := by prove_pure

-- ============================================================
-- O(1) Shape and Extensional-Equality Lemmas
-- ============================================================

theorem eqProjEq_extEq (X : Ob) (hX : X.kind.isDiscrete = false) :
    (eqProjEq X).extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ hX
    (Protop.Proof.trans_extEq_of_left _ _ hX
      (Proof.compCongR_extEq _ _ hX
        (Protop.Proof.sym_extEq _ rfl
          (Protop.Proof.trans_extEq_of_right _ _ rfl
            (Protop.Proof.trans_extEq_of_left _ _ rfl
              (Protop.Proof.cong_extEq_of_left _ _ rfl (Protop.Proof.omegaFactor_extEq _ rfl)))))))

theorem proofOfEq_extEq {Γ X : Ob} {t u : Γ ⟶ X} (h : Valid (t =ₜ u))
    (hX : X.kind.isDiscrete = false) :
    (proofOfEq h).extEq = false :=
  hX

theorem eqSymm_extEq {Γ : Ob} {φ : Pred Γ} {X : Ob} {t u : Γ ⟶ X} (h : φ ⊢ₜ (t =ₜ u)) :
    (eqSymm h).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

theorem eqTrans_extEq {Γ : Ob} {φ : Pred Γ} {X : Ob} {t u v : Γ ⟶ X}
    (h₁ : φ ⊢ₜ (t =ₜ u)) (h₂ : φ ⊢ₜ (u =ₜ v)) :
    (eqTrans h₁ h₂).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

theorem eqCong_extEq {Γ X Y : Ob} {φ : Pred Γ} (f : X ⟶ Y) {t u : Γ ⟶ X}
    (h : φ ⊢ₜ (t =ₜ u)) :
    (eqCong f h).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

theorem andProj1_extEq : andProj1.extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ rfl
    (Proof.compCongR_extEq _ _ rfl
      (Protop.Proof.sym_extEq _ rfl
        (Protop.Proof.trans_extEq_of_right _ _ rfl
          (Protop.Proof.trans_extEq_of_left _ _ rfl
            (Protop.Proof.cong_extEq_of_left _ _ rfl (Protop.Proof.omegaFactor_extEq _ rfl))))))

theorem andProj2_extEq : andProj2.extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ rfl
    (Proof.compCongR_extEq _ _ rfl
      (Protop.Proof.sym_extEq _ rfl
        (Protop.Proof.trans_extEq_of_right _ _ rfl
          (Protop.Proof.trans_extEq_of_left _ _ rfl
            (Protop.Proof.cong_extEq_of_left _ _ rfl (Protop.Proof.omegaFactor_extEq _ rfl))))))

theorem andElim1Valid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ∧ₜ ψ)) :
    (andElim1Valid h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl
          (Proof.compCongL_extEq _ _ rfl andProj1_extEq))))

theorem andElim2Valid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ∧ₜ ψ)) :
    (andElim2Valid h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl
          (Proof.compCongL_extEq _ _ rfl andProj2_extEq))))

theorem impIntro_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : (θ ∧ₜ φ) ⊢ₜ ψ) :
    (impIntro h).extEq = false :=
  validCong_extEq_of_h _ _ (validCong_extEq_of_h _ _ (eqOfProof_extEq _))

theorem impIntroValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : φ ⊢ₜ ψ) :
    (impIntroValid h).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

theorem impElimValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (himp : Valid (φ ⇒ₜ ψ)) (hφ : Valid φ) :
    (impElimValid himp hφ).extEq = false :=
  andElim2Valid_extEq _

theorem impElim_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (himp : θ ⊢ₜ (φ ⇒ₜ ψ)) (hφ : θ ⊢ₜ φ) :
    (impElim himp hφ).extEq = false :=
  impElimValid_extEq _ _

theorem forallIntroValid_extEq {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (h : Valid φ) :
    (forallIntroValid h).extEq = false :=
  validCong_extEq_of_h _ _ (eqOfProof_extEq _)

theorem forallOpElimValid_extEq {Γ X : Ob} {g : Γ ⟶ (Ob.omega ^ₜ X)}
    (h : Valid (forallOp X ∘ g)) (t : Γ ⟶ X) :
    (forallOpElimValid h t).extEq = false := by
  dsimp only [forallOpElimValid]
  refine Protop.Proof.trans_extEq_of_left _ _ rfl ?_
  refine Proof.compCongR_extEq _ _ rfl ?_
  dsimp only [Protop.Proof.pairCong, Protop.Proof.pairUnique]
  refine Protop.Proof.fibUnique_extEq_of_left _ _ ?_
  refine Protop.Proof.trans_extEq_of_right _ _ rfl ?_
  refine Protop.Proof.trans_extEq_of_left _ _ rfl ?_
  exact proofOfEq_extEq _ rfl

theorem forallElimValid_extEq {Γ X : Ob} {φ : Pred (Γ ×ₜ X)}
    (h : Valid (forallₜ φ)) (t : Γ ⟶ X) :
    (forallElimValid h t).extEq = false :=
  validCong_extEq_of_h _ _ (forallOpElimValid_extEq _ t)

theorem orOpIntro1_extEq : orOpIntro1.extEq = false := rfl

theorem orOpIntro2_extEq : orOpIntro2.extEq = false := rfl

theorem orIntro1Valid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid φ) :
    (orIntro1Valid (ψ := ψ) h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl
        (Proof.compCongL_extEq _ _ rfl orOpIntro1_extEq)))

theorem orIntro2Valid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid ψ) :
    (orIntro2Valid (φ := φ) h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl
        (Proof.compCongL_extEq _ _ rfl orOpIntro2_extEq)))

theorem orElimValid_extEq {Γ : Ob} {φ ψ ρ : Pred Γ}
    (hOr : Valid (φ ∨ₜ ψ)) (h₁ : φ ⊢ₜ ρ) (h₂ : ψ ⊢ₜ ρ) :
    (orElimValid hOr h₁ h₂).extEq = false :=
  impElimValid_extEq _ _

theorem orElim_extEq {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    (h₁ : (θ ∧ₜ φ) ⊢ₜ ρ) (h₂ : (θ ∧ₜ ψ) ⊢ₜ ρ) :
    (orElim h₁ h₂).extEq = false :=
  orElimValid_extEq _ _ _

theorem orElimCtx_extEq {Γ : Ob} {θ φ ψ ρ : Pred Γ}
    (hOr : θ ⊢ₜ (φ ∨ₜ ψ)) (h₁ : (θ ∧ₜ φ) ⊢ₜ ρ) (h₂ : (θ ∧ₜ ψ) ⊢ₜ ρ) :
    (orElimCtx hOr h₁ h₂).extEq = false :=
  orElimValid_extEq _ _ _

theorem notIntro_extEq {Γ : Ob} {θ φ : Pred Γ} (h : (θ ∧ₜ φ) ⊢ₜ ff) :
    (notIntro h).extEq = false :=
  impIntro_extEq h

theorem existsₜ_shape {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) :
    (existsₜ φ).shape = .other := rfl

theorem existsIntroValidAt_extEq {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (σ : Δ ⟶ Γ) (t : Δ ⟶ X)
    (h : Valid (φ ∘ Mor.pair σ t)) :
    (existsIntroValidAt σ t h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl
        (Proof.compCongL_extEq _ _ rfl (Protop.Proof.imIntro_extEq _))))

theorem existsIntroValid_extEq {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X)
    (h : Valid (φ ∘ Mor.pair Mor.id t)) :
    (existsIntroValid t h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl (existsIntroValidAt_extEq Mor.id t h)

theorem existsIntro_extEq {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X) :
    (existsIntro (φ := φ) t).extEq = false :=
  existsIntroValidAt_extEq _ _ _

theorem existsIntroCtx_extEq {Γ X : Ob} {θ : Pred Γ} {φ : Pred (Γ ×ₜ X)} (t : Γ ⟶ X)
    (h : θ ⊢ₜ (φ ∘ Mor.pair Mor.id t)) :
    (existsIntroCtx t h).extEq = false :=
  entailsTrans_extEq_of_h2 h (existsIntro t) (existsIntro_extEq t)

theorem existsElimValid_extEq {Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Γ}
    (hEx : Valid (existsₜ φ)) (h : φ ⊢ₜ (ψ ∘ Mor.fst)) :
    (existsElimValid hEx h).extEq = false :=
  validOfEntails_extEq_of_h hEx _ (Protop.Proof.imElim_extEq _ _ _)

theorem existsElim_extEq {Γ X : Ob} {θ ψ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (h : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (ψ ∘ Mor.fst)) :
    (existsElim h).extEq = false :=
  impElim_extEq _ _

theorem existsElimCtx_extEq {Γ X : Ob} {θ ψ : Pred Γ} {φ : Pred (Γ ×ₜ X)}
    (hEx : θ ⊢ₜ existsₜ φ) (h : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (ψ ∘ Mor.fst)) :
    (existsElimCtx hEx h).extEq = false :=
  impElimValid_extEq _ _

theorem existsElimValidAt_extEq {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)} {ψ : Pred Δ} (σ : Δ ⟶ Γ)
    (hEx : Valid (existsₜ φ ∘ σ)) (h : (φ ∘ (σ ×ₘ Mor.id)) ⊢ₜ (ψ ∘ Mor.fst)) :
    (existsElimValidAt σ hEx h).extEq = false :=
  impElimValid_extEq _ _

theorem existsSubst_extEq {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (φ : Pred (Γ ×ₜ X)) :
    (existsSubst σ φ).extEq = false :=
  entailsAntisym_extEq _ _

theorem existsCong_extEq {Γ X : Ob} {φ₁ φ₂ : Pred (Γ ×ₜ X)} (h : φ₁ ≅ φ₂) :
    (existsCong h).extEq = false :=
  entailsAntisym_extEq _ _

theorem existsMono_extEq {Γ X : Ob} {φ ψ : Pred (Γ ×ₜ X)} (h : φ ⊢ₜ ψ) :
    (existsMono h).extEq = false :=
  Protop.Proof.imElim_extEq _ _ _

theorem existsUnfold_extEq {Γ X : Ob} (φ : Pred (Γ ×ₜ X)) :
    (existsUnfold φ).extEq = false :=
  entailsAntisym_extEq _ _

theorem theSubMono_extEq {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    (theSubMono R hUniq).extEq = false := rfl

theorem theOf_shape {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (m : Mor.pi1 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R) ≅
         Mor.pi2 (Mor.fst ∘ compInc R) (Mor.fst ∘ compInc R))
    (hSurj : Valid (Mor.chi m)) :
    (theOf R m hSurj).shape = .other :=
  Protop.Mor.comp_comp_shape_other Mor.snd (compInc R) _

theorem the_shape {Γ Y : Ob} (R : Pred (Γ ×ₜ Y))
    (hEx : Valid (existsₜ R))
    (hUniq : ((R ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
              (R ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
             ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd)) :
    (the R hEx hUniq).shape = .other :=
  theOf_shape R _ _

end Protop.Internal
