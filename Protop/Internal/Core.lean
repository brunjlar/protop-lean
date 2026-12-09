import Protop.Syntax
import Protop.Combinators
import Protop.Purity

set_option relaxedAutoImplicit false

namespace Protop.Internal

open Protop

-- ============================================================
-- 1. Product, exponential, and monomorphism proof combinators
-- ============================================================

def prodMap {X₁ X₂ Y₁ Y₂ : Ob} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (X₁ ×ₜ X₂) ⟶ (Y₁ ×ₜ Y₂) :=
  Mor.pair (f ∘ Mor.fst) (g ∘ Mor.snd)

scoped infixr:70 " ×ₘ " => prodMap

def swap {X Y : Ob} : (X ×ₜ Y) ⟶ (Y ×ₜ X) :=
  Mor.pair Mor.snd Mor.fst

def diag (X : Ob) : X ⟶ (X ×ₜ X) :=
  Mor.pair Mor.id Mor.id

namespace Proof

def compCongL {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} (p : f₁ ≅ f₂) (g : X ⟶ Y) :
    (f₁ ∘ g) ≅ (f₂ ∘ g) :=
  Protop.Proof.cong p (Protop.Proof.refl g)

def compCongR {X Y Z : Ob} (f : Y ⟶ Z) {g₁ g₂ : X ⟶ Y} (p : g₁ ≅ g₂) :
    (f ∘ g₁) ≅ (f ∘ g₂) :=
  Protop.Proof.cong (Protop.Proof.refl f) p

def bangComp {X Y : Ob} (f : X ⟶ Y) : (Mor.bang Y ∘ f) ≅ Mor.bang X :=
  Protop.Proof.term _ _

def pairEta {X Y : Ob} : Mor.pair (Mor.fst (X := X) (Y := Y)) Mor.snd ≅ Mor.id :=
  Protop.Proof.pairUnique
    (Protop.Proof.pair1 Mor.fst Mor.snd ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.fst))
    (Protop.Proof.pair2 Mor.fst Mor.snd ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.snd))

def fstProdMap {X₁ X₂ Y₁ Y₂ : Ob} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (Mor.fst ∘ (f ×ₘ g)) ≅ (f ∘ Mor.fst) :=
  Protop.Proof.pair1 _ _

def sndProdMap {X₁ X₂ Y₁ Y₂ : Ob} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (Mor.snd ∘ (f ×ₘ g)) ≅ (g ∘ Mor.snd) :=
  Protop.Proof.pair2 _ _

def prodMapPair {Z X₁ X₂ Y₁ Y₂ : Ob}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (u : Z ⟶ X₁) (v : Z ⟶ X₂) :
    ((f ×ₘ g) ∘ Mor.pair u v) ≅ Mor.pair (f ∘ u) (g ∘ v) :=
  Protop.Proof.pairComp (f ∘ Mor.fst) (g ∘ Mor.snd) (Mor.pair u v) ⟫
  Protop.Proof.pairCong
    (Protop.Proof.ass f Mor.fst (Mor.pair u v) ⟫ compCongR f (Protop.Proof.pair1 u v))
    (Protop.Proof.ass g Mor.snd (Mor.pair u v) ⟫ compCongR g (Protop.Proof.pair2 u v))

def prodMapId (X Y : Ob) :
    (Mor.id (X := X) ×ₘ Mor.id (X := Y)) ≅ Mor.id :=
  Protop.Proof.pairCong (Protop.Proof.leftId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫ pairEta

def prodMapComp {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Ob}
    (f₁ : Y₁ ⟶ Z₁) (g₁ : X₁ ⟶ Y₁) (f₂ : Y₂ ⟶ Z₂) (g₂ : X₂ ⟶ Y₂) :
    ((f₁ ∘ g₁) ×ₘ (f₂ ∘ g₂)) ≅ ((f₁ ×ₘ f₂) ∘ (g₁ ×ₘ g₂)) :=
  Protop.Proof.sym
    (Protop.Proof.pairComp (f₁ ∘ Mor.fst) (f₂ ∘ Mor.snd) (g₁ ×ₘ g₂) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass f₁ Mor.fst (g₁ ×ₘ g₂) ⟫ compCongR f₁ (fstProdMap g₁ g₂) ⟫
        Protop.Proof.sym (Protop.Proof.ass f₁ g₁ Mor.fst))
       (Protop.Proof.ass f₂ Mor.snd (g₁ ×ₘ g₂) ⟫ compCongR f₂ (sndProdMap g₁ g₂) ⟫
        Protop.Proof.sym (Protop.Proof.ass f₂ g₂ Mor.snd)))

def swapPair {Z X Y : Ob} (u : Z ⟶ X) (v : Z ⟶ Y) :
    (swap ∘ Mor.pair u v) ≅ Mor.pair v u :=
  Protop.Proof.pairComp Mor.snd Mor.fst (Mor.pair u v) ⟫
  Protop.Proof.pairCong (Protop.Proof.pair2 u v) (Protop.Proof.pair1 u v)

def swapSwap {X Y : Ob} :
    (swap (X := Y) (Y := X) ∘ swap (X := X) (Y := Y)) ≅ Mor.id :=
  swapPair Mor.snd Mor.fst ⟫ pairEta

def curryUncurry {X Y Z : Ob} (g : Z ⟶ (Y ^ₜ X)) :
    g ≅ Mor.curry (Mor.uncurry g) :=
  Protop.Proof.curryUnique (Mor.uncurry g) g (p := Protop.Proof.refl _)

def uncurryCurry {X Y Z : Ob} (f : (Z ×ₜ X) ⟶ Y) :
    Mor.uncurry (Mor.curry f) ≅ f :=
  Protop.Proof.curryEval f

def curryExt {X Y Z : Ob} {g₁ g₂ : Z ⟶ (Y ^ₜ X)}
    (p : Mor.uncurry g₁ ≅ Mor.uncurry g₂) : g₁ ≅ g₂ :=
  Protop.Proof.curryUnique (Mor.uncurry g₂) g₁ (p := p) ⟫
  Protop.Proof.sym (curryUncurry g₂)

def curryCong {X Y Z : Ob} {f₁ f₂ : (Z ×ₜ X) ⟶ Y}
    (p : f₁ ≅ f₂) : Mor.curry f₁ ≅ Mor.curry f₂ :=
  Protop.Proof.curryUnique f₂ (Mor.curry f₁) (p := Protop.Proof.curryEval f₁ ⟫ p)

def curryComp {W Z X Y : Ob} (f : (Z ×ₜ X) ⟶ Y) (σ : W ⟶ Z) :
    (Mor.curry f ∘ σ) ≅ Mor.curry (f ∘ (σ ×ₘ Mor.id)) :=
  let eqBody :
      (Mor.eval ∘ Mor.pair ((Mor.curry f ∘ σ) ∘ Mor.fst) Mor.snd) ≅
        (f ∘ (σ ×ₘ Mor.id)) :=
    compCongR Mor.eval
      (Protop.Proof.pairCong (Protop.Proof.ass (Mor.curry f) σ Mor.fst) (Protop.Proof.refl Mor.snd)) ⟫
    Protop.Proof.betaExp f (σ ∘ Mor.fst) Mor.snd ⟫
    compCongR f
      (Protop.Proof.pairCong (Protop.Proof.refl (σ ∘ Mor.fst)) (Protop.Proof.sym (Protop.Proof.leftId Mor.snd)))
  Protop.Proof.curryUnique (f ∘ (σ ×ₘ Mor.id)) (Mor.curry f ∘ σ) (p := eqBody)

def monoComp {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    (mf : Mor.pi1 f f ≅ Mor.pi2 f f) (mg : Mor.pi1 g g ≅ Mor.pi2 g g) :
    Mor.pi1 (f ∘ g) (f ∘ g) ≅ Mor.pi2 (f ∘ g) (f ∘ g) :=
  let p₁ := Mor.pi1 (f ∘ g) (f ∘ g)
  let p₂ := Mor.pi2 (f ∘ g) (f ∘ g)
  let hg : (f ∘ (g ∘ p₁)) ≅ (f ∘ (g ∘ p₂)) :=
    Protop.Proof.sym (Protop.Proof.ass f g p₁) ⟫
    Protop.Proof.pi1Pi2 (f ∘ g) (f ∘ g) ⟫
    Protop.Proof.ass f g p₂
  Protop.Proof.toMonic mg (Protop.Proof.toMonic mf hg)

def monoCancelLeft {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    (mfg : Mor.pi1 (f ∘ g) (f ∘ g) ≅ Mor.pi2 (f ∘ g) (f ∘ g)) :
    Mor.pi1 g g ≅ Mor.pi2 g g :=
  let p₁ := Mor.pi1 g g
  let p₂ := Mor.pi2 g g
  let hfg : ((f ∘ g) ∘ p₁) ≅ ((f ∘ g) ∘ p₂) :=
    Protop.Proof.ass f g p₁ ⟫
    compCongR f (Protop.Proof.pi1Pi2 g g) ⟫
    Protop.Proof.sym (Protop.Proof.ass f g p₂)
  Protop.Proof.toMonic mfg hfg

end Proof

-- ============================================================
-- 2. Predicates, Comprehension Subobjects, Validity, Entailment
-- ============================================================

abbrev Pred (Γ : Ob) : Type := Γ ⟶ Ob.omega

def Comp {Γ : Ob} (φ : Pred Γ) : Ob :=
  Ob.fib φ Mor.true

def compInc {Γ : Ob} (φ : Pred Γ) : Comp φ ⟶ Γ :=
  Mor.pi1 φ Mor.true

def compIncMono {Γ : Ob} (φ : Pred Γ) :
    Mor.pi1 (compInc φ) (compInc φ) ≅ Mor.pi2 (compInc φ) (compInc φ) :=
  Protop.Proof.fibUnique
    (Protop.Proof.pi1Pi2 (compInc φ) (compInc φ))
    (Protop.Proof.term _ _)

abbrev Valid {Γ : Ob} (φ : Pred Γ) : Type :=
  φ ≅ (Mor.true ∘ Mor.bang Γ)

def compLift {Δ Γ : Ob} (φ : Pred Γ) (u : Δ ⟶ Γ) (h : Valid (φ ∘ u)) : Δ ⟶ Comp φ :=
  Mor.fib φ Mor.true u (Mor.bang Δ) h

def compLiftComm {Δ Γ : Ob} (φ : Pred Γ) (u : Δ ⟶ Γ) (h : Valid (φ ∘ u)) :
    (compInc φ ∘ compLift φ u h) ≅ u :=
  Protop.Proof.fib1 φ Mor.true u (Mor.bang Δ) h

def compLiftUnique {Δ Γ : Ob} (φ : Pred Γ) {a b : Δ ⟶ Comp φ}
    (p : (compInc φ ∘ a) ≅ (compInc φ ∘ b)) : a ≅ b :=
  Protop.Proof.toMonic (compIncMono φ) p

abbrev Entails {Γ : Ob} (φ ψ : Pred Γ) : Type :=
  Valid (ψ ∘ compInc φ)

scoped infix:15 " ⊢ₜ " => Entails

def entailsRefl {Γ : Ob} (φ : Pred Γ) : φ ⊢ₜ φ :=
  Protop.Proof.pi1Pi2 φ Mor.true ⟫
  Proof.compCongR Mor.true (Protop.Proof.term _ _)

def compIncValid {Γ : Ob} (φ : Pred Γ) : Valid (φ ∘ compInc φ) :=
  entailsRefl φ

def entailsTrans {Γ : Ob} {φ ψ θ : Pred Γ}
    (h₁ : φ ⊢ₜ ψ) (h₂ : ψ ⊢ₜ θ) : φ ⊢ₜ θ :=
  let u := compLift ψ (compInc φ) h₁
  Proof.compCongR θ (Protop.Proof.sym (compLiftComm ψ (compInc φ) h₁)) ⟫
  Protop.Proof.sym (Protop.Proof.ass θ (compInc ψ) u) ⟫
  Proof.compCongL h₂ u ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp ψ)) u ⟫
  Proof.compCongR Mor.true (Proof.bangComp u)

def entailsAntisym {Γ : Ob} {φ ψ : Pred Γ}
    (h₁ : φ ⊢ₜ ψ) (h₂ : ψ ⊢ₜ φ) : φ ≅ ψ :=
  Protop.Proof.chiUnique
    (compLift ψ (compInc φ) h₁)
    (compLift φ (compInc ψ) h₂)
    (compLiftComm ψ (compInc φ) h₁)
    (compLiftComm φ (compInc ψ) h₂)

def validSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) {φ : Pred Γ} (h : Valid φ) :
    Valid (φ ∘ σ) :=
  Proof.compCongL h σ ⟫
  Protop.Proof.ass Mor.true (Mor.bang Γ) σ ⟫
  Proof.compCongR Mor.true (Proof.bangComp σ)

def validCong {Γ : Ob} {φ₁ φ₂ : Pred Γ} (eq : φ₁ ≅ φ₂) (h : Valid φ₁) :
    Valid φ₂ :=
  Protop.Proof.sym eq ⟫ h

def entailsSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) {φ ψ : Pred Γ} (h : φ ⊢ₜ ψ) :
    (φ ∘ σ) ⊢ₜ (ψ ∘ σ) :=
  let pφ : Valid (φ ∘ (σ ∘ compInc (φ ∘ σ))) :=
    Protop.Proof.sym (Protop.Proof.ass φ σ (compInc (φ ∘ σ))) ⟫
    entailsRefl (φ ∘ σ)
  let u := compLift φ (σ ∘ compInc (φ ∘ σ)) pφ
  Protop.Proof.ass ψ σ (compInc (φ ∘ σ)) ⟫
  Proof.compCongR ψ (Protop.Proof.sym (compLiftComm φ (σ ∘ compInc (φ ∘ σ)) pφ)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ψ (compInc φ) u) ⟫
  Proof.compCongL h u ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp φ)) u ⟫
  Proof.compCongR Mor.true (Proof.bangComp u)

def entailsCong {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    (eφ : φ₁ ≅ φ₂) (eψ : ψ₁ ≅ ψ₂) (h : φ₁ ⊢ₜ ψ₁) : φ₂ ⊢ₜ ψ₂ :=
  let u := compLift φ₁ (compInc φ₂) (Proof.compCongL eφ (compInc φ₂) ⟫ entailsRefl φ₂)
  Proof.compCongL (Protop.Proof.sym eψ) (compInc φ₂) ⟫
  Proof.compCongR ψ₁ (Protop.Proof.sym (compLiftComm φ₁ (compInc φ₂) _)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ψ₁ (compInc φ₁) u) ⟫
  Proof.compCongL h u ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp φ₁)) u ⟫
  Proof.compCongR Mor.true (Proof.bangComp u)

def validOfEntails {Γ : Ob} {φ ψ : Pred Γ} (hφ : Valid φ) (h : φ ⊢ₜ ψ) :
    Valid ψ :=
  let sec := compLift φ Mor.id (Protop.Proof.rightId φ ⟫ hφ)
  Protop.Proof.sym (Protop.Proof.rightId ψ) ⟫
  Proof.compCongR ψ (Protop.Proof.sym (compLiftComm φ Mor.id _)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ψ (compInc φ) sec) ⟫
  Proof.compCongL h sec ⟫
  Protop.Proof.ass Mor.true (Mor.bang (Comp φ)) sec ⟫
  Proof.compCongR Mor.true (Proof.bangComp sec)

def entailsOfValid {Γ : Ob} (φ : Pred Γ) {ψ : Pred Γ} (hψ : Valid ψ) :
    φ ⊢ₜ ψ :=
  validSubst (compInc φ) hψ

theorem prodMap_isPure {X₁ X₂ Y₁ Y₂ : Ob} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (prodMap f g).isPure = Bool.true := by prove_pure

theorem swap_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (swap (X := X) (Y := Y)).isPure = Bool.true := by prove_pure

theorem diag_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (diag X).isPure = Bool.true := by prove_pure

theorem Proof.compCongL_isPure {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {p : f₁ ≅ f₂} {g : X ⟶ Y}
    (hp : p.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (Proof.compCongL p g).isPure = Bool.true := by prove_pure

theorem Proof.compCongR_isPure {X Y Z : Ob} {f : Y ⟶ Z} {g₁ g₂ : X ⟶ Y} {p : g₁ ≅ g₂}
    (hf : f.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (Proof.compCongR f p).isPure = Bool.true := by prove_pure

theorem Proof.bangComp_isPure {X Y : Ob} {f : X ⟶ Y} (hf : f.isPure = Bool.true) :
    (Proof.bangComp f).isPure = Bool.true := by prove_pure

theorem Proof.pairEta_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (Proof.pairEta (X := X) (Y := Y)).isPure = Bool.true := by prove_pure

theorem Proof.fstProdMap_isPure {X₁ X₂ Y₁ Y₂ : Ob} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (Proof.fstProdMap f g).isPure = Bool.true := by prove_pure

theorem Proof.sndProdMap_isPure {X₁ X₂ Y₁ Y₂ : Ob} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (Proof.sndProdMap f g).isPure = Bool.true := by prove_pure

theorem Proof.prodMapPair_isPure {Z X₁ X₂ Y₁ Y₂ : Ob}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {u : Z ⟶ X₁} {v : Z ⟶ X₂}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true)
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) :
    (Proof.prodMapPair f g u v).isPure = Bool.true := by prove_pure

theorem Proof.prodMapId_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (Proof.prodMapId X Y).isPure = Bool.true := by prove_pure

theorem Proof.prodMapComp_isPure {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Ob}
    {f₁ : Y₁ ⟶ Z₁} {g₁ : X₁ ⟶ Y₁} {f₂ : Y₂ ⟶ Z₂} {g₂ : X₂ ⟶ Y₂}
    (hf₁ : f₁.isPure = Bool.true) (hg₁ : g₁.isPure = Bool.true)
    (hf₂ : f₂.isPure = Bool.true) (hg₂ : g₂.isPure = Bool.true) :
    (Proof.prodMapComp f₁ g₁ f₂ g₂).isPure = Bool.true := by prove_pure

theorem Proof.swapPair_isPure {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) :
    (Proof.swapPair u v).isPure = Bool.true := by prove_pure

theorem Proof.swapSwap_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (Proof.swapSwap (X := X) (Y := Y)).isPure = Bool.true := by prove_pure

theorem Proof.curryUncurry_isPure {X Y Z : Ob} {g : Z ⟶ (Y ^ₜ X)}
    (hg : g.isPure = Bool.true) :
    (Proof.curryUncurry g).isPure = Bool.true := by prove_pure

theorem Proof.uncurryCurry_isPure {X Y Z : Ob} {f : (Z ×ₜ X) ⟶ Y}
    (hf : f.isPure = Bool.true) :
    (Proof.uncurryCurry f).isPure = Bool.true := by prove_pure

theorem Proof.curryExt_isPure {X Y Z : Ob} {g₁ g₂ : Z ⟶ (Y ^ₜ X)}
    {p : Mor.uncurry g₁ ≅ Mor.uncurry g₂} (hp : p.isPure = Bool.true) :
    (Proof.curryExt p).isPure = Bool.true := by prove_pure

theorem Proof.curryCong_isPure {X Y Z : Ob} {f₁ f₂ : (Z ×ₜ X) ⟶ Y}
    {p : f₁ ≅ f₂} (hp : p.isPure = Bool.true) :
    (Proof.curryCong p).isPure = Bool.true := by prove_pure

theorem Proof.curryComp_isPure {W Z X Y : Ob} {f : (Z ×ₜ X) ⟶ Y} {σ : W ⟶ Z}
    (hf : f.isPure = Bool.true) (hσ : σ.isPure = Bool.true) :
    (Proof.curryComp f σ).isPure = Bool.true := by prove_pure

theorem Proof.monoComp_isPure {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    {mf : Mor.pi1 f f ≅ Mor.pi2 f f} {mg : Mor.pi1 g g ≅ Mor.pi2 g g}
    (hmf : mf.isPure = Bool.true) (hmg : mg.isPure = Bool.true) :
    (Proof.monoComp mf mg).isPure = Bool.true := by prove_pure

theorem Proof.monoCancelLeft_isPure {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    {mfg : Mor.pi1 (f ∘ g) (f ∘ g) ≅ Mor.pi2 (f ∘ g) (f ∘ g)}
    (hmfg : mfg.isPure = Bool.true) :
    (Proof.monoCancelLeft mfg).isPure = Bool.true := by prove_pure

theorem Comp_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (Comp φ).isPure = Bool.true := by prove_pure

theorem compInc_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (compInc φ).isPure = Bool.true := by prove_pure

theorem compIncMono_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (compIncMono φ).isPure = Bool.true := by prove_pure

theorem compLift_isPure {Δ Γ : Ob} {φ : Pred Γ} {u : Δ ⟶ Γ} {h : Valid (φ ∘ u)}
    (hφ : φ.isPure = Bool.true) (hu : u.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (compLift φ u h).isPure = Bool.true := by prove_pure

theorem compLiftComm_isPure {Δ Γ : Ob} {φ : Pred Γ} {u : Δ ⟶ Γ} {h : Valid (φ ∘ u)}
    (hφ : φ.isPure = Bool.true) (hu : u.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (compLiftComm φ u h).isPure = Bool.true := by prove_pure

theorem compLiftUnique_isPure {Δ Γ : Ob} {φ : Pred Γ} {a b : Δ ⟶ Comp φ}
    {p : (compInc φ ∘ a) ≅ (compInc φ ∘ b)}
    (hφ : φ.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (compLiftUnique φ p).isPure = Bool.true := by prove_pure

theorem entailsRefl_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (entailsRefl φ).isPure = Bool.true := by prove_pure

theorem compIncValid_isPure {Γ : Ob} {φ : Pred Γ} (hφ : φ.isPure = Bool.true) :
    (compIncValid φ).isPure = Bool.true := by prove_pure

theorem entailsTrans_isPure {Γ : Ob} {φ ψ θ : Pred Γ}
    {h₁ : φ ⊢ₜ ψ} {h₂ : ψ ⊢ₜ θ}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (entailsTrans h₁ h₂).isPure = Bool.true := by prove_pure

theorem entailsAntisym_isPure {Γ : Ob} {φ ψ : Pred Γ}
    {h₁ : φ ⊢ₜ ψ} {h₂ : ψ ⊢ₜ φ}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (entailsAntisym h₁ h₂).isPure = Bool.true := by prove_pure

theorem validSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ : Pred Γ} {h : Valid φ}
    (hσ : σ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (validSubst σ h).isPure = Bool.true := by prove_pure

theorem validCong_isPure {Γ : Ob} {φ₁ φ₂ : Pred Γ} {eq : φ₁ ≅ φ₂} {h : Valid φ₁}
    (heq : eq.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (validCong eq h).isPure = Bool.true := by prove_pure

theorem entailsSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {φ ψ : Pred Γ} {h : φ ⊢ₜ ψ}
    (hσ : σ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (entailsSubst σ h).isPure = Bool.true := by prove_pure

theorem entailsCong_isPure {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    {eφ : φ₁ ≅ φ₂} {eψ : ψ₁ ≅ ψ₂} {h : φ₁ ⊢ₜ ψ₁}
    (heφ : eφ.isPure = Bool.true) (heψ : eψ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (entailsCong eφ eψ h).isPure = Bool.true := by prove_pure

theorem validOfEntails_isPure {Γ : Ob} {φ ψ : Pred Γ} {hφ : Valid φ} {h : φ ⊢ₜ ψ}
    (hhφ : hφ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (validOfEntails hφ h).isPure = Bool.true := by prove_pure

theorem entailsOfValid_isPure {Γ : Ob} {φ ψ : Pred Γ} {hψ : Valid ψ}
    (hφ : φ.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (entailsOfValid φ hψ).isPure = Bool.true := by prove_pure

-- ============================================================
-- O(1) Extensional-Equality Lemmas
-- ============================================================

theorem Proof.compCongL_extEq {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z}
    (p : f₁ ≅ f₂) (g : X ⟶ Y)
    (hZ : Z.kind.isDiscrete = false) (hp : p.extEq = false) :
    (Proof.compCongL p g).extEq = false :=
  Protop.Proof.cong_extEq_of_left p (Protop.Proof.refl g) hZ hp

theorem Proof.compCongR_extEq {X Y Z : Ob} (f : Y ⟶ Z) {g₁ g₂ : X ⟶ Y}
    (p : g₁ ≅ g₂)
    (hZ : Z.kind.isDiscrete = false) (hp : p.extEq = false) :
    (Proof.compCongR f p).extEq = false :=
  Protop.Proof.cong_extEq_of_right (Protop.Proof.refl f) p hZ hp

theorem compIncMono_extEq {Γ : Ob} (φ : Pred Γ) :
    (compIncMono φ).extEq = false :=
  Protop.Proof.fibUnique_extEq_of_not_top _ _ rfl

theorem Proof.toMonic_extEq {X Y T : Ob} {f : X ⟶ Y}
    (m : Mor.pi1 f f ≅ Mor.pi2 f f) {i j : T ⟶ X} (p : (f ∘ i) ≅ (f ∘ j))
    (hX : X.kind.isDiscrete = false) (hm : m.extEq = false) :
    (Proof.toMonic m p).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ hX
    (Protop.Proof.trans_extEq_of_left _ _ hX
      (Protop.Proof.cong_extEq_of_left m _ hX hm))

theorem Proof.monoComp_extEq {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    (mf : Mor.pi1 f f ≅ Mor.pi2 f f) (mg : Mor.pi1 g g ≅ Mor.pi2 g g)
    (hX : X.kind.isDiscrete = false) (hmg : mg.extEq = false) :
    (Proof.monoComp mf mg).extEq = false :=
  Proof.toMonic_extEq mg _ hX hmg

theorem entailsAntisym_extEq {Γ : Ob} {φ ψ : Pred Γ}
    (h₁ : φ ⊢ₜ ψ) (h₂ : ψ ⊢ₜ φ) :
    (entailsAntisym h₁ h₂).extEq = false :=
  Protop.Proof.chiUnique_extEq _ _ _ _

theorem validCong_extEq_of_eq {Γ : Ob} {φ₁ φ₂ : Pred Γ}
    (eq : φ₁ ≅ φ₂) (h : Valid φ₁) (heq : eq.extEq = false) :
    (validCong eq h).extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ rfl (Protop.Proof.sym_extEq eq rfl heq)

theorem validCong_extEq_of_h {Γ : Ob} {φ₁ φ₂ : Pred Γ}
    (eq : φ₁ ≅ φ₂) (h : Valid φ₁) (hh : h.extEq = false) :
    (validCong eq h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl hh

theorem validSubst_extEq {Δ Γ : Ob} (σ : Δ ⟶ Γ) {φ : Pred Γ}
    (h : Valid φ) (hh : h.extEq = false) :
    (validSubst σ h).extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq h σ rfl hh)

theorem validOfEntails_extEq_of_h {Γ : Ob} {φ ψ : Pred Γ}
    (hφ : Valid φ) (h : φ ⊢ₜ ψ) (hh : h.extEq = false) :
    (validOfEntails hφ h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl
          (Proof.compCongL_extEq h _ rfl hh))))

theorem entailsTrans_extEq_of_h2 {Γ : Ob} {φ ψ θ : Pred Γ}
    (h₁ : φ ⊢ₜ ψ) (h₂ : ψ ⊢ₜ θ) (hh₂ : h₂.extEq = false) :
    (entailsTrans h₁ h₂).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl
        (Proof.compCongL_extEq h₂ _ rfl hh₂)))

theorem entailsCong_extEq_of_h {Γ : Ob} {φ₁ φ₂ ψ₁ ψ₂ : Pred Γ}
    (eφ : φ₁ ≅ φ₂) (eψ : ψ₁ ≅ ψ₂) (h : φ₁ ⊢ₜ ψ₁) (hh : h.extEq = false) :
    (entailsCong eφ eψ h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl
          (Proof.compCongL_extEq h _ rfl hh))))

theorem entailsSubst_extEq {Δ Γ : Ob} (σ : Δ ⟶ Γ) {φ ψ : Pred Γ}
    (h : φ ⊢ₜ ψ) (hh : h.extEq = false) :
    (entailsSubst σ h).extEq = false :=
  Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl
          (Proof.compCongL_extEq h _ rfl hh))))

theorem entailsOfValid_extEq {Γ : Ob} (φ : Pred Γ) {ψ : Pred Γ}
    (hψ : Valid ψ) (hhψ : hψ.extEq = false) :
    (entailsOfValid φ hψ).extEq = false :=
  validSubst_extEq (compInc φ) hψ hhψ

end Protop.Internal
