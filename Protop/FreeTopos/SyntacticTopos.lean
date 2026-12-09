import Protop.Pure.Core
import Protop.Purity
import Protop.FreeTopos.Category

set_option relaxedAutoImplicit false

/-!
Formalization of Protop's pure syntactic category (`pureCat : Category.{0, 0}`)
as an elementary topos with a natural numbers object (`pureToposWithNNO`).

Objects are `PureOb` (objects `X : Ob` with `X.isPure = true`) and morphisms are
`PureHom X.1 Y.1` (pure morphisms modulo pure syntactic equality proofs).
All universal properties hold for arbitrary categorical monomorphisms/products/cones
without introducing semantic axioms or importing `Freyd`/`Eff`/`AC`.
-/

namespace Protop.FreeTopos

open Protop
open Protop.Canonicity
open scoped Protop

-- ============================================================
-- 1. Raw extensionality for syntactic objects and pure homs
-- ============================================================

theorem thunk_eq {α : Type _} {t₁ t₂ : Thunk α} (h : t₁.get = t₂.get) : t₁ = t₂ := by
  cases t₁ with
  | mk f₁ =>
    cases t₂ with
    | mk f₂ =>
      have hf : f₁ = f₂ := funext fun _ => h
      subst hf
      rfl

theorem Ob.ext_raw {X Y : Ob} (h : X.raw = Y.raw) : X = Y := by
  have hRawT : X.rawT = Y.rawT := thunk_eq h
  cases X with
  | mk rawT₁ wf₁ kind₁ hKind₁ perOpsT₁ hPerOps₁ isProdT₁ hIsProd₁ isCompEqOpT₁ hIsCompEqOp₁ natShapeT₁ hNatShape₁ =>
    cases Y with
    | mk rawT₂ wf₂ kind₂ hKind₂ perOpsT₂ hPerOps₂ isProdT₂ hIsProd₂ isCompEqOpT₂ hIsCompEqOp₂ natShapeT₂ hNatShape₂ =>
      dsimp only [Ob.raw] at hRawT
      subst hRawT
      have hk : kind₁ = kind₂ := hKind₁.trans hKind₂.symm
      have hp : perOpsT₁ = perOpsT₂ := thunk_eq (hPerOps₁.trans hPerOps₂.symm)
      have hip : isProdT₁ = isProdT₂ := thunk_eq (hIsProd₁.trans hIsProd₂.symm)
      have hic : isCompEqOpT₁ = isCompEqOpT₂ := thunk_eq (hIsCompEqOp₁.trans hIsCompEqOp₂.symm)
      have hns : natShapeT₁ = natShapeT₂ := thunk_eq (hNatShape₁.trans hNatShape₂.symm)
      subst hk
      subst hp
      subst hip
      subst hic
      subst hns
      rfl

theorem PureOb.ext_raw {X Y : PureOb} (h : X.1.raw = Y.1.raw) : X = Y :=
  Subtype.ext (Ob.ext_raw h)

theorem pureHom_eq_of_raw_eq {X Y : PureOb} {f g : PureMor X.1 Y.1}
    (h : f.1.raw = g.1.raw) :
    Quotient.mk (pureMorSetoid X.1 Y.1) f = Quotient.mk (pureMorSetoid X.1 Y.1) g := by
  apply Quotient.sound
  have hWf : WfProof (.refl X.1.raw Y.1.raw f.1.raw) X.1.raw Y.1.raw f.1.raw g.1.raw := by
    simpa [h] using WfProof.refl f.1.wf
  refine ⟨Proof.ofRaw (.refl X.1.raw Y.1.raw f.1.raw) hWf, ?_⟩
  have hx : X.1.raw.isPure = true := X.2
  have hy : Y.1.raw.isPure = true := Y.2
  have hf : f.1.raw.isPure = true := f.2
  change (RawProof.refl X.1.raw Y.1.raw f.1.raw).isPure = true
  simp [RawProof.isPure, hx, hy, hf]

-- ============================================================
-- 2. The pure syntactic category `pureCat`
-- ============================================================

def pureId (X : PureOb) : PureHom X.1 X.1 :=
  Quotient.mk (pureMorSetoid X.1 X.1) ⟨Mor.id, Mor.id_isPure X.2⟩

def pureComp {X Y Z : PureOb} (f : PureHom Y.1 Z.1) (g : PureHom X.1 Y.1) :
    PureHom X.1 Z.1 :=
  Quotient.liftOn₂ f g
    (fun f₀ g₀ => Quotient.mk (pureMorSetoid X.1 Z.1)
      ⟨f₀.1 ∘ g₀.1, Mor.comp_isPure f₀.2 g₀.2⟩)
    (fun f₁ g₁ f₂ g₂ hf hg => by
      rcases hf with ⟨pf, hpf⟩
      rcases hg with ⟨pg, hpg⟩
      apply Quotient.sound
      exact ⟨Proof.cong pf pg, Proof.cong_isPure hpf hpg⟩)

@[simp] theorem pureComp_mk {X Y Z : PureOb} (f : PureMor Y.1 Z.1) (g : PureMor X.1 Y.1) :
    pureComp (Quotient.mk (pureMorSetoid Y.1 Z.1) f) (Quotient.mk (pureMorSetoid X.1 Y.1) g) =
      Quotient.mk (pureMorSetoid X.1 Z.1) ⟨f.1 ∘ g.1, Mor.comp_isPure f.2 g.2⟩ :=
  rfl

theorem pureEq_sound {X Y : PureOb} {f g : PureMor X.1 Y.1}
    (p : f.1 ≅ g.1) (hp : p.isPure = true) :
    Quotient.mk (pureMorSetoid X.1 Y.1) f = Quotient.mk (pureMorSetoid X.1 Y.1) g :=
  Quotient.sound ⟨p, hp⟩

def pureCat : Category.{0, 0} where
  Obj := PureOb
  Hom X Y := PureHom X.1 Y.1
  id := pureId
  comp := pureComp
  id_comp := fun {X Y} f => by
    refine Quotient.inductionOn f fun f₀ => ?_
    exact pureEq_sound (Proof.leftId f₀.1) (Proof.leftId_isPure f₀.2)
  comp_id := fun {X Y} f => by
    refine Quotient.inductionOn f fun f₀ => ?_
    exact pureEq_sound (Proof.rightId f₀.1) (Proof.rightId_isPure f₀.2)
  assoc := fun {W X Y Z} f g h => by
    refine Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ => ?_
    exact pureEq_sound (Proof.ass f₀.1 g₀.1 h₀.1) (Proof.ass_isPure f₀.2 g₀.2 h₀.2)

-- ============================================================
-- 3. Canonical pure syntactic objects & morphisms
-- ============================================================

def topPure : PureOb := ⟨Ob.top, Ob.top_isPure⟩
def omegaPure : PureOb := ⟨Ob.omega, Ob.omega_isPure⟩
def natPure : PureOb := ⟨Ob.nat, Ob.nat_isPure⟩

def prodPure (X Y : PureOb) : PureOb :=
  ⟨X.1 ×ₜ Y.1, Ob.prod_isPure X.2 Y.2⟩

def expPure (Y X : PureOb) : PureOb :=
  ⟨Y.1 ^ₜ X.1, Ob.exp_isPure Y.2 X.2⟩

def fibPure {X Y S : PureOb} (f : PureMor X.1 S.1) (g : PureMor Y.1 S.1) : PureOb :=
  ⟨Ob.fib f.1 g.1, Ob.fib_isPure f.2 g.2⟩

def bangPure (X : PureOb) : pureCat.Hom X topPure :=
  Quotient.mk _ ⟨Mor.bang X.1, Mor.bang_isPure X.2⟩

def fstPure {X Y : PureOb} : pureCat.Hom (prodPure X Y) X :=
  Quotient.mk _ ⟨Mor.fst, Mor.fst_isPure X.2 Y.2⟩

def sndPure {X Y : PureOb} : pureCat.Hom (prodPure X Y) Y :=
  Quotient.mk _ ⟨Mor.snd, Mor.snd_isPure X.2 Y.2⟩

def pairPure {Z X Y : PureOb} (u : PureMor Z.1 X.1) (v : PureMor Z.1 Y.1) :
    pureCat.Hom Z (prodPure X Y) :=
  Quotient.mk _ ⟨Mor.pair u.1 v.1, Mor.pair_isPure u.2 v.2⟩

def pi1Pure {X Y S : PureOb} (f : PureMor X.1 S.1) (g : PureMor Y.1 S.1) :
    pureCat.Hom (fibPure f g) X :=
  Quotient.mk _ ⟨Mor.pi1 f.1 g.1, Mor.pi1_isPure f.2 g.2⟩

def pi2Pure {X Y S : PureOb} (f : PureMor X.1 S.1) (g : PureMor Y.1 S.1) :
    pureCat.Hom (fibPure f g) Y :=
  Quotient.mk _ ⟨Mor.pi2 f.1 g.1, Mor.pi2_isPure f.2 g.2⟩

def evalPure {X Y : PureOb} : pureCat.Hom (prodPure (expPure Y X) X) Y :=
  Quotient.mk _ ⟨Mor.eval, Mor.eval_isPure X.2 Y.2⟩

def truePure : pureCat.Hom topPure omegaPure :=
  Quotient.mk _ ⟨Mor.true, Mor.true_isPure⟩

def zeroPure : pureCat.Hom topPure natPure :=
  Quotient.mk _ ⟨Mor.zero, Mor.zero_isPure⟩

def sucPure : pureCat.Hom natPure natPure :=
  Quotient.mk _ ⟨Mor.suc, Mor.suc_isPure⟩

-- ============================================================
-- 4. Universal properties in `pureCat`
-- ============================================================

theorem terminal_isTerminal : IsTerminal pureCat topPure := by
  intro X
  refine ⟨bangPure X, ?_⟩
  intro t'
  refine Quotient.inductionOn t' fun t₀ => ?_
  exact pureEq_sound (Proof.term t₀.1 (Mor.bang X.1))
    (Proof.term_isPure t₀.2 (Mor.bang_isPure X.2))

theorem prod_isProduct (X Y : PureOb) :
    IsProduct (C := pureCat) (fstPure (X := X) (Y := Y)) (sndPure (X := X) (Y := Y)) := by
  intro Z u v
  refine Quotient.inductionOn₂ u v fun u₀ v₀ => ?_
  refine ⟨pairPure u₀ v₀, ⟨?_, ?_⟩, ?_⟩
  · exact pureEq_sound (Proof.pair1 u₀.1 v₀.1) (Proof.pair1_isPure u₀.2 v₀.2)
  · exact pureEq_sound (Proof.pair2 u₀.1 v₀.1) (Proof.pair2_isPure u₀.2 v₀.2)
  · intro h' h1 h2
    refine Quotient.inductionOn h' (fun h₀ h1' h2' => ?_) h1 h2
    rcases Quotient.exact h1' with ⟨p₁, hp₁⟩
    rcases Quotient.exact h2' with ⟨p₂, hp₂⟩
    exact pureEq_sound (Proof.pairUnique (p₁ ⟫ Proof.sym (Proof.pair1 u₀.1 v₀.1))
        (p₂ ⟫ Proof.sym (Proof.pair2 u₀.1 v₀.1)))
      (Proof.pairUnique_isPure h₀.2 (Mor.pair_isPure u₀.2 v₀.2)
        (Proof.trans_isPure hp₁ (Proof.sym_isPure (Proof.pair1_isPure u₀.2 v₀.2)))
        (Proof.trans_isPure hp₂ (Proof.sym_isPure (Proof.pair2_isPure u₀.2 v₀.2))))

theorem pullback_of_rep_isPullback {X Y S : PureOb}
    (f₀ : PureMor X.1 S.1) (g₀ : PureMor Y.1 S.1) :
    IsPullback (C := pureCat)
      (Quotient.mk (pureMorSetoid X.1 S.1) f₀)
      (Quotient.mk (pureMorSetoid Y.1 S.1) g₀)
      (pi1Pure f₀ g₀)
      (pi2Pure f₀ g₀) := by
  refine ⟨pureEq_sound (Proof.pi1Pi2 f₀.1 g₀.1) (Proof.pi1Pi2_isPure f₀.2 g₀.2), ?_⟩
  intro Z u v heq
  refine Quotient.inductionOn₂ u v (fun u₀ v₀ heq' => ?_) heq
  rcases Quotient.exact heq' with ⟨p, hp⟩
  let fibMor : PureMor Z.1 (fibPure f₀ g₀).1 :=
    ⟨Mor.fib f₀.1 g₀.1 u₀.1 v₀.1 p, Mor.fib_isPure f₀.2 g₀.2 u₀.2 v₀.2 hp⟩
  refine ⟨Quotient.mk _ fibMor, ⟨?_, ?_⟩, ?_⟩
  · exact pureEq_sound (Proof.fib1 f₀.1 g₀.1 u₀.1 v₀.1 p)
      (Proof.fib1_isPure f₀.2 g₀.2 u₀.2 v₀.2 hp)
  · exact pureEq_sound (Proof.fib2 f₀.1 g₀.1 u₀.1 v₀.1 p)
      (Proof.fib2_isPure f₀.2 g₀.2 u₀.2 v₀.2 hp)
  · intro h' h1 h2
    refine Quotient.inductionOn h' (fun h₀ h1' h2' => ?_) h1 h2
    rcases Quotient.exact h1' with ⟨p₁, hp₁⟩
    rcases Quotient.exact h2' with ⟨p₂, hp₂⟩
    exact pureEq_sound
      (Proof.fibUnique (p₁ ⟫ Proof.sym (Proof.fib1 f₀.1 g₀.1 u₀.1 v₀.1 p))
        (p₂ ⟫ Proof.sym (Proof.fib2 f₀.1 g₀.1 u₀.1 v₀.1 p)))
      (Proof.fibUnique_isPure f₀.2 g₀.2 h₀.2 fibMor.2
        (Proof.trans_isPure hp₁ (Proof.sym_isPure (Proof.fib1_isPure f₀.2 g₀.2 u₀.2 v₀.2 hp)))
        (Proof.trans_isPure hp₂ (Proof.sym_isPure (Proof.fib2_isPure f₀.2 g₀.2 u₀.2 v₀.2 hp))))

theorem pullbacks_exist {X Y S : PureOb}
    (f : pureCat.Hom X S) (g : pureCat.Hom Y S) :
    ∃ (P : PureOb) (π₁ : pureCat.Hom P X) (π₂ : pureCat.Hom P Y),
      IsPullback (C := pureCat) f g π₁ π₂ := by
  refine Quotient.inductionOn₂ f g fun f₀ g₀ => ?_
  exact ⟨fibPure f₀ g₀, pi1Pure f₀ g₀, pi2Pure f₀ g₀, pullback_of_rep_isPullback f₀ g₀⟩

theorem exp_isExponential (X Y : PureOb) :
    IsExponential (C := pureCat)
      (fstPure (X := expPure Y X) (Y := X))
      (sndPure (X := expPure Y X) (Y := X))
      (evalPure (X := X) (Y := Y)) := by
  refine ⟨prod_isProduct (expPure Y X) X, ?_⟩
  intro Z PX q₁ q₂ hq h
  rcases isProduct_unique_iso (C := pureCat) hq (prod_isProduct Z X) with ⟨e, he1, he2, _⟩
  let hProd : pureCat.Hom (prodPure Z X) Y := pureCat.comp h e.inv
  rcases (Quotient.exists_rep hProd) with ⟨h₀, hh₀⟩
  let g₀ : PureMor Z.1 (expPure Y X).1 := ⟨Mor.curry h₀.1, Mor.curry_isPure h₀.2⟩
  let g : pureCat.Hom Z (expPure Y X) := Quotient.mk _ g₀
  rcases prod_isProduct (expPure Y X) X (pureCat.comp g q₁) q₂ with ⟨gId, ⟨hg1, hg2⟩, _⟩
  have heCompInv : pureCat.comp e.hom e.inv = pureCat.id (prodPure Z X) := e.inv_hom
  have hgIdInv : pureCat.comp gId e.inv =
      Quotient.mk (pureMorSetoid (prodPure Z X).1 (prodPure (expPure Y X) X).1)
        ⟨Mor.pair (g₀.1 ∘ Mor.fst) Mor.snd,
          Mor.pair_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)⟩ := by
    rcases prod_isProduct (expPure Y X) X
      (pureCat.comp g (fstPure (X := Z) (Y := X))) (sndPure (X := Z) (Y := X)) with
      ⟨_, _, pUniq⟩
    have hA : pureCat.comp gId e.inv = _ := pUniq (pureCat.comp gId e.inv)
      (by rw [← pureCat.assoc, hg1, pureCat.assoc, ← he1, pureCat.assoc, e.inv_hom,
        pureCat.comp_id])
      (by rw [← pureCat.assoc, hg2, ← he2, pureCat.assoc, e.inv_hom, pureCat.comp_id])
    have hB : Quotient.mk (pureMorSetoid (prodPure Z X).1 (prodPure (expPure Y X) X).1)
        ⟨Mor.pair (g₀.1 ∘ Mor.fst) Mor.snd,
          Mor.pair_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)⟩ = _ :=
      pUniq _
        (pureEq_sound (Proof.pair1 (g₀.1 ∘ Mor.fst) Mor.snd)
          (Proof.pair1_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)))
        (pureEq_sound (Proof.pair2 (g₀.1 ∘ Mor.fst) Mor.snd)
          (Proof.pair2_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)))
    exact hA.trans hB.symm
  have hEv : pureCat.comp (evalPure (X := X) (Y := Y)) gId = h := by
    have hh₀' : pureCat.comp h e.inv = Quotient.mk (pureMorSetoid (prodPure Z X).1 Y.1) h₀ :=
      hh₀.symm
    have hStep : pureCat.comp (pureCat.comp (evalPure (X := X) (Y := Y)) gId) e.inv =
        pureCat.comp h e.inv := by
      rw [pureCat.assoc, hgIdInv, hh₀']
      exact pureEq_sound (Proof.curryEval h₀.1)
        (Proof.curryEval_isPure h₀.2 (Proof.term_isPure
          (Mor.comp_isPure (Mor.bang_isPure (expPure Y X).2)
            (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z.2 X.2)))
          (Mor.comp_isPure (Mor.bang_isPure X.2) (Mor.snd_isPure Z.2 X.2))))
    calc
      pureCat.comp (evalPure (X := X) (Y := Y)) gId
        = pureCat.comp (pureCat.comp (evalPure (X := X) (Y := Y)) gId) (pureCat.id PX) :=
          (pureCat.comp_id _).symm
      _ = pureCat.comp (pureCat.comp (evalPure (X := X) (Y := Y)) gId)
          (pureCat.comp e.inv e.hom) := by rw [e.hom_inv]
      _ = pureCat.comp (pureCat.comp (pureCat.comp (evalPure (X := X) (Y := Y)) gId) e.inv)
          e.hom := (pureCat.assoc _ _ _).symm
      _ = pureCat.comp (pureCat.comp h e.inv) e.hom := by rw [hStep]
      _ = pureCat.comp h (pureCat.comp e.inv e.hom) := pureCat.assoc _ _ _
      _ = h := by rw [e.hom_inv, pureCat.comp_id]
  refine ⟨g, ⟨gId, hg1, hg2, hEv⟩, ?_⟩
  intro g' gId' h1' h2' hEv'
  refine Quotient.inductionOn g' (fun g'₀ h1'' h2'' hEv'' => ?_) h1' h2' hEv'
  have hgId'Inv : pureCat.comp gId' e.inv =
      Quotient.mk (pureMorSetoid (prodPure Z X).1 (prodPure (expPure Y X) X).1)
        ⟨Mor.pair (g'₀.1 ∘ Mor.fst) Mor.snd,
          Mor.pair_isPure (Mor.comp_isPure g'₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)⟩ := by
    rcases prod_isProduct (expPure Y X) X
      (pureCat.comp (Quotient.mk _ g'₀) (fstPure (X := Z) (Y := X)))
      (sndPure (X := Z) (Y := X)) with ⟨_, _, pUniq⟩
    have hA : pureCat.comp gId' e.inv = _ := pUniq (pureCat.comp gId' e.inv)
      (by rw [← pureCat.assoc, h1'', pureCat.assoc, ← he1, pureCat.assoc, e.inv_hom,
        pureCat.comp_id])
      (by rw [← pureCat.assoc, h2'', ← he2, pureCat.assoc, e.inv_hom, pureCat.comp_id])
    have hB : Quotient.mk (pureMorSetoid (prodPure Z X).1 (prodPure (expPure Y X) X).1)
        ⟨Mor.pair (g'₀.1 ∘ Mor.fst) Mor.snd,
          Mor.pair_isPure (Mor.comp_isPure g'₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)⟩ = _ :=
      pUniq _
        (pureEq_sound (Proof.pair1 (g'₀.1 ∘ Mor.fst) Mor.snd)
          (Proof.pair1_isPure (Mor.comp_isPure g'₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)))
        (pureEq_sound (Proof.pair2 (g'₀.1 ∘ Mor.fst) Mor.snd)
          (Proof.pair2_isPure (Mor.comp_isPure g'₀.2 (Mor.fst_isPure Z.2 X.2))
            (Mor.snd_isPure Z.2 X.2)))
    exact hA.trans hB.symm
  have hUncurryEq : Quotient.mk (pureMorSetoid (prodPure Z X).1 Y.1)
      ⟨Mor.uncurry g'₀.1, Mor.uncurry_isPure g'₀.2⟩ =
      Quotient.mk (pureMorSetoid (prodPure Z X).1 Y.1) h₀ := by
    have h1 : Quotient.mk (pureMorSetoid (prodPure Z X).1 Y.1)
        ⟨Mor.uncurry g'₀.1, Mor.uncurry_isPure g'₀.2⟩ =
        pureCat.comp (evalPure (X := X) (Y := Y)) (pureCat.comp gId' e.inv) := by
      rw [hgId'Inv]
      rfl
    have h2 : pureCat.comp (evalPure (X := X) (Y := Y)) (pureCat.comp gId' e.inv) =
        pureCat.comp (pureCat.comp (evalPure (X := X) (Y := Y)) gId') e.inv :=
      (pureCat.assoc (evalPure (X := X) (Y := Y)) gId' e.inv).symm
    have h3 : pureCat.comp (pureCat.comp (evalPure (X := X) (Y := Y)) gId') e.inv =
        pureCat.comp h e.inv := by
      rw [hEv'']
    exact h1.trans (h2.trans (h3.trans hh₀.symm))
  rcases Quotient.exact hUncurryEq with ⟨pUnc, hpUnc⟩
  have hqPure : (Proof.term (Mor.bang (Y.1 ^ₜ X.1) ∘ (g'₀.1 ∘ Mor.pi1 (Mor.bang Z.1) (Mor.bang X.1)))
      (Mor.bang X.1 ∘ Mor.pi2 (Mor.bang Z.1) (Mor.bang X.1))).isPure = true :=
    Proof.term_isPure
      (Mor.comp_isPure (Mor.bang_isPure (expPure Y X).2)
        (Mor.comp_isPure g'₀.2 (Mor.fst_isPure Z.2 X.2)))
      (Mor.comp_isPure (Mor.bang_isPure X.2) (Mor.snd_isPure Z.2 X.2))
  exact pureEq_sound
    (Proof.curryUnique h₀.1 g'₀.1 (p := pUnc))
    (Proof.curryUnique_isPure h₀.2 g'₀.2 hqPure hpUnc)

theorem nno_isNNO : IsNNO (C := pureCat) zeroPure sucPure := by
  refine ⟨terminal_isTerminal, ?_⟩
  intro X q f
  refine Quotient.inductionOn₂ q f fun q₀ f₀ => ?_
  let u₀ : PureMor natPure.1 X.1 := ⟨Mor.natRec q₀.1 f₀.1, Mor.natRec_isPure q₀.2 f₀.2⟩
  refine ⟨Quotient.mk _ u₀, ⟨?_, ?_⟩, ?_⟩
  · exact pureEq_sound (Proof.recZ q₀.1 f₀.1) (Proof.recZ_isPure q₀.2 f₀.2)
  · exact pureEq_sound (Proof.recS q₀.1 f₀.1) (Proof.recS_isPure q₀.2 f₀.2)
  · intro u' h1 h2
    refine Quotient.inductionOn u' (fun u'₀ h1' h2' => ?_) h1 h2
    rcases Quotient.exact h1' with ⟨pz, hpz⟩
    rcases Quotient.exact h2' with ⟨ps, hps⟩
    exact pureEq_sound (Proof.recUnique q₀.1 f₀.1 u'₀.1 pz ps)
      (Proof.recUnique_isPure q₀.2 f₀.2 u'₀.2 hpz hps)

theorem isMono_iff_rep_kernelPair_eq {X Y : PureOb} (m₀ : PureMor X.1 Y.1) :
    IsMono (C := pureCat) (Quotient.mk (pureMorSetoid X.1 Y.1) m₀) ↔
      ∃ mono : Mor.pi1 m₀.1 m₀.1 ≅ Mor.pi2 m₀.1 m₀.1, mono.isPure = true := by
  have hpb := pullback_of_rep_isPullback m₀ m₀
  have hIff := isMono_iff_kernelPair_eq (C := pureCat) hpb
  constructor
  · intro hm
    exact Quotient.exact (hIff.mp hm)
  · intro hm
    exact hIff.mpr (Quotient.sound hm)

theorem classifier_isSubobjectClassifier :
    IsSubobjectClassifier (C := pureCat) truePure := by
  refine ⟨terminal_isTerminal, ?_⟩
  intro X Y m hm
  rcases Quotient.exists_rep m with ⟨m₀, rfl⟩
  rcases (isMono_iff_rep_kernelPair_eq m₀).mp hm with ⟨mono, hMonoPure⟩
  let chi₀ : PureMor Y.1 Ob.omega := ⟨Mor.chi mono, Mor.chi_isPure m₀.2 hMonoPure⟩
  let chi : pureCat.Hom Y omegaPure := Quotient.mk _ chi₀
  let bangX := bangPure X
  have hTrueReflPure : (Proof.refl Mor.true).isPure = true := by prove_pure
  have hPb : IsPullback (C := pureCat) chi truePure (Quotient.mk _ m₀) bangX := by
    refine ⟨pureEq_sound (Proof.chiComm mono) (Proof.chiComm_isPure m₀.2 hMonoPure), ?_⟩
    intro Z u v heq
    rcases Quotient.exists_rep u with ⟨u₀, rfl⟩
    rcases Quotient.exists_rep v with ⟨v₀, rfl⟩
    rcases Quotient.exact heq with ⟨pEq, hpEq⟩
    let pBang : (Mor.chi mono ∘ u₀.1) ≅ (Mor.true ∘ Mor.bang Z.1) :=
      pEq ⟫ Proof.cong (Proof.refl Mor.true) (Proof.term v₀.1 (Mor.bang Z.1))
    have hpBang : pBang.isPure = true :=
      Proof.trans_isPure hpEq (Proof.cong_isPure hTrueReflPure (Proof.term_isPure v₀.2 (Mor.bang_isPure Z.2)))
    let w₀ : PureMor Z.1 X.1 :=
      ⟨Mor.omegaOf mono u₀.1 pBang, Mor.omegaOf_isPure m₀.2 hMonoPure u₀.2 hpBang⟩
    let w : pureCat.Hom Z X := Quotient.mk _ w₀
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · exact pureEq_sound (Proof.omegaOfComm mono u₀.1 pBang)
        (Proof.omegaOfComm_isPure hMonoPure u₀.2 hpBang)
    · rcases terminal_isTerminal Z with ⟨_, hT⟩
      exact (hT _).trans (hT _).symm
    · intro w' hw1 _
      exact hm (hw1.trans
        (pureEq_sound (Proof.omegaOfComm mono u₀.1 pBang)
          (Proof.omegaOfComm_isPure hMonoPure u₀.2 hpBang)).symm)
  refine ⟨chi, ⟨bangX, hPb⟩, ?_⟩
  intro chi' bang' hPb'
  rcases Quotient.exists_rep chi' with ⟨chi'₀, rfl⟩
  rcases Quotient.exists_rep bang' with ⟨bang'₀, rfl⟩
  rcases Quotient.exact hPb'.1 with ⟨pSq0, hpSq0⟩
  let hBangEq : bang'₀.1 ≅ Mor.bang X.1 := Proof.term bang'₀.1 (Mor.bang X.1)
  have hBangEqPure : hBangEq.isPure = true := Proof.term_isPure bang'₀.2 (Mor.bang_isPure X.2)
  let pSq : (chi'₀.1 ∘ m₀.1) ≅ (Mor.true ∘ Mor.bang X.1) :=
    pSq0 ⟫ Proof.cong (Proof.refl Mor.true) hBangEq
  have hpSq : pSq.isPure = true :=
    Proof.trans_isPure hpSq0 (Proof.cong_isPure hTrueReflPure hBangEqPure)
  let F : PureOb := ⟨Ob.fib chi'₀.1 Mor.true, Ob.fib_isPure chi'₀.2 Mor.true_isPure⟩
  let pi1F : PureMor F.1 Y.1 := ⟨Mor.pi1 chi'₀.1 Mor.true, Mor.pi1_isPure chi'₀.2 Mor.true_isPure⟩
  let pi2F : PureMor F.1 Ob.top := ⟨Mor.pi2 chi'₀.1 Mor.true, Mor.pi2_isPure chi'₀.2 Mor.true_isPure⟩
  have hFComm : pureCat.comp (Quotient.mk _ chi'₀) (Quotient.mk _ pi1F) =
      pureCat.comp truePure (Quotient.mk _ pi2F) :=
    pureEq_sound (Proof.pi1Pi2 chi'₀.1 Mor.true) (Proof.pi1Pi2_isPure chi'₀.2 Mor.true_isPure)
  rcases hPb'.2 (Quotient.mk _ pi1F) (Quotient.mk _ pi2F) hFComm with ⟨vHom, ⟨hv1, _⟩, _⟩
  rcases Quotient.exists_rep vHom with ⟨v₀, hv₀⟩
  rw [← hv₀] at hv1
  rcases Quotient.exact hv1 with ⟨pV, hpV⟩
  let pFProof : ((Mor.chi mono ∘ (m₀.1 ∘ v₀.1)) ≅ (Mor.true ∘ Mor.bang F.1)) :=
    Proof.sym (Proof.ass (Mor.chi mono) m₀.1 v₀.1) ⟫
    Proof.cong (Proof.chiComm mono) (Proof.refl v₀.1) ⟫
    Proof.ass Mor.true (Mor.bang X.1) v₀.1 ⟫
    Proof.cong (Proof.refl Mor.true) (Proof.term (Mor.bang X.1 ∘ v₀.1) (Mor.bang F.1))
  have hpFProofPure : pFProof.isPure = true :=
    Proof.trans_isPure
      (Proof.sym_isPure (Proof.ass_isPure chi₀.2 m₀.2 v₀.2))
      (Proof.trans_isPure
        (Proof.cong_isPure (Proof.chiComm_isPure m₀.2 hMonoPure) (Proof.refl_isPure v₀.2))
        (Proof.trans_isPure
          (Proof.ass_isPure Mor.true_isPure (Mor.bang_isPure X.2) v₀.2)
          (Proof.cong_isPure hTrueReflPure
            (Proof.term_isPure (Mor.comp_isPure (Mor.bang_isPure X.2) v₀.2) (Mor.bang_isPure F.2)))))
  let uPure : PureMor F.1 (Ob.fib (Mor.chi mono) Mor.true) :=
    ⟨Mor.fib (Mor.chi mono) Mor.true (m₀.1 ∘ v₀.1) (Mor.bang F.1) pFProof,
      Mor.fib_isPure chi₀.2 Mor.true_isPure (Mor.comp_isPure m₀.2 v₀.2) (Mor.bang_isPure F.2)
        hpFProofPure⟩
  let huEq : (Mor.pi1 (Mor.chi mono) Mor.true ∘ uPure.1) ≅ Mor.pi1 chi'₀.1 Mor.true :=
    Proof.fib1 (Mor.chi mono) Mor.true (m₀.1 ∘ v₀.1) (Mor.bang F.1) pFProof ⟫ pV
  have huEqPure : huEq.isPure = true :=
    Proof.trans_isPure
      (Proof.fib1_isPure chi₀.2 Mor.true_isPure (Mor.comp_isPure m₀.2 v₀.2) (Mor.bang_isPure F.2)
        hpFProofPure)
      hpV
  let FChi : Ob := Ob.fib (Mor.chi mono) Mor.true
  have hFChiPure : FChi.isPure = true := Ob.fib_isPure chi₀.2 Mor.true_isPure
  let pVChi : (chi'₀.1 ∘ (m₀.1 ∘ Mor.omega mono)) ≅ (Mor.true ∘ Mor.bang FChi) :=
    Proof.sym (Proof.ass chi'₀.1 m₀.1 (Mor.omega mono)) ⟫
    Proof.cong pSq (Proof.refl (Mor.omega mono)) ⟫
    Proof.ass Mor.true (Mor.bang X.1) (Mor.omega mono) ⟫
    Proof.cong (Proof.refl Mor.true) (Proof.term (Mor.bang X.1 ∘ Mor.omega mono) (Mor.bang FChi))
  have hpVChiPure : pVChi.isPure = true :=
    Proof.trans_isPure
      (Proof.sym_isPure (Proof.ass_isPure chi'₀.2 m₀.2 (Mor.omega_isPure m₀.2 hMonoPure)))
      (Proof.trans_isPure
        (Proof.cong_isPure hpSq (Proof.refl_isPure (Mor.omega_isPure m₀.2 hMonoPure)))
        (Proof.trans_isPure
          (Proof.ass_isPure Mor.true_isPure (Mor.bang_isPure X.2) (Mor.omega_isPure m₀.2 hMonoPure))
          (Proof.cong_isPure hTrueReflPure
            (Proof.term_isPure
              (Mor.comp_isPure (Mor.bang_isPure X.2) (Mor.omega_isPure m₀.2 hMonoPure))
              (Mor.bang_isPure hFChiPure)))))
  let vPure : PureMor FChi F.1 :=
    ⟨Mor.fib chi'₀.1 Mor.true (m₀.1 ∘ Mor.omega mono) (Mor.bang FChi) pVChi,
      Mor.fib_isPure chi'₀.2 Mor.true_isPure
        (Mor.comp_isPure m₀.2 (Mor.omega_isPure m₀.2 hMonoPure))
        (Mor.bang_isPure hFChiPure) hpVChiPure⟩
  let hvEq : (Mor.pi1 chi'₀.1 Mor.true ∘ vPure.1) ≅ Mor.pi1 (Mor.chi mono) Mor.true :=
    Proof.fib1 chi'₀.1 Mor.true (m₀.1 ∘ Mor.omega mono) (Mor.bang FChi) pVChi ⟫
    Proof.omegaFactor mono
  have hvEqPure : hvEq.isPure = true :=
    Proof.trans_isPure
      (Proof.fib1_isPure chi'₀.2 Mor.true_isPure
        (Mor.comp_isPure m₀.2 (Mor.omega_isPure m₀.2 hMonoPure))
        (Mor.bang_isPure hFChiPure) hpVChiPure)
      (Proof.omegaFactor_isPure m₀.2 hMonoPure)
  exact pureEq_sound (Proof.chiUnique uPure.1 vPure.1 huEq hvEq)
    (Proof.chiUnique_isPure chi'₀.2 chi₀.2 uPure.2 vPure.2 huEqPure hvEqPure)

theorem pureToposWithNNO : ToposWithNNO pureCat where
  has_terminal := ⟨topPure, terminal_isTerminal⟩
  has_products := fun X Y => ⟨prodPure X Y, fstPure, sndPure, prod_isProduct X Y⟩
  has_pullbacks := fun f g => pullbacks_exist f g
  has_exponentials := fun X Y =>
    ⟨expPure Y X, prodPure (expPure Y X) X, fstPure, sndPure, evalPure, exp_isExponential X Y⟩
  has_classifier := ⟨topPure, omegaPure, truePure, classifier_isSubobjectClassifier⟩
  has_nno := ⟨topPure, natPure, zeroPure, sucPure, nno_isNNO⟩

end Protop.FreeTopos
