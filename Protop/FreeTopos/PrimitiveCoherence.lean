import Protop.Internal.Logic
import Protop.FreeTopos.SyntacticTopos

set_option relaxedAutoImplicit false

/-!
Primitive syntactic coherence (C2) for Protop's pure free elementary topos:

1. Zero-axiom syntactic derivations and purity proofs for parameterized image covers
   (`imageParamMap_cancel`), unique descent (`imDescParam_unique`), and proof-witness
   independence of `imDescParam`, `fib`, `chi`, and `omegaOf`.
2. Zero-axiom equivalence between primitive `Mor.im p` and impredicative image quantification
   `∀ r : Ω, (∀ e : E, p(e) = b ⇒ r) ⇒ r` (`im_eq_impredicative`).
3. Quotient-level lifts over `pureCat` (`imageParamMap_isEpi`, `im_eq_impredicative_hom`).
-/

namespace Protop.FreeTopos

open Protop
open Protop.Internal
open Protop.Canonicity
open scoped Protop Protop.Internal

-- ============================================================
-- 1. Zero-axiom syntactic coherence derivations & purity
-- ============================================================

/-- The comprehension object for the primitive image predicate. -/
abbrev ImageOb {E B : Ob} (p : E ⟶ B) : Ob :=
  Comp (Mor.im p)

/-- The canonical factor from an arrow's domain into its image. -/
def imageLift {E B : Ob} (p : E ⟶ B) : E ⟶ ImageOb p :=
  compLift (Mor.im p) p (Protop.Proof.imIntro p)

/-- The parameterized image-cover map `id_P × imageLift p`. -/
def imageParamMap {P E B : Ob} (p : E ⟶ B) :
    (P ×ₜ E) ⟶ (P ×ₜ ImageOb p) :=
  prodMap (Mor.id (X := P)) (imageLift p)

theorem imageLift_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (imageLift p).isPure = true :=
  compLift_isPure (Mor.im_isPure hp) hp (Protop.Proof.imIntro_isPure hp)

theorem imageParamMap_isPure {P E B : Ob} {p : E ⟶ B}
    (hP : P.isPure = true) (hp : p.isPure = true) :
    (imageParamMap (P := P) p).isPure = true :=
  prodMap_isPure (Mor.id_isPure hP) (imageLift_isPure hp)

/-- Zero-axiom syntactic right cancellation of the parameterized image-cover map. -/
def imageParamMap_cancel {P E B Z : Ob} (p : E ⟶ B)
    {a b : (P ×ₜ ImageOb p) ⟶ Z}
    (h : (a ∘ imageParamMap p) ≅ (b ∘ imageParamMap p)) : a ≅ b :=
  let ρ := a =ₜ b
  let hρ : Valid (ρ ∘ imageParamMap p) :=
    validCong
      (Protop.Proof.sym (eqSubstMap (imageParamMap p) a b))
      (eqOfProof h)
  proofOfEq (Protop.Proof.imElimParam p ρ hρ)

theorem imageParamMap_cancel_isPure {P E B Z : Ob} {p : E ⟶ B}
    {a b : (P ×ₜ ImageOb p) ⟶ Z}
    {h : (a ∘ imageParamMap p) ≅ (b ∘ imageParamMap p)}
    (hp : p.isPure = true) (hh : h.isPure = true) :
    (imageParamMap_cancel p h).isPure = true :=
  have ha : a.isPure = true :=
    Mor.comp_lhs_isPure (Protop.Proof.lhs_isPure hh)
  have hb : b.isPure = true :=
    Mor.comp_lhs_isPure (Protop.Proof.rhs_isPure hh)
  have hP : P.isPure = true :=
    Ob.prod_fst_isPure (Protop.Proof.dom_isPure hh)
  proofOfEq_isPure
    (Protop.Proof.imElimParam_isPure hp (eq_isPure ha hb)
      (validCong_isPure
        (Protop.Proof.sym_isPure
          (eqSubstMap_isPure (imageParamMap_isPure hP hp) ha hb))
        (eqOfProof_isPure hh)))

/-- The exact kernel-pair compatibility witness required by `Mor.imDescParam`. -/
abbrev RespectsKernel {P E B Z : Ob} (p : E ⟶ B) (f : (P ×ₜ E) ⟶ Z) : Type :=
  (f ∘ prodMap (Mor.id (X := P)) (Mor.pi1 p p)) ≅
    (f ∘ prodMap (Mor.id (X := P)) (Mor.pi2 p p))

/-- Zero-axiom uniqueness of any arrow satisfying the parameterized image-descent equation. -/
def imDescParam_unique {P E B Z : Ob} (p : E ⟶ B)
    (f : (P ×ₜ E) ⟶ Z) (hResp : RespectsKernel p f)
    (a : (P ×ₜ ImageOb p) ⟶ Z)
    (hBeta : (a ∘ imageParamMap p) ≅ f) :
    a ≅ Mor.imDescParam p f hResp :=
  imageParamMap_cancel p
    (hBeta ⟫ Protop.Proof.sym (Protop.Proof.imDescParamBeta p f hResp))

theorem imDescParam_unique_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : (P ×ₜ E) ⟶ Z} {hResp : RespectsKernel p f}
    {a : (P ×ₜ ImageOb p) ⟶ Z}
    {hBeta : (a ∘ imageParamMap p) ≅ f}
    (hp : p.isPure = true) (hf : f.isPure = true)
    (hRespPure : hResp.isPure = true) (hBetaPure : hBeta.isPure = true) :
    (imDescParam_unique p f hResp a hBeta).isPure = true :=
  imageParamMap_cancel_isPure hp
    (Protop.Proof.trans_isPure hBetaPure
      (Protop.Proof.sym_isPure
        (Protop.Proof.imDescParamBeta_isPure hp hf hRespPure)))

/-- Zero-axiom witness independence for `Mor.imDescParam`. -/
def imDescParam_witnessIndependent {P E B Z : Ob} (p : E ⟶ B)
    (f : (P ×ₜ E) ⟶ Z) (h₁ h₂ : RespectsKernel p f) :
    Mor.imDescParam p f h₁ ≅ Mor.imDescParam p f h₂ :=
  imDescParam_unique p f h₂ (Mor.imDescParam p f h₁)
    (Protop.Proof.imDescParamBeta p f h₁)

theorem imDescParam_witnessIndependent_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : (P ×ₜ E) ⟶ Z} {h₁ h₂ : RespectsKernel p f}
    (hp : p.isPure = true) (hf : f.isPure = true)
    (h₁Pure : h₁.isPure = true) (h₂Pure : h₂.isPure = true) :
    (imDescParam_witnessIndependent p f h₁ h₂).isPure = true :=
  imDescParam_unique_isPure hp hf h₂Pure
    (Protop.Proof.imDescParamBeta_isPure hp hf h₁Pure)

/-- Zero-axiom witness independence for `Mor.fib`. -/
def fib_witnessIndependent {X Y S Z : Ob} (f : X ⟶ S) (g : Y ⟶ S)
    (u : Z ⟶ X) (v : Z ⟶ Y) (p₁ p₂ : (f ∘ u) ≅ (g ∘ v)) :
    Mor.fib f g u v p₁ ≅ Mor.fib f g u v p₂ :=
  Protop.Proof.fibUnique
    (Protop.Proof.fib1 f g u v p₁ ⟫ Protop.Proof.sym (Protop.Proof.fib1 f g u v p₂))
    (Protop.Proof.fib2 f g u v p₁ ⟫ Protop.Proof.sym (Protop.Proof.fib2 f g u v p₂))

theorem fib_witnessIndependent_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    {u : Z ⟶ X} {v : Z ⟶ Y} {p₁ p₂ : (f ∘ u) ≅ (g ∘ v)}
    (hf : f.isPure = true) (hg : g.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true)
    (hp₁ : p₁.isPure = true) (hp₂ : p₂.isPure = true) :
    (fib_witnessIndependent f g u v p₁ p₂).isPure = true :=
  Protop.Proof.fibUnique_isPure hf hg
    (Mor.fib_isPure hf hg hu hv hp₁)
    (Mor.fib_isPure hf hg hu hv hp₂)
    (Protop.Proof.trans_isPure
      (Protop.Proof.fib1_isPure hf hg hu hv hp₁)
      (Protop.Proof.sym_isPure (Protop.Proof.fib1_isPure hf hg hu hv hp₂)))
    (Protop.Proof.trans_isPure
      (Protop.Proof.fib2_isPure hf hg hu hv hp₁)
      (Protop.Proof.sym_isPure (Protop.Proof.fib2_isPure hf hg hu hv hp₂)))

/-- Zero-axiom witness independence for `Mor.chi`. -/
def chi_witnessIndependent {X Y : Ob} (f : X ⟶ Y)
    (m₁ m₂ : Mor.pi1 f f ≅ Mor.pi2 f f) :
    Mor.chi m₁ ≅ Mor.chi m₂ :=
  Protop.Proof.chiInvariant m₁ m₂ (Protop.Proof.refl f)

theorem chi_witnessIndependent_isPure {X Y : Ob} {f : X ⟶ Y}
    {m₁ m₂ : Mor.pi1 f f ≅ Mor.pi2 f f}
    (hf : f.isPure = true) (hm₁ : m₁.isPure = true) (hm₂ : m₂.isPure = true) :
    (chi_witnessIndependent f m₁ m₂).isPure = true :=
  Protop.Proof.chiInvariant_isPure hm₁ hm₂ (Protop.Proof.refl_isPure hf)

/-- Zero-axiom witness independence for `Mor.omegaOf`. -/
def omegaOf_witnessIndependent {X Y Z : Ob} {f : X ⟶ Y}
    (m₁ m₂ : Mor.pi1 f f ≅ Mor.pi2 f f)
    (g : Z ⟶ Y)
    (p₁ : (Mor.chi m₁ ∘ g) ≅ (Mor.true ∘ Mor.bang Z))
    (p₂ : (Mor.chi m₂ ∘ g) ≅ (Mor.true ∘ Mor.bang Z)) :
    Mor.omegaOf m₁ g p₁ ≅ Mor.omegaOf m₂ g p₂ :=
  Protop.Proof.toMonic m₁
    (Protop.Proof.omegaOfComm m₁ g p₁ ⟫ Protop.Proof.sym (Protop.Proof.omegaOfComm m₂ g p₂))

theorem omegaOf_witnessIndependent_isPure {X Y Z : Ob} {f : X ⟶ Y}
    {m₁ m₂ : Mor.pi1 f f ≅ Mor.pi2 f f} {g : Z ⟶ Y}
    {p₁ : (Mor.chi m₁ ∘ g) ≅ (Mor.true ∘ Mor.bang Z)}
    {p₂ : (Mor.chi m₂ ∘ g) ≅ (Mor.true ∘ Mor.bang Z)}
    (hm₁ : m₁.isPure = true) (hm₂ : m₂.isPure = true)
    (hg : g.isPure = true) (hp₁ : p₁.isPure = true) (hp₂ : p₂.isPure = true) :
    (omegaOf_witnessIndependent m₁ m₂ g p₁ p₂).isPure = true :=
  Protop.Proof.toMonic_isPure hm₁
    (Protop.Proof.trans_isPure
      (Protop.Proof.omegaOfComm_isPure hm₁ hg hp₁)
      (Protop.Proof.sym_isPure (Protop.Proof.omegaOfComm_isPure hm₂ hg hp₂)))

-- ============================================================
-- 2. Zero-axiom impredicative image equivalence
-- ============================================================

private def imImpredInner {E B : Ob} (p : E ⟶ B) : Pred ((B ×ₜ Ob.omega) ×ₜ E) :=
  ((p ∘ Mor.snd) =ₜ (Mor.fst ∘ Mor.fst)) ⇒ₜ (Mor.snd ∘ Mor.fst)

private def imImpredOuter {E B : Ob} (p : E ⟶ B) : Pred (B ×ₜ Ob.omega) :=
  forallₜ (imImpredInner p) ⇒ₜ Mor.snd

/-- Impredicative characterization of the image predicate `b ∈ im(p)`:
`∀ (r : Ω), (∀ (e : E), p(e) = b ⇒ r) ⇒ r`. -/
def imImpred {E B : Ob} (p : E ⟶ B) : Pred B :=
  forallₜ (imImpredOuter p)

private theorem imImpredInner_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (imImpredInner p).isPure = true :=
  have hE : E.isPure = true := Ob.dom_isPure_of_mor hp
  have hB : B.isPure = true := Ob.cod_isPure_of_mor hp
  have hBΩ : (B ×ₜ Ob.omega).isPure = true := Ob.prod_isPure hB Ob.omega_isPure
  imp_isPure
    (eq_isPure
      (Mor.comp_isPure hp (Mor.snd_isPure hBΩ hE))
      (Mor.comp_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE)))
    (Mor.comp_isPure (Mor.snd_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE))

private theorem imImpredOuter_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (imImpredOuter p).isPure = true :=
  have hB : B.isPure = true := Ob.cod_isPure_of_mor hp
  imp_isPure
    (forallₜ_isPure (imImpredInner_isPure hp))
    (Mor.snd_isPure hB Ob.omega_isPure)

theorem imImpred_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (imImpred p).isPure = true :=
  forallₜ_isPure (imImpredOuter_isPure hp)

/-- Zero-axiom derivation `Mor.im p ⊢ₜ imImpred p`. -/
def im_entails_imImpred {E B : Ob} (p : E ⟶ B) : Mor.im p ⊢ₜ imImpred p :=
  let m : (E ×ₜ Ob.omega) ⟶ (B ×ₜ Ob.omega) := p ×ₘ Mor.id
  let mLift : ((E ×ₜ Ob.omega) ×ₜ E) ⟶ ((B ×ₜ Ob.omega) ×ₜ E) := m ×ₘ Mor.id
  let allE := forallₜ (imImpredInner p)
  let hyp : Pred (E ×ₜ Ob.omega) := forallₜ (imImpredInner p ∘ mLift)
  let t : (E ×ₜ Ob.omega) ⟶ E := Mor.fst
  let σ : (E ×ₜ Ob.omega) ⟶ ((B ×ₜ Ob.omega) ×ₜ E) := mLift ∘ Mor.pair Mor.id t
  let hElim : hyp ⊢ₜ ((imImpredInner p ∘ mLift) ∘ Mor.pair Mor.id t) :=
    forallElim (entailsRefl hyp) t
  let hElimσ : hyp ⊢ₜ (imImpredInner p ∘ σ) :=
    entailsCong (Protop.Proof.refl hyp)
      (Protop.Proof.ass (imImpredInner p) mLift (Mor.pair Mor.id t))
      hElim
  let hFstσ : (Mor.fst ∘ σ) ≅ m :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst mLift (Mor.pair Mor.id t)) ⟫
    Proof.compCongL (Proof.fstProdMap m Mor.id) (Mor.pair Mor.id t) ⟫
    Protop.Proof.ass m Mor.fst (Mor.pair Mor.id t) ⟫
    Proof.compCongR m (Protop.Proof.pair1 Mor.id t) ⟫
    Protop.Proof.rightId m
  let hSndσ : (Mor.snd ∘ σ) ≅ Mor.fst :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd mLift (Mor.pair Mor.id t)) ⟫
    Proof.compCongL (Proof.sndProdMap m Mor.id) (Mor.pair Mor.id t) ⟫
    Protop.Proof.ass Mor.id Mor.snd (Mor.pair Mor.id t) ⟫
    Proof.compCongR Mor.id (Protop.Proof.pair2 Mor.id t) ⟫
    Protop.Proof.leftId t
  let hLhsEq : ((p ∘ Mor.snd) ∘ σ) ≅ (p ∘ Mor.fst) :=
    Protop.Proof.ass p Mor.snd σ ⟫ Proof.compCongR p hSndσ
  let hMidEq : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ (p ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫
    Proof.compCongR Mor.fst hFstσ ⟫
    Proof.fstProdMap p Mor.id
  let hRhsEq : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ Mor.snd :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫
    Proof.compCongR Mor.snd hFstσ ⟫
    Proof.sndProdMap p Mor.id ⟫
    Protop.Proof.leftId Mor.snd
  let hBodyEq : (imImpredInner p ∘ σ) ≅ (((p ∘ Mor.fst) =ₜ (p ∘ Mor.fst)) ⇒ₜ Mor.snd) :=
    impSubst σ _ _ ⟫
    impCong (eqSubstMap σ _ _ ⟫ eqCongTerm hLhsEq hMidEq) hRhsEq
  let hImpl : hyp ⊢ₜ (((p ∘ Mor.fst) =ₜ (p ∘ Mor.fst)) ⇒ₜ Mor.snd) :=
    entailsCong (Protop.Proof.refl hyp) hBodyEq hElimσ
  let hSnd : hyp ⊢ₜ Mor.snd :=
    impElim hImpl (entailsOfValid hyp (eqRefl (p ∘ Mor.fst)))
  let hImpValid : Valid (hyp ⇒ₜ Mor.snd) := impIntroValid hSnd
  let hOuterEq : (hyp ⇒ₜ Mor.snd) ≅ (imImpredOuter p ∘ m) :=
    impCong (Protop.Proof.sym (forallSubst m (imImpredInner p)))
      (Protop.Proof.sym (Proof.sndProdMap p Mor.id ⟫ Protop.Proof.leftId Mor.snd)) ⟫
    Protop.Proof.sym (impSubst m allE Mor.snd)
  let hOuterValid : Valid (imImpredOuter p ∘ m) := validCong hOuterEq hImpValid
  let hValidAll : Valid (imImpred p ∘ p) :=
    validCong (Protop.Proof.sym (forallSubst p (imImpredOuter p)))
      (forallIntroValid hOuterValid)
  Protop.Proof.imElim p (imImpred p) hValidAll

theorem im_entails_imImpred_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (im_entails_imImpred p).isPure = true := by
  have hE : E.isPure = true := Ob.dom_isPure_of_mor hp
  have hB : B.isPure = true := Ob.cod_isPure_of_mor hp
  have hEΩ : (E ×ₜ Ob.omega).isPure = true := Ob.prod_isPure hE Ob.omega_isPure
  have hBΩ : (B ×ₜ Ob.omega).isPure = true := Ob.prod_isPure hB Ob.omega_isPure
  have hm : (p ×ₘ Mor.id (X := Ob.omega)).isPure = true :=
    prodMap_isPure hp (Mor.id_isPure Ob.omega_isPure)
  have hmLift : ((p ×ₘ Mor.id (X := Ob.omega)) ×ₘ Mor.id (X := E)).isPure = true :=
    prodMap_isPure hm (Mor.id_isPure hE)
  have hInner : (imImpredInner p).isPure = true := imImpredInner_isPure hp
  have hOuter : (imImpredOuter p).isPure = true := imImpredOuter_isPure hp
  have hHyp : (forallₜ (imImpredInner p ∘ ((p ×ₘ Mor.id (X := Ob.omega)) ×ₘ Mor.id (X := E)))).isPure =
      true :=
    forallₜ_isPure (Mor.comp_isPure hInner hmLift)
  have ht : (Mor.fst (X := E) (Y := Ob.omega)).isPure = true :=
    Mor.fst_isPure hE Ob.omega_isPure
  have hPair : (Mor.pair (Mor.id (X := E ×ₜ Ob.omega)) (Mor.fst (X := E) (Y := Ob.omega))).isPure =
      true :=
    Mor.pair_isPure (Mor.id_isPure hEΩ) ht
  have hσ : (((p ×ₘ Mor.id (X := Ob.omega)) ×ₘ Mor.id (X := E)) ∘
      Mor.pair (Mor.id (X := E ×ₜ Ob.omega)) (Mor.fst (X := E) (Y := Ob.omega))).isPure = true :=
    Mor.comp_isPure hmLift hPair
  have hElimσ :
      (entailsCong (Protop.Proof.refl _)
        (Protop.Proof.ass (imImpredInner p) _ _)
        (forallElim (entailsRefl _) (Mor.fst (X := E) (Y := Ob.omega)))).isPure = true :=
    entailsCong_isPure
      (Protop.Proof.refl_isPure hHyp)
      (Protop.Proof.ass_isPure hInner hmLift hPair)
      (forallElim_isPure (entailsRefl_isPure hHyp) ht)
  have hFstσ :
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst _ _) ⟫
       Proof.compCongL (Proof.fstProdMap _ Mor.id) _ ⟫
       Protop.Proof.ass _ Mor.fst _ ⟫
       Proof.compCongR _ (Protop.Proof.pair1 _ _) ⟫
       Protop.Proof.rightId _).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.sym_isPure (Protop.Proof.ass_isPure (Mor.fst_isPure hBΩ hE) hmLift hPair))
      (Protop.Proof.trans_isPure
        (Proof.compCongL_isPure (Proof.fstProdMap_isPure hm (Mor.id_isPure hE)) hPair)
        (Protop.Proof.trans_isPure
          (Protop.Proof.ass_isPure hm (Mor.fst_isPure hEΩ hE) hPair)
          (Protop.Proof.trans_isPure
            (Proof.compCongR_isPure hm (Protop.Proof.pair1_isPure (Mor.id_isPure hEΩ) ht))
            (Protop.Proof.rightId_isPure hm))))
  have hSndσ :
      (Protop.Proof.sym (Protop.Proof.ass Mor.snd _ _) ⟫
       Proof.compCongL (Proof.sndProdMap _ Mor.id) _ ⟫
       Protop.Proof.ass _ Mor.snd _ ⟫
       Proof.compCongR _ (Protop.Proof.pair2 _ _) ⟫
       Protop.Proof.leftId _).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.sym_isPure (Protop.Proof.ass_isPure (Mor.snd_isPure hBΩ hE) hmLift hPair))
      (Protop.Proof.trans_isPure
        (Proof.compCongL_isPure (Proof.sndProdMap_isPure hm (Mor.id_isPure hE)) hPair)
        (Protop.Proof.trans_isPure
          (Protop.Proof.ass_isPure (Mor.id_isPure hE) (Mor.snd_isPure hEΩ hE) hPair)
          (Protop.Proof.trans_isPure
            (Proof.compCongR_isPure (Mor.id_isPure hE)
              (Protop.Proof.pair2_isPure (Mor.id_isPure hEΩ) ht))
            (Protop.Proof.leftId_isPure ht))))
  have hLhsEq :
      (Protop.Proof.ass p Mor.snd _ ⟫ Proof.compCongR p _).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.ass_isPure hp (Mor.snd_isPure hBΩ hE) hσ)
      (Proof.compCongR_isPure hp hSndσ)
  have hMidEq :
      (Protop.Proof.ass Mor.fst Mor.fst _ ⟫
       Proof.compCongR Mor.fst _ ⟫
       Proof.fstProdMap p Mor.id).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.ass_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE) hσ)
      (Protop.Proof.trans_isPure
        (Proof.compCongR_isPure (Mor.fst_isPure hB Ob.omega_isPure) hFstσ)
        (Proof.fstProdMap_isPure hp (Mor.id_isPure Ob.omega_isPure)))
  have hRhsEq :
      (Protop.Proof.ass Mor.snd Mor.fst _ ⟫
       Proof.compCongR Mor.snd _ ⟫
       Proof.sndProdMap p Mor.id ⟫
       Protop.Proof.leftId Mor.snd).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.ass_isPure (Mor.snd_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE) hσ)
      (Protop.Proof.trans_isPure
        (Proof.compCongR_isPure (Mor.snd_isPure hB Ob.omega_isPure) hFstσ)
        (Protop.Proof.trans_isPure
          (Proof.sndProdMap_isPure hp (Mor.id_isPure Ob.omega_isPure))
          (Protop.Proof.leftId_isPure (Mor.snd_isPure hE Ob.omega_isPure))))
  have hBodyEq :
      (impSubst _ _ _ ⟫
       impCong (eqSubstMap _ _ _ ⟫ eqCongTerm _ _) _).isPure = true :=
    Protop.Proof.trans_isPure
      (impSubst_isPure hσ
        (eq_isPure (Mor.comp_isPure hp (Mor.snd_isPure hBΩ hE))
          (Mor.comp_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE)))
        (Mor.comp_isPure (Mor.snd_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE)))
      (impCong_isPure
        (Protop.Proof.trans_isPure
          (eqSubstMap_isPure hσ
            (Mor.comp_isPure hp (Mor.snd_isPure hBΩ hE))
            (Mor.comp_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE)))
          (eqCongTerm_isPure hLhsEq hMidEq))
        hRhsEq)
  have hImpl :
      (entailsCong (Protop.Proof.refl _) _ _).isPure = true :=
    entailsCong_isPure (Protop.Proof.refl_isPure hHyp) hBodyEq hElimσ
  have hSnd :
      (impElim _ (entailsOfValid _ (eqRefl (p ∘ Mor.fst)))).isPure = true :=
    impElim_isPure hImpl
      (entailsOfValid_isPure hHyp (eqRefl_isPure (Mor.comp_isPure hp ht)))
  have hImpValid : (impIntroValid _).isPure = true :=
    impIntroValid_isPure hSnd
  have hOuterEq :
      (impCong (Protop.Proof.sym (forallSubst _ (imImpredInner p)))
         (Protop.Proof.sym (Proof.sndProdMap p Mor.id ⟫ Protop.Proof.leftId Mor.snd)) ⟫
       Protop.Proof.sym (impSubst _ (forallₜ (imImpredInner p)) Mor.snd)).isPure = true :=
    Protop.Proof.trans_isPure
      (impCong_isPure
        (Protop.Proof.sym_isPure (forallSubst_isPure hm hInner))
        (Protop.Proof.sym_isPure
          (Protop.Proof.trans_isPure
            (Proof.sndProdMap_isPure hp (Mor.id_isPure Ob.omega_isPure))
            (Protop.Proof.leftId_isPure (Mor.snd_isPure hE Ob.omega_isPure)))))
      (Protop.Proof.sym_isPure
        (impSubst_isPure hm (forallₜ_isPure hInner) (Mor.snd_isPure hB Ob.omega_isPure)))
  have hOuterValid : (validCong _ _).isPure = true :=
    validCong_isPure hOuterEq hImpValid
  have hValidAll :
      (validCong (Protop.Proof.sym (forallSubst p (imImpredOuter p)))
         (forallIntroValid _)).isPure = true :=
    validCong_isPure
      (Protop.Proof.sym_isPure (forallSubst_isPure hp hOuter))
      (forallIntroValid_isPure hOuterValid)
  unfold im_entails_imImpred
  exact Protop.Proof.imElim_isPure hp (imImpred_isPure hp) hValidAll

/-- Zero-axiom derivation `imImpred p ⊢ₜ Mor.im p`. -/
def imImpred_entails_im {E B : Ob} (p : E ⟶ B) : imImpred p ⊢ₜ Mor.im p :=
  let allE := forallₜ (imImpredInner p)
  let τ : B ⟶ (B ×ₜ Ob.omega) := Mor.pair Mor.id (Mor.im p)
  let σ : (B ×ₜ E) ⟶ ((B ×ₜ Ob.omega) ×ₜ E) := τ ×ₘ Mor.id
  let φEq : Pred (B ×ₜ E) := (p ∘ Mor.snd) =ₜ Mor.fst
  let i := compInc φEq
  let hEqComp : (p ∘ (Mor.snd ∘ i)) ≅ (Mor.fst ∘ i) :=
    Protop.Proof.sym (Protop.Proof.ass p Mor.snd i) ⟫ eqElim (entailsRefl φEq)
  let hImStep : ((Mor.im p ∘ Mor.fst) ∘ i) ≅ (Mor.true ∘ Mor.bang (Comp φEq)) :=
    Protop.Proof.ass (Mor.im p) Mor.fst i ⟫
    Proof.compCongR (Mor.im p) (Protop.Proof.sym hEqComp) ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.im p) p (Mor.snd ∘ i)) ⟫
    Proof.compCongL (Protop.Proof.imIntro p) (Mor.snd ∘ i) ⟫
    Protop.Proof.ass Mor.true (Mor.bang E) (Mor.snd ∘ i) ⟫
    Proof.compCongR Mor.true (Proof.bangComp (Mor.snd ∘ i))
  let hEntIm : φEq ⊢ₜ (Mor.im p ∘ Mor.fst) := hImStep
  let hImpValid : Valid (φEq ⇒ₜ (Mor.im p ∘ Mor.fst)) := impIntroValid hEntIm
  let hFstσ : (Mor.fst ∘ σ) ≅ (τ ∘ Mor.fst) := Proof.fstProdMap τ Mor.id
  let hSndσ : (Mor.snd ∘ σ) ≅ Mor.snd :=
    Proof.sndProdMap τ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let hLhsEq : (p ∘ Mor.snd) ≅ ((p ∘ Mor.snd) ∘ σ) :=
    Protop.Proof.sym (Proof.compCongR p hSndσ) ⟫ Protop.Proof.sym (Protop.Proof.ass p Mor.snd σ)
  let hMidEq : Mor.fst ≅ ((Mor.fst ∘ Mor.fst) ∘ σ) :=
    Protop.Proof.sym
      (Protop.Proof.ass Mor.fst Mor.fst σ ⟫
       Proof.compCongR Mor.fst hFstσ ⟫
       Protop.Proof.sym (Protop.Proof.ass Mor.fst τ Mor.fst) ⟫
       Proof.compCongL (Protop.Proof.pair1 Mor.id (Mor.im p)) Mor.fst ⟫
       Protop.Proof.leftId Mor.fst)
  let hRhsEq : (Mor.im p ∘ Mor.fst) ≅ ((Mor.snd ∘ Mor.fst) ∘ σ) :=
    Protop.Proof.sym
      (Protop.Proof.ass Mor.snd Mor.fst σ ⟫
       Proof.compCongR Mor.snd hFstσ ⟫
       Protop.Proof.sym (Protop.Proof.ass Mor.snd τ Mor.fst) ⟫
       Proof.compCongL (Protop.Proof.pair2 Mor.id (Mor.im p)) Mor.fst)
  let hBodyEq : (φEq ⇒ₜ (Mor.im p ∘ Mor.fst)) ≅ (imImpredInner p ∘ σ) :=
    impCong (eqCongTerm hLhsEq hMidEq ⟫ Protop.Proof.sym (eqSubstMap σ _ _)) hRhsEq ⟫
    Protop.Proof.sym (impSubst σ _ _)
  let hValidAllE : Valid (allE ∘ τ) :=
    validCong (Protop.Proof.sym (forallSubst τ (imImpredInner p)))
      (forallIntroValid (validCong hBodyEq hImpValid))
  let hElim : imImpred p ⊢ₜ (imImpredOuter p ∘ τ) :=
    forallElim (entailsRefl (imImpred p)) (Mor.im p)
  let hInst : imImpred p ⊢ₜ ((allE ∘ τ) ⇒ₜ Mor.im p) :=
    entailsCong (Protop.Proof.refl (imImpred p))
      (impSubst τ allE Mor.snd ⟫
       impCong (Protop.Proof.refl (allE ∘ τ)) (Protop.Proof.pair2 Mor.id (Mor.im p)))
      hElim
  impElim hInst (entailsOfValid (imImpred p) hValidAllE)

theorem imImpred_entails_im_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (imImpred_entails_im p).isPure = true := by
  have hE : E.isPure = true := Ob.dom_isPure_of_mor hp
  have hB : B.isPure = true := Ob.cod_isPure_of_mor hp
  have hIm : (Mor.im p).isPure = true := Mor.im_isPure hp
  have hImPred : (imImpred p).isPure = true := imImpred_isPure hp
  have hInner : (imImpredInner p).isPure = true := imImpredInner_isPure hp
  have hAllE : (forallₜ (imImpredInner p)).isPure = true := forallₜ_isPure hInner
  have hBΩ : (B ×ₜ Ob.omega).isPure = true := Ob.prod_isPure hB Ob.omega_isPure
  have hτ : (Mor.pair (Mor.id (X := B)) (Mor.im p)).isPure = true :=
    Mor.pair_isPure (Mor.id_isPure hB) hIm
  have hσ : ((Mor.pair (Mor.id (X := B)) (Mor.im p) ×ₘ Mor.id (X := E))).isPure = true :=
    prodMap_isPure hτ (Mor.id_isPure hE)
  have hφEq : ((p ∘ Mor.snd) =ₜ Mor.fst).isPure = true :=
    eq_isPure (Mor.comp_isPure hp (Mor.snd_isPure hB hE)) (Mor.fst_isPure hB hE)
  have hi : (compInc ((p ∘ Mor.snd) =ₜ Mor.fst)).isPure = true :=
    compInc_isPure hφEq
  have hFstσ : (Proof.fstProdMap _ Mor.id).isPure = true :=
    Proof.fstProdMap_isPure hτ (Mor.id_isPure hE)
  have hSndσ : (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd).isPure = true :=
    Protop.Proof.trans_isPure
      (Proof.sndProdMap_isPure hτ (Mor.id_isPure hE))
      (Protop.Proof.leftId_isPure (Mor.snd_isPure hB hE))
  have hLhsEq :
      (Protop.Proof.sym (Proof.compCongR p _) ⟫
       Protop.Proof.sym (Protop.Proof.ass p Mor.snd _)).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.sym_isPure (Proof.compCongR_isPure hp hSndσ))
      (Protop.Proof.sym_isPure (Protop.Proof.ass_isPure hp (Mor.snd_isPure hBΩ hE) hσ))
  have hMidEq :
      (Protop.Proof.sym
        (Protop.Proof.ass Mor.fst Mor.fst _ ⟫
         Proof.compCongR Mor.fst _ ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.fst _ Mor.fst) ⟫
         Proof.compCongL (Protop.Proof.pair1 Mor.id (Mor.im p)) Mor.fst ⟫
         Protop.Proof.leftId Mor.fst)).isPure = true :=
    Protop.Proof.sym_isPure
      (Protop.Proof.trans_isPure
        (Protop.Proof.ass_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE) hσ)
        (Protop.Proof.trans_isPure
          (Proof.compCongR_isPure (Mor.fst_isPure hB Ob.omega_isPure) hFstσ)
          (Protop.Proof.trans_isPure
            (Protop.Proof.sym_isPure
              (Protop.Proof.ass_isPure (Mor.fst_isPure hB Ob.omega_isPure) hτ (Mor.fst_isPure hB hE)))
            (Protop.Proof.trans_isPure
              (Proof.compCongL_isPure
                (Protop.Proof.pair1_isPure (Mor.id_isPure hB) hIm)
                (Mor.fst_isPure hB hE))
              (Protop.Proof.leftId_isPure (Mor.fst_isPure hB hE))))))
  have hRhsEq :
      (Protop.Proof.sym
        (Protop.Proof.ass Mor.snd Mor.fst _ ⟫
         Proof.compCongR Mor.snd _ ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.snd _ Mor.fst) ⟫
         Proof.compCongL (Protop.Proof.pair2 Mor.id (Mor.im p)) Mor.fst)).isPure = true :=
    Protop.Proof.sym_isPure
      (Protop.Proof.trans_isPure
        (Protop.Proof.ass_isPure (Mor.snd_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE) hσ)
        (Protop.Proof.trans_isPure
          (Proof.compCongR_isPure (Mor.snd_isPure hB Ob.omega_isPure) hFstσ)
          (Protop.Proof.trans_isPure
            (Protop.Proof.sym_isPure
              (Protop.Proof.ass_isPure (Mor.snd_isPure hB Ob.omega_isPure) hτ (Mor.fst_isPure hB hE)))
            (Proof.compCongL_isPure
              (Protop.Proof.pair2_isPure (Mor.id_isPure hB) hIm)
              (Mor.fst_isPure hB hE)))))
  have hEqComp :
      (Protop.Proof.sym (Protop.Proof.ass p Mor.snd _) ⟫ eqElim (entailsRefl _)).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.sym_isPure (Protop.Proof.ass_isPure hp (Mor.snd_isPure hB hE) hi))
      (eqElim_isPure (entailsRefl_isPure hφEq))
  have hImStep :
      (Protop.Proof.ass (Mor.im p) Mor.fst _ ⟫
       Proof.compCongR (Mor.im p) (Protop.Proof.sym _) ⟫
       Protop.Proof.sym (Protop.Proof.ass (Mor.im p) p _) ⟫
       Proof.compCongL (Protop.Proof.imIntro p) _ ⟫
       Protop.Proof.ass Mor.true (Mor.bang E) _ ⟫
       Proof.compCongR Mor.true (Proof.bangComp _)).isPure = true :=
    Protop.Proof.trans_isPure
      (Protop.Proof.ass_isPure hIm (Mor.fst_isPure hB hE) hi)
      (Protop.Proof.trans_isPure
        (Proof.compCongR_isPure hIm (Protop.Proof.sym_isPure hEqComp))
        (Protop.Proof.trans_isPure
          (Protop.Proof.sym_isPure
            (Protop.Proof.ass_isPure hIm hp (Mor.comp_isPure (Mor.snd_isPure hB hE) hi)))
          (Protop.Proof.trans_isPure
            (Proof.compCongL_isPure (Protop.Proof.imIntro_isPure hp)
              (Mor.comp_isPure (Mor.snd_isPure hB hE) hi))
            (Protop.Proof.trans_isPure
              (Protop.Proof.ass_isPure Mor.true_isPure (Mor.bang_isPure hE)
                (Mor.comp_isPure (Mor.snd_isPure hB hE) hi))
              (Proof.compCongR_isPure Mor.true_isPure
                (Proof.bangComp_isPure (Mor.comp_isPure (Mor.snd_isPure hB hE) hi)))))))
  have hBodyEq :
      (impCong (eqCongTerm _ _ ⟫ Protop.Proof.sym (eqSubstMap _ _ _)) _ ⟫
       Protop.Proof.sym (impSubst _ _ _)).isPure = true :=
    Protop.Proof.trans_isPure
      (impCong_isPure
        (Protop.Proof.trans_isPure
          (eqCongTerm_isPure hLhsEq hMidEq)
          (Protop.Proof.sym_isPure
            (eqSubstMap_isPure hσ
              (Mor.comp_isPure hp (Mor.snd_isPure hBΩ hE))
              (Mor.comp_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE)))))
        hRhsEq)
      (Protop.Proof.sym_isPure
        (impSubst_isPure hσ
          (eq_isPure (Mor.comp_isPure hp (Mor.snd_isPure hBΩ hE))
            (Mor.comp_isPure (Mor.fst_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE)))
          (Mor.comp_isPure (Mor.snd_isPure hB Ob.omega_isPure) (Mor.fst_isPure hBΩ hE))))
  unfold imImpred_entails_im
  exact impElim_isPure
    (entailsCong_isPure (Protop.Proof.refl_isPure hImPred)
      (Protop.Proof.trans_isPure
        (impSubst_isPure hτ hAllE (Mor.snd_isPure hB Ob.omega_isPure))
        (impCong_isPure (Protop.Proof.refl_isPure (Mor.comp_isPure hAllE hτ))
          (Protop.Proof.pair2_isPure (Mor.id_isPure hB) hIm)))
      (forallElim_isPure (entailsRefl_isPure hImPred) hIm))
    (entailsOfValid_isPure hImPred
      (validCong_isPure
        (Protop.Proof.sym_isPure (forallSubst_isPure hτ hInner))
        (forallIntroValid_isPure
          (validCong_isPure hBodyEq (impIntroValid_isPure hImStep)))))

/-- Zero-axiom syntactic proof of equality `Mor.im p ≅ imImpred p`. -/
def im_eq_impredicative {E B : Ob} (p : E ⟶ B) : Mor.im p ≅ imImpred p :=
  entailsAntisym (im_entails_imImpred p) (imImpred_entails_im p)

theorem im_eq_impredicative_isPure {E B : Ob} {p : E ⟶ B}
    (hp : p.isPure = true) : (im_eq_impredicative p).isPure = true :=
  entailsAntisym_isPure (im_entails_imImpred_isPure hp) (imImpred_entails_im_isPure hp)

-- ============================================================
-- 3. Quotient-level lifts over `pureCat`
-- ============================================================

def imageObPure {E B : PureOb} (p : PureMor E.1 B.1) : PureOb :=
  ⟨ImageOb p.1, Ob.fib_isPure (Mor.im_isPure p.2) Mor.true_isPure⟩

def imageLiftPure {E B : PureOb} (p : PureMor E.1 B.1) :
    pureCat.Hom E (imageObPure p) :=
  Quotient.mk _ ⟨imageLift p.1, imageLift_isPure p.2⟩

def imageParamMapPure {P E B : PureOb} (p : PureMor E.1 B.1) :
    pureCat.Hom (prodPure P E) (prodPure P (imageObPure p)) :=
  Quotient.mk _ ⟨imageParamMap p.1, imageParamMap_isPure P.2 p.2⟩

theorem imageParamMap_isEpi {P E B : PureOb} (p : PureMor E.1 B.1) :
    IsEpi (C := pureCat) (imageParamMapPure (P := P) p) := by
  intro Z u v heq
  rcases Quotient.exists_rep u with ⟨u₀, rfl⟩
  rcases Quotient.exists_rep v with ⟨v₀, rfl⟩
  rcases Quotient.exact heq with ⟨hEq, hhEq⟩
  exact pureEq_sound (imageParamMap_cancel p.1 hEq) (imageParamMap_cancel_isPure p.2 hhEq)

theorem im_eq_impredicative_hom {E B : PureOb} (p : PureMor E.1 B.1) :
    Quotient.mk (pureMorSetoid B.1 Ob.omega) ⟨Mor.im p.1, Mor.im_isPure p.2⟩ =
      Quotient.mk (pureMorSetoid B.1 Ob.omega) ⟨imImpred p.1, imImpred_isPure p.2⟩ :=
  pureEq_sound (Y := omegaPure) (im_eq_impredicative p.1) (im_eq_impredicative_isPure p.2)

end Protop.FreeTopos
