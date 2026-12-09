import Protop.FreeTopos.PrimitiveCoherence
import Protop.FreeTopos.Interpretation

set_option relaxedAutoImplicit false

/-!
Bi-initiality of Protop's pure syntactic category `pureCat` among all elementary toposes
with a natural numbers object (`ToposWithNNO`):

- Single-functor internal-logic and impredicative-image bridge (`logicalFunctor_im_eq_toposIm`):
  every logical functor `F : pureCat → E` maps `Mor.im p` to the internal impredicative
  image predicate in `E`, preserves `imageParamMap_isEpi`, and acts naturally on `Mor.im`.
- Canonical isomorphism relation `CanIso F G X e` and uniqueness (`canIso_unique`).
- Simultaneous induction over pure `WfOb` and `WfMor` showing existence of canonical
  isomorphisms and naturality on all 16 raw morphism constructors (`wfOb_canIso`,
  `wfMor_canIso_nat`).
- Uniqueness of natural isomorphisms between any two logical functors `F G : pureCat → E`
  (`canonicalNatIso_unique`) and the main bi-initiality theorem
  `pureCat_isBiInitial.{u, v} : IsBiInitial.{u, v, 0, 0} pureCat`.
-/

namespace Protop.FreeTopos

open Protop
open Protop.Internal
open Protop.Canonicity
open scoped Protop Protop.Internal

-- ============================================================
-- 1. Pure raw lifting and categorical transport helpers
-- ============================================================

section Helpers

@[reducible] private def mkHom {X Y : PureOb} (m : PureMor X.1 Y.1) : pureCat.Hom X Y :=
  Quotient.mk (pureMorSetoid X.1 Y.1) m

private theorem mkHom_eq {X Y : PureOb} {f g : X.1 ⟶ Y.1}
    (hf : f.isPure = true) (hg : g.isPure = true)
    (p : f ≅ g) (hp : p.isPure = true) :
    mkHom (X := X) (Y := Y) ⟨f, hf⟩ = mkHom (X := X) (Y := Y) ⟨g, hg⟩ :=
  pureEq_sound (X := X) (Y := Y) (f := ⟨f, hf⟩) (g := ⟨g, hg⟩) p hp

@[simp] private theorem mkHom_comp {X Y Z : PureOb} (f : PureMor Y.1 Z.1) (g : PureMor X.1 Y.1) :
    pureCat.comp (mkHom (X := Y) (Y := Z) f) (mkHom (X := X) (Y := Y) g) =
      mkHom (X := X) (Y := Z) ⟨f.1 ∘ g.1, Mor.comp_isPure f.2 g.2⟩ := rfl

private theorem mkHom_eq_raw {X Y : PureOb} (f g : PureMor X.1 Y.1)
    (hRaw : f.1.raw = g.1.raw) :
    mkHom (X := X) (Y := Y) f = mkHom (X := X) (Y := Y) g :=
  pureHom_eq_of_raw_eq (X := X) (Y := Y) (f := f) (g := g) hRaw

private theorem wfOb_of_wfMor : ∀ {f : RawMor} {X Y : RawOb}, WfMor f X Y → WfOb X ∧ WfOb Y
  | _, _, _, .id hX => ⟨hX, hX⟩
  | _, _, _, .comp hf hg => ⟨(wfOb_of_wfMor hg).1, (wfOb_of_wfMor hf).2⟩
  | _, _, _, .bang hX => ⟨hX, WfOb.top⟩
  | _, _, _, .pi1 hf hg =>
    ⟨WfOb.fib (wfOb_of_wfMor hf).1 (wfOb_of_wfMor hg).1 (wfOb_of_wfMor hf).2 hf hg,
     (wfOb_of_wfMor hf).1⟩
  | _, _, _, .pi2 hf hg =>
    ⟨WfOb.fib (wfOb_of_wfMor hf).1 (wfOb_of_wfMor hg).1 (wfOb_of_wfMor hf).2 hf hg,
     (wfOb_of_wfMor hg).1⟩
  | _, _, _, .fib hf hg hu _ _ =>
    ⟨(wfOb_of_wfMor hu).1,
     WfOb.fib (wfOb_of_wfMor hf).1 (wfOb_of_wfMor hg).1 (wfOb_of_wfMor hf).2 hf hg⟩
  | _, _, _, .eval hX hY =>
    ⟨WfOb.fib (WfOb.exp hY hX) hX WfOb.top
        (WfMor.bang (WfOb.exp hY hX)) (WfMor.bang hX), hY⟩
  | _, _, _, .curry hX hY hZ _ => ⟨hZ, WfOb.exp hY hX⟩
  | _, _, _, .zero => ⟨WfOb.top, WfOb.nat⟩
  | _, _, _, .suc => ⟨WfOb.nat, WfOb.nat⟩
  | _, _, _, .natRec hz _ => ⟨WfOb.nat, (wfOb_of_wfMor hz).2⟩
  | _, _, _, .true => ⟨WfOb.top, WfOb.omega⟩
  | _, _, _, .chi hf _ => ⟨(wfOb_of_wfMor hf).2, WfOb.omega⟩
  | _, _, _, .omega hf hmono =>
    ⟨WfOb.fib (wfOb_of_wfMor hf).2 WfOb.top WfOb.omega (WfMor.chi hf hmono) WfMor.true,
     (wfOb_of_wfMor hf).1⟩
  | _, _, _, .im hp => ⟨(wfOb_of_wfMor hp).2, WfOb.omega⟩
  | _, _, _, .imDescParam hP hZ hp _ _ =>
    let hB := (wfOb_of_wfMor hp).2
    let hIm := WfOb.fib hB WfOb.top WfOb.omega (WfMor.im hp) WfMor.true
    ⟨WfOb.fib hP hIm WfOb.top (WfMor.bang hP) (WfMor.bang hIm), hZ⟩

private def pureObOf (r : RawOb) (hwf : WfOb r) (hp : r.isPure = true) : PureOb :=
  ⟨Ob.ofRaw r hwf, hp⟩

private theorem cast_pureHom_dom_eq {A B X : PureOb} (h : A = B)
    (m₁ : PureMor B.1 X.1) (m₂ : PureMor A.1 X.1) (hRaw : m₁.1.raw = m₂.1.raw) :
    (h ▸ mkHom (X := A) (Y := X) m₂ : pureCat.Hom B X) = mkHom (X := B) (Y := X) m₁ := by
  subst h
  exact pureHom_eq_of_raw_eq hRaw.symm

private theorem map_comm_transport_dom {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {P₁ P₂ X : PureOb} (hP : P₁ = P₂)
    {π₁ : pureCat.Hom P₁ X} {π₂ : pureCat.Hom P₂ X} (hπ : (hP ▸ π₁) = π₂)
    {eX : Iso (C := E) (F.obj X) (G.obj X)}
    {eP : Iso (C := E) (F.obj P₁) (G.obj P₁)}
    (hComm : E.comp (G.map π₁) eP.hom = E.comp eX.hom (F.map π₁)) :
    E.comp (G.map π₂) (hP ▸ eP).hom = E.comp eX.hom (F.map π₂) := by
  subst hP
  dsimp only at hπ ⊢
  subst hπ
  exact hComm

private theorem isPullback_transport_left {C : Category.{u, v}}
    {A B X Y S : C.Obj} (h : A = B)
    {f : C.Hom X S} {g : C.Hom Y S}
    {p₁ : C.Hom A X} {p₂ : C.Hom A Y}
    {q₁ : C.Hom B X} {q₂ : C.Hom B Y}
    (hq1 : (h ▸ p₁) = q₁) (hq2 : (h ▸ p₂) = q₂)
    (hpb : IsPullback f g p₁ p₂) :
    IsPullback f g q₁ q₂ := by
  cases h
  cases hq1
  cases hq2
  exact hpb

theorem isPullback_of_iso_square {C : Category.{u, v}} {A₁ A₂ B₁ B₂ : C.Obj}
    {f : C.Hom A₁ B₁} {g : C.Hom A₂ B₂}
    (eA : Iso (C := C) A₁ A₂) (eB : Iso (C := C) B₁ B₂)
    (hComm : C.comp eB.hom f = C.comp g eA.hom) :
    IsPullback eB.hom g f eA.hom := by
  refine ⟨hComm, ?_⟩
  intro Z u v heq
  let w := C.comp eA.inv v
  have hw2 : C.comp eA.hom w = v := by
    dsimp [w]
    rw [← C.assoc, eA.inv_hom, C.id_comp]
  have hw1 : C.comp f w = u := by
    apply iso_isMono eB
    calc
      C.comp eB.hom (C.comp f w) = C.comp (C.comp eB.hom f) w := (C.assoc _ _ _).symm
      _ = C.comp (C.comp g eA.hom) w := by rw [hComm]
      _ = C.comp g (C.comp eA.hom w) := C.assoc _ _ _
      _ = C.comp g v := by rw [hw2]
      _ = C.comp eB.hom u := heq.symm
  refine ⟨w, ⟨hw1, hw2⟩, ?_⟩
  intro w' _ hh2
  apply iso_isMono eA
  rw [hh2, hw2]

private theorem isPullback_iso_of_isos {C : Category.{u, v}}
    {X₁ Y₁ S₁ P₁ X₂ Y₂ S₂ P₂ : C.Obj}
    {f₁ : C.Hom X₁ S₁} {g₁ : C.Hom Y₁ S₁} {π₁ : C.Hom P₁ X₁} {π₂ : C.Hom P₁ Y₁}
    {f₂ : C.Hom X₂ S₂} {g₂ : C.Hom Y₂ S₂} {q₁ : C.Hom P₂ X₂} {q₂ : C.Hom P₂ Y₂}
    (h₁ : IsPullback f₁ g₁ π₁ π₂) (h₂ : IsPullback f₂ g₂ q₁ q₂)
    (eX : Iso (C := C) X₁ X₂) (eY : Iso (C := C) Y₁ Y₂) (eS : Iso (C := C) S₁ S₂)
    (hSq1 : C.comp eS.hom f₁ = C.comp f₂ eX.hom)
    (hSq2 : C.comp eS.hom g₁ = C.comp g₂ eY.hom) :
    ∃ eP : Iso (C := C) P₁ P₂,
      C.comp q₁ eP.hom = C.comp eX.hom π₁ ∧
      C.comp q₂ eP.hom = C.comp eY.hom π₂ := by
  have hInv1 : C.comp eS.inv f₂ = C.comp f₁ eX.inv := by
    calc
      C.comp eS.inv f₂
        = C.comp eS.inv (C.comp f₂ (C.id X₂)) := by rw [C.comp_id]
      _ = C.comp eS.inv (C.comp f₂ (C.comp eX.hom eX.inv)) := by rw [eX.inv_hom]
      _ = C.comp eS.inv (C.comp (C.comp f₂ eX.hom) eX.inv) := by rw [C.assoc]
      _ = C.comp eS.inv (C.comp (C.comp eS.hom f₁) eX.inv) := by rw [hSq1]
      _ = C.comp (C.comp eS.inv eS.hom) (C.comp f₁ eX.inv) := by simp only [C.assoc]
      _ = C.comp f₁ eX.inv := by rw [eS.hom_inv, C.id_comp]
  have hInv2 : C.comp eS.inv g₂ = C.comp g₁ eY.inv := by
    calc
      C.comp eS.inv g₂
        = C.comp eS.inv (C.comp g₂ (C.id Y₂)) := by rw [C.comp_id]
      _ = C.comp eS.inv (C.comp g₂ (C.comp eY.hom eY.inv)) := by rw [eY.inv_hom]
      _ = C.comp eS.inv (C.comp (C.comp g₂ eY.hom) eY.inv) := by rw [C.assoc]
      _ = C.comp eS.inv (C.comp (C.comp eS.hom g₁) eY.inv) := by rw [hSq2]
      _ = C.comp (C.comp eS.inv eS.hom) (C.comp g₁ eY.inv) := by simp only [C.assoc]
      _ = C.comp g₁ eY.inv := by rw [eS.hom_inv, C.id_comp]
  have hComm12 : C.comp f₂ (C.comp eX.hom π₁) = C.comp g₂ (C.comp eY.hom π₂) := by
    calc
      C.comp f₂ (C.comp eX.hom π₁) = C.comp (C.comp f₂ eX.hom) π₁ := (C.assoc _ _ _).symm
      _ = C.comp (C.comp eS.hom f₁) π₁ := by rw [hSq1]
      _ = C.comp eS.hom (C.comp f₁ π₁) := C.assoc _ _ _
      _ = C.comp eS.hom (C.comp g₁ π₂) := by rw [h₁.1]
      _ = C.comp (C.comp eS.hom g₁) π₂ := (C.assoc _ _ _).symm
      _ = C.comp (C.comp g₂ eY.hom) π₂ := by rw [hSq2]
      _ = C.comp g₂ (C.comp eY.hom π₂) := C.assoc _ _ _
  have hComm21 : C.comp f₁ (C.comp eX.inv q₁) = C.comp g₁ (C.comp eY.inv q₂) := by
    calc
      C.comp f₁ (C.comp eX.inv q₁) = C.comp (C.comp f₁ eX.inv) q₁ := (C.assoc _ _ _).symm
      _ = C.comp (C.comp eS.inv f₂) q₁ := by rw [hInv1]
      _ = C.comp eS.inv (C.comp f₂ q₁) := C.assoc _ _ _
      _ = C.comp eS.inv (C.comp g₂ q₂) := by rw [h₂.1]
      _ = C.comp (C.comp eS.inv g₂) q₂ := (C.assoc _ _ _).symm
      _ = C.comp (C.comp g₁ eY.inv) q₂ := by rw [hInv2]
      _ = C.comp g₁ (C.comp eY.inv q₂) := C.assoc _ _ _
  rcases h₂.2 (C.comp eX.hom π₁) (C.comp eY.hom π₂) hComm12 with ⟨hom, ⟨hh1, hh2⟩, _⟩
  rcases h₁.2 (C.comp eX.inv q₁) (C.comp eY.inv q₂) hComm21 with ⟨inv, ⟨hk1, hk2⟩, _⟩
  have hHomInv : C.comp inv hom = C.id P₁ := by
    rcases h₁.2 π₁ π₂ h₁.1 with ⟨_, _, pUniq⟩
    have hA := pUniq (C.comp inv hom)
      (by rw [← C.assoc, hk1, C.assoc, hh1, ← C.assoc, eX.hom_inv, C.id_comp])
      (by rw [← C.assoc, hk2, C.assoc, hh2, ← C.assoc, eY.hom_inv, C.id_comp])
    have hB := pUniq (C.id P₁) (C.comp_id π₁) (C.comp_id π₂)
    exact hA.trans hB.symm
  have hInvHom : C.comp hom inv = C.id P₂ := by
    rcases h₂.2 q₁ q₂ h₂.1 with ⟨_, _, qUniq⟩
    have hA := qUniq (C.comp hom inv)
      (by rw [← C.assoc, hh1, C.assoc, hk1, ← C.assoc, eX.inv_hom, C.id_comp])
      (by rw [← C.assoc, hh2, C.assoc, hk2, ← C.assoc, eY.inv_hom, C.id_comp])
    have hB := qUniq (C.id P₂) (C.comp_id q₁) (C.comp_id q₂)
    exact hA.trans hB.symm
  exact ⟨⟨hom, inv, hHomInv, hInvHom⟩, hh1, hh2⟩

private theorem isProduct_comp_right_iso {C : Category.{u, v}} {Z X₁ X₂ PX : C.Obj}
    {r₁ : C.Hom PX Z} {r₂ : C.Hom PX X₁}
    (hr : IsProduct r₁ r₂) (eX : Iso (C := C) X₁ X₂) :
    IsProduct r₁ (C.comp eX.hom r₂) := by
  intro W u v
  rcases hr u (C.comp eX.inv v) with ⟨w, ⟨hw1, hw2⟩, hwUniq⟩
  refine ⟨w, ⟨hw1, ?_⟩, ?_⟩
  · calc
      C.comp (C.comp eX.hom r₂) w = C.comp eX.hom (C.comp r₂ w) := C.assoc _ _ _
      _ = C.comp eX.hom (C.comp eX.inv v) := by rw [hw2]
      _ = v := by rw [← C.assoc, eX.inv_hom, C.id_comp]
  · intro w' hw'1 hw'2
    apply hwUniq w' hw'1
    calc
      C.comp r₂ w' = C.comp (C.id X₁) (C.comp r₂ w') := (C.id_comp _).symm
      _ = C.comp (C.comp eX.inv eX.hom) (C.comp r₂ w') := by rw [eX.hom_inv]
      _ = C.comp eX.inv (C.comp (C.comp eX.hom r₂) w') := by rw [C.assoc, C.assoc]
      _ = C.comp eX.inv v := by rw [hw'2]

private theorem isExponential_iso_of_isos {C : Category.{u, v}}
    {X₁ Y₁ E₁ P₁ X₂ Y₂ E₂ P₂ : C.Obj}
    {π₁ : C.Hom P₁ E₁} {π₂ : C.Hom P₁ X₁} {ev₁ : C.Hom P₁ Y₁}
    {q₁ : C.Hom P₂ E₂} {q₂ : C.Hom P₂ X₂} {ev₂ : C.Hom P₂ Y₂}
    (h₁ : IsExponential π₁ π₂ ev₁) (h₂ : IsExponential q₁ q₂ ev₂)
    (eX : Iso (C := C) X₁ X₂) (eY : Iso (C := C) Y₁ Y₂) :
    ∃ eE : Iso (C := C) E₁ E₂, ∃ eP : C.Hom P₁ P₂,
      C.comp q₁ eP = C.comp eE.hom π₁ ∧
      C.comp q₂ eP = C.comp eX.hom π₂ ∧
      C.comp ev₂ eP = C.comp eY.hom ev₁ := by
  have hProd₁ : IsProduct π₁ (C.comp eX.hom π₂) := isProduct_comp_right_iso h₁.1 eX
  have hProd₂ : IsProduct q₁ (C.comp eX.inv q₂) := isProduct_comp_right_iso h₂.1 eX.symm
  rcases h₂.2 π₁ (C.comp eX.hom π₂) hProd₁ (C.comp eY.hom ev₁) with
    ⟨g, ⟨gId1, hg1, hg2, hgev⟩, _⟩
  rcases h₁.2 q₁ (C.comp eX.inv q₂) hProd₂ (C.comp eY.inv ev₂) with
    ⟨k, ⟨gId2, hk1, hk2, hkev⟩, _⟩
  have hkg : C.comp k g = C.id E₁ := by
    rcases h₁.2 π₁ π₂ h₁.1 ev₁ with ⟨_, _, h1Uniq⟩
    have hk2' : C.comp π₂ (C.comp gId2 gId1) = π₂ := by
      calc
        C.comp π₂ (C.comp gId2 gId1) = C.comp (C.comp π₂ gId2) gId1 := (C.assoc _ _ _).symm
        _ = C.comp (C.comp eX.inv q₂) gId1 := by rw [hk2]
        _ = C.comp eX.inv (C.comp q₂ gId1) := C.assoc _ _ _
        _ = C.comp eX.inv (C.comp eX.hom π₂) := by rw [hg2]
        _ = π₂ := by rw [← C.assoc, eX.hom_inv, C.id_comp]
    have hkev' : C.comp ev₁ (C.comp gId2 gId1) = ev₁ := by
      calc
        C.comp ev₁ (C.comp gId2 gId1) = C.comp (C.comp ev₁ gId2) gId1 := (C.assoc _ _ _).symm
        _ = C.comp (C.comp eY.inv ev₂) gId1 := by rw [hkev]
        _ = C.comp eY.inv (C.comp ev₂ gId1) := C.assoc _ _ _
        _ = C.comp eY.inv (C.comp eY.hom ev₁) := by rw [hgev]
        _ = ev₁ := by rw [← C.assoc, eY.hom_inv, C.id_comp]
    have hA := h1Uniq (C.comp k g) (C.comp gId2 gId1)
      (by rw [← C.assoc, hk1, C.assoc, hg1, ← C.assoc]) hk2' hkev'
    have hB := h1Uniq (C.id E₁) (C.id P₁)
      (by rw [C.comp_id, C.id_comp]) (C.comp_id π₂) (C.comp_id ev₁)
    exact hA.trans hB.symm
  have hgk : C.comp g k = C.id E₂ := by
    rcases h₂.2 q₁ q₂ h₂.1 ev₂ with ⟨_, _, h2Uniq⟩
    have hg2' : C.comp q₂ (C.comp gId1 gId2) = q₂ := by
      calc
        C.comp q₂ (C.comp gId1 gId2) = C.comp (C.comp q₂ gId1) gId2 := (C.assoc _ _ _).symm
        _ = C.comp (C.comp eX.hom π₂) gId2 := by rw [hg2]
        _ = C.comp eX.hom (C.comp π₂ gId2) := C.assoc _ _ _
        _ = C.comp eX.hom (C.comp eX.inv q₂) := by rw [hk2]
        _ = q₂ := by rw [← C.assoc, eX.inv_hom, C.id_comp]
    have hgev' : C.comp ev₂ (C.comp gId1 gId2) = ev₂ := by
      calc
        C.comp ev₂ (C.comp gId1 gId2) = C.comp (C.comp ev₂ gId1) gId2 := (C.assoc _ _ _).symm
        _ = C.comp (C.comp eY.hom ev₁) gId2 := by rw [hgev]
        _ = C.comp eY.hom (C.comp ev₁ gId2) := C.assoc _ _ _
        _ = C.comp eY.hom (C.comp eY.inv ev₂) := by rw [hkev]
        _ = ev₂ := by rw [← C.assoc, eY.inv_hom, C.id_comp]
    have hA := h2Uniq (C.comp g k) (C.comp gId1 gId2)
      (by rw [← C.assoc, hg1, C.assoc, hk1, ← C.assoc]) hg2' hgev'
    have hB := h2Uniq (C.id E₂) (C.id P₂)
      (by rw [C.comp_id, C.id_comp]) (C.comp_id q₂) (C.comp_id ev₂)
    exact hA.trans hB.symm
  exact ⟨⟨g, k, hkg, hgk⟩, gId1, hg1, hg2, hgev⟩

private theorem chi_isPullback_pure {X Y : PureOb} (m₀ : PureMor X.1 Y.1)
    (mono : Mor.pi1 m₀.1 m₀.1 ≅ Mor.pi2 m₀.1 m₀.1) (hMonoPure : mono.isPure = true) :
    IsPullback (C := pureCat)
      (mkHom (X := Y) (Y := omegaPure) ⟨Mor.chi mono, Mor.chi_isPure m₀.2 hMonoPure⟩)
      truePure
      (mkHom (X := X) (Y := Y) m₀)
      (bangPure X) := by
  have hTrueReflPure : (Protop.Proof.refl Mor.true).isPure = true := by prove_pure
  refine ⟨mkHom_eq _ _ (Protop.Proof.chiComm mono) (Protop.Proof.chiComm_isPure m₀.2 hMonoPure), ?_⟩
  intro Z u v heq
  rcases Quotient.exists_rep u with ⟨u₀, rfl⟩
  rcases Quotient.exists_rep v with ⟨v₀, rfl⟩
  rcases Quotient.exact heq with ⟨pEq, hpEq⟩
  let pBang : (Mor.chi mono ∘ u₀.1) ≅ (Mor.true ∘ Mor.bang Z.1) :=
    pEq ⟫ Protop.Proof.cong (Protop.Proof.refl Mor.true) (Protop.Proof.term v₀.1 (Mor.bang Z.1))
  have hpBang : pBang.isPure = true :=
    Protop.Proof.trans_isPure hpEq
      (Protop.Proof.cong_isPure hTrueReflPure
        (Protop.Proof.term_isPure v₀.2 (Mor.bang_isPure Z.2)))
  let w₀ : PureMor Z.1 X.1 :=
    ⟨Mor.omegaOf mono u₀.1 pBang, Mor.omegaOf_isPure m₀.2 hMonoPure u₀.2 hpBang⟩
  have hm : IsMono (C := pureCat) (mkHom (X := X) (Y := Y) m₀) :=
    (isMono_iff_rep_kernelPair_eq m₀).mpr ⟨mono, hMonoPure⟩
  refine ⟨mkHom (X := Z) (Y := X) w₀, ⟨?_, ?_⟩, ?_⟩
  · exact mkHom_eq _ _ (Protop.Proof.omegaOfComm mono u₀.1 pBang)
      (Protop.Proof.omegaOfComm_isPure hMonoPure u₀.2 hpBang)
  · rcases terminal_isTerminal Z with ⟨_, hT⟩
    exact (hT _).trans (hT _).symm
  · intro w' hw1 _
    exact hm (hw1.trans
      (mkHom_eq _ _ (Protop.Proof.omegaOfComm mono u₀.1 pBang)
        (Protop.Proof.omegaOfComm_isPure hMonoPure u₀.2 hpBang)).symm)

private noncomputable def prodMapIso {E : Category.{u, v}} (T : StdTopos E) {A₁ A₂ B₁ B₂ : E.Obj}
    (eA : Iso (C := E) A₁ A₂) (eB : Iso (C := E) B₁ B₂) :
    Iso (C := E) (T.prod A₁ B₁) (T.prod A₂ B₂) where
  hom := T.prodMap eA.hom eB.hom
  inv := T.prodMap eA.inv eB.inv
  hom_inv := by rw [← T.prodMap_comp, eA.hom_inv, eB.hom_inv, T.prodMap_id]
  inv_hom := by rw [← T.prodMap_comp, eA.inv_hom, eB.inv_hom, T.prodMap_id]

private theorem eqOp_iso_nat {E : Category.{u, v}} (T : StdTopos E) {A B : E.Obj}
    (e : Iso (C := E) A B) :
    E.comp (T.eqOp B) (T.prodMap e.hom e.hom) = T.eqOp A := by
  apply T.entails_antisym
  · intro Γ σ h
    have hσ : σ = T.pair (E.comp T.fst σ) (E.comp T.snd σ) :=
      T.pair_unique (by simp) (by simp)
    have hL : T.Holds (E.comp (T.eqOp B)
        (T.pair (E.comp e.hom (E.comp T.fst σ)) (E.comp e.hom (E.comp T.snd σ)))) := by
      have hEq : E.comp (T.prodMap e.hom e.hom) σ =
          T.pair (E.comp e.hom (E.comp T.fst σ)) (E.comp e.hom (E.comp T.snd σ)) := by
        calc
          E.comp (T.prodMap e.hom e.hom) σ
            = E.comp (T.prodMap e.hom e.hom) (T.pair (E.comp T.fst σ) (E.comp T.snd σ)) := by
                rw [← hσ]
          _ = T.pair (E.comp e.hom (E.comp T.fst σ)) (E.comp e.hom (E.comp T.snd σ)) :=
                T.prodMap_pair _ _ _ _
      rwa [E.assoc, hEq] at h
    have hMonoEq : E.comp T.fst σ = E.comp T.snd σ :=
      iso_isMono e ((T.eq_holds_iff _ _).mp hL)
    have hσ' : σ = T.pair (E.comp T.fst σ) (E.comp T.fst σ) := by
      simpa [hMonoEq] using hσ
    calc
      E.comp (T.eqOp A) σ = E.comp (T.eqOp A) (T.pair (E.comp T.fst σ) (E.comp T.fst σ)) := by
          rw [← hσ']
      _ = E.comp T.trueMor (T.bang Γ) := (T.eq_holds_iff _ _).mpr rfl
  · intro Γ σ h
    have hσ : σ = T.pair (E.comp T.fst σ) (E.comp T.snd σ) :=
      T.pair_unique (by simp) (by simp)
    have hR : T.Holds (E.comp (T.eqOp A) (T.pair (E.comp T.fst σ) (E.comp T.snd σ))) := by
      rwa [← hσ]
    have hEq : E.comp T.fst σ = E.comp T.snd σ := (T.eq_holds_iff _ _).mp hR
    have hPairEq : E.comp (T.prodMap e.hom e.hom) σ =
        T.pair (E.comp e.hom (E.comp T.fst σ)) (E.comp e.hom (E.comp T.fst σ)) := by
      calc
        E.comp (T.prodMap e.hom e.hom) σ
          = E.comp (T.prodMap e.hom e.hom) (T.pair (E.comp T.fst σ) (E.comp T.snd σ)) := by
              rw [← hσ]
        _ = T.pair (E.comp e.hom (E.comp T.fst σ)) (E.comp e.hom (E.comp T.snd σ)) :=
              T.prodMap_pair _ _ _ _
        _ = T.pair (E.comp e.hom (E.comp T.fst σ)) (E.comp e.hom (E.comp T.fst σ)) := by
              rw [hEq]
    rw [E.assoc, hPairEq]
    exact (T.eq_holds_iff _ _).mpr rfl

private theorem allOp_reindex_iso {E : Category.{u, v}} (T : StdTopos E)
    {Γ X₁ X₂ : E.Obj} (e : Iso (C := E) X₁ X₂)
    (ψ : E.Hom (T.prod Γ X₂) T.omega) :
    E.comp (T.allOp X₁) (T.curry (E.comp ψ (T.prodMap (E.id Γ) e.hom))) =
      E.comp (T.allOp X₂) (T.curry ψ) := by
  apply T.entails_antisym
  · intro Δ σ h
    have hAll : ∀ {Δ' : E.Obj} (τ : E.Hom Δ' Δ) (x : E.Hom Δ' X₁),
        T.Holds (E.comp (E.comp ψ (T.prodMap (E.id Γ) e.hom)) (T.pair (E.comp σ τ) x)) :=
      (T.all_comp_holds_iff (E.comp ψ (T.prodMap (E.id Γ) e.hom)) σ).mp h
    refine (T.all_comp_holds_iff ψ σ).mpr ?_
    intro Δ' τ x₂
    have h1 := hAll τ (E.comp e.inv x₂)
    have hEqPair : E.comp (T.prodMap (E.id Γ) e.hom) (T.pair (E.comp σ τ) (E.comp e.inv x₂)) =
        T.pair (E.comp σ τ) x₂ := by
      rw [T.prodMap_pair, E.id_comp, ← E.assoc, e.inv_hom, E.id_comp]
    rwa [E.assoc, hEqPair] at h1
  · intro Δ σ h
    have hAll : ∀ {Δ' : E.Obj} (τ : E.Hom Δ' Δ) (x : E.Hom Δ' X₂),
        T.Holds (E.comp ψ (T.pair (E.comp σ τ) x)) :=
      (T.all_comp_holds_iff ψ σ).mp h
    refine (T.all_comp_holds_iff (E.comp ψ (T.prodMap (E.id Γ) e.hom)) σ).mpr ?_
    intro Δ' τ x₁
    have hEqPair : E.comp (T.prodMap (E.id Γ) e.hom) (T.pair (E.comp σ τ) x₁) =
        T.pair (E.comp σ τ) (E.comp e.hom x₁) := by
      rw [T.prodMap_pair, E.id_comp]
    rw [E.assoc, hEqPair]
    exact hAll τ (E.comp e.hom x₁)

end Helpers

-- ============================================================
-- 2. Single-functor internal-logic & impredicative image bridge
-- ============================================================

section InternalLogicBridge

private theorem logicalFunctor_classifier_data {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) :
    ∃ (tIso : Iso (C := E) (F.obj topPure) T.top)
      (ωIso : Iso (C := E) (F.obj omegaPure) T.omega),
      IsPullback ωIso.hom T.trueMor (F.map truePure) tIso.hom ∧
      ∀ ω' : Iso (C := E) (F.obj omegaPure) T.omega,
        IsPullback ω'.hom T.trueMor (F.map truePure) tIso.hom → ω' = ωIso :=
  isClassifier_iso_unique
    (F.preserves_classifier classifier_isSubobjectClassifier)
    T.classifier_isClassifier

noncomputable def topIso {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) : Iso (C := E) (F.obj topPure) T.top :=
  Classical.choose (logicalFunctor_classifier_data T F)

noncomputable def omegaIso {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) : Iso (C := E) (F.obj omegaPure) T.omega :=
  Classical.choose (Classical.choose_spec (logicalFunctor_classifier_data T F))

theorem omegaIso_isPullback {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) :
    IsPullback (omegaIso T F).hom T.trueMor (F.map truePure) (topIso T F).hom :=
  (Classical.choose_spec (Classical.choose_spec (logicalFunctor_classifier_data T F))).1

theorem omegaIso_comm {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) :
    E.comp (omegaIso T F).hom (F.map truePure) = E.comp T.trueMor (topIso T F).hom :=
  (omegaIso_isPullback T F).1

private theorem prodIso_exists {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X Y : PureOb) :
    ∃ e : Iso (C := E) (F.obj (prodPure X Y)) (T.prod (F.obj X) (F.obj Y)),
      E.comp (T.fst (X := F.obj X) (Y := F.obj Y)) e.hom = F.map (fstPure (X := X) (Y := Y)) ∧
      E.comp (T.snd (X := F.obj X) (Y := F.obj Y)) e.hom = F.map (sndPure (X := X) (Y := Y)) := by
  have hF : IsProduct (C := E)
      (F.map (fstPure (X := X) (Y := Y))) (F.map (sndPure (X := X) (Y := Y))) :=
    F.preserves_product terminal_isTerminal (prod_isProduct X Y)
  rcases isProduct_unique_iso hF (T.prod_isProduct (F.obj X) (F.obj Y)) with
    ⟨e, he1, he2, _⟩
  exact ⟨e, he1, he2⟩

noncomputable def prodIso {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X Y : PureOb) :
    Iso (C := E) (F.obj (prodPure X Y)) (T.prod (F.obj X) (F.obj Y)) :=
  Classical.choose (prodIso_exists T F X Y)

theorem prodIso_fst {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X Y : PureOb) :
    E.comp (T.fst (X := F.obj X) (Y := F.obj Y)) (prodIso T F X Y).hom =
      F.map (fstPure (X := X) (Y := Y)) :=
  (Classical.choose_spec (prodIso_exists T F X Y)).1

theorem prodIso_snd {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X Y : PureOb) :
    E.comp (T.snd (X := F.obj X) (Y := F.obj Y)) (prodIso T F X Y).hom =
      F.map (sndPure (X := X) (Y := Y)) :=
  (Classical.choose_spec (prodIso_exists T F X Y)).2

theorem prodIso_pair {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {Z X Y : PureOb}
    (u : PureMor Z.1 X.1) (v : PureMor Z.1 Y.1) :
    E.comp (prodIso T F X Y).hom (F.map (pairPure u v)) =
      T.pair (F.map (mkHom (X := Z) (Y := X) u)) (F.map (mkHom (X := Z) (Y := Y) v)) := by
  apply T.pair_unique
  · have h1 : pureCat.comp (fstPure (X := X) (Y := Y)) (pairPure u v) = mkHom (X := Z) (Y := X) u :=
      mkHom_eq _ _ (Protop.Proof.pair1 u.1 v.1) (Protop.Proof.pair1_isPure u.2 v.2)
    rw [← E.assoc, prodIso_fst, ← F.map_comp, h1, T.pair_fst]
  · have h2 : pureCat.comp (sndPure (X := X) (Y := Y)) (pairPure u v) = mkHom (X := Z) (Y := Y) v :=
      mkHom_eq _ _ (Protop.Proof.pair2 u.1 v.1) (Protop.Proof.pair2_isPure u.2 v.2)
    rw [← E.assoc, prodIso_snd, ← F.map_comp, h2, T.pair_snd]

theorem logicalFunctor_chi_iso {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {X Y : PureOb} (m₀ : PureMor X.1 Y.1)
    (mono : Mor.pi1 m₀.1 m₀.1 ≅ Mor.pi2 m₀.1 m₀.1) (hMonoPure : mono.isPure = true)
    {X' Y' : E.Obj} (eX : Iso (C := E) (F.obj X) X') (eY : Iso (C := E) (F.obj Y) Y')
    (m' : E.Hom X' Y') (hm' : IsMono m')
    (hSq : E.comp eY.hom (F.map (mkHom (X := X) (Y := Y) m₀)) = E.comp m' eX.hom) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := Y) (Y := omegaPure) ⟨Mor.chi mono, Mor.chi_isPure m₀.2 hMonoPure⟩)) =
      E.comp (T.chi m' hm') eY.hom := by
  let mPure := mkHom (X := X) (Y := Y) m₀
  let chiPure := mkHom (X := Y) (Y := omegaPure) ⟨Mor.chi mono, Mor.chi_isPure m₀.2 hMonoPure⟩
  have hPbPure : IsPullback (C := pureCat) chiPure truePure mPure (bangPure X) :=
    chi_isPullback_pure m₀ mono hMonoPure
  have hPbF : IsPullback (F.map chiPure) (F.map truePure) (F.map mPure) (F.map (bangPure X)) :=
    F.preserves_pullback hPbPure
  have hPbL : IsPullback (E.comp (omegaIso T F).hom (F.map chiPure)) T.trueMor
      (F.map mPure) (T.bang (F.obj X)) := by
    have hPaste := isPullback_symm (isPullback_pasting_comp
      (isPullback_symm hPbF) (isPullback_symm (omegaIso_isPullback T F)))
    have hB : E.comp (topIso T F).hom (F.map (bangPure X)) = T.bang (F.obj X) :=
      T.bang_unique _
    simpa [hB] using hPaste
  have hPbSq : IsPullback eY.hom m' (F.map mPure) eX.hom :=
    isPullback_of_iso_square eX eY hSq
  have hPbR : IsPullback (E.comp (T.chi m' hm') eY.hom) T.trueMor
      (F.map mPure) (T.bang (F.obj X)) := by
    have hPaste := isPullback_symm (isPullback_pasting_comp
      (isPullback_symm hPbSq) (isPullback_symm (T.chi_isPullback m' hm')))
    have hB : E.comp (T.bang X') eX.hom = T.bang (F.obj X) := T.bang_unique _
    simpa [hB] using hPaste
  have hLChi := T.chi_unique (F.map mPure)
    (F.preserves_mono ((isMono_iff_rep_kernelPair_eq m₀).mpr ⟨mono, hMonoPure⟩))
    _ _ hPbL
  have hRChi := T.chi_unique (F.map mPure)
    (F.preserves_mono ((isMono_iff_rep_kernelPair_eq m₀).mpr ⟨mono, hMonoPure⟩))
    _ _ hPbR
  exact hLChi.trans hRChi.symm

theorem logicalFunctor_eqOp {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X : PureOb) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := prodPure X X) (Y := omegaPure) ⟨eqOp X.1, eqOp_isPure X.2⟩)) =
      E.comp (T.eqOp (F.obj X)) (prodIso T F X X).hom := by
  let d₀ : PureMor X.1 (prodPure X X).1 :=
    ⟨diag X.1, Mor.pair_isPure (Mor.id_isPure X.2) (Mor.id_isPure X.2)⟩
  have hSq : E.comp (prodIso T F X X).hom (F.map (mkHom (X := X) (Y := prodPure X X) d₀)) =
      E.comp (T.diag (F.obj X)) (Iso.refl (C := E) (F.obj X)).hom := by
    dsimp [Iso.refl]
    rw [E.comp_id]
    calc
      E.comp (prodIso T F X X).hom (F.map (mkHom (X := X) (Y := prodPure X X) d₀))
        = T.pair (F.map (pureCat.id X)) (F.map (pureCat.id X)) := by
          change E.comp (prodIso T F X X).hom
              (F.map (pairPure ⟨Mor.id, Mor.id_isPure X.2⟩ ⟨Mor.id, Mor.id_isPure X.2⟩)) =
            T.pair (F.map (mkHom (X := X) (Y := X) ⟨Mor.id, Mor.id_isPure X.2⟩))
              (F.map (mkHom (X := X) (Y := X) ⟨Mor.id, Mor.id_isPure X.2⟩))
          exact prodIso_pair T F ⟨Mor.id, Mor.id_isPure X.2⟩ ⟨Mor.id, Mor.id_isPure X.2⟩
      _ = T.pair (E.id (F.obj X)) (E.id (F.obj X)) := by rw [F.map_id]
  exact logicalFunctor_chi_iso T F d₀ (diagMono X.1) (diagMono_isPure X.2)
    (Iso.refl (F.obj X)) (prodIso T F X X) (T.diag (F.obj X)) (T.diag_isMono (F.obj X)) hSq

theorem logicalFunctor_eq {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {Γ X : PureOb} (t u : PureMor Γ.1 X.1) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := Γ) (Y := omegaPure) ⟨t.1 =ₜ u.1, eq_isPure t.2 u.2⟩)) =
      E.comp (T.eqOp (F.obj X))
        (T.pair (F.map (mkHom (X := Γ) (Y := X) t)) (F.map (mkHom (X := Γ) (Y := X) u))) := by
  let ptu : pureCat.Hom Γ (prodPure X X) := pairPure t u
  have hComp : mkHom (X := Γ) (Y := omegaPure) ⟨t.1 =ₜ u.1, eq_isPure t.2 u.2⟩ =
      pureCat.comp (mkHom (X := prodPure X X) (Y := omegaPure) ⟨eqOp X.1, eqOp_isPure X.2⟩) ptu := rfl
  rw [hComp, F.map_comp, ← E.assoc, logicalFunctor_eqOp, E.assoc, prodIso_pair]

theorem logicalFunctor_andOp {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨andOp, andOp_isPure⟩)) =
      E.comp T.andOp (E.comp (prodMapIso T (omegaIso T F) (omegaIso T F)).hom
        (prodIso T F omegaPure omegaPure).hom) := by
  let tp₀ : PureMor topPure.1 (prodPure omegaPure omegaPure).1 := ⟨truePair, truePair_isPure⟩
  let eProd := Iso.trans (prodIso T F omegaPure omegaPure) (prodMapIso T (omegaIso T F) (omegaIso T F))
  have hTp : mkHom (X := topPure) (Y := prodPure omegaPure omegaPure) tp₀ =
      pairPure ⟨Mor.true, Mor.true_isPure⟩ ⟨Mor.true, Mor.true_isPure⟩ := rfl
  have hSq : E.comp eProd.hom (F.map (mkHom (X := topPure) (Y := prodPure omegaPure omegaPure) tp₀)) =
      E.comp T.truePair (topIso T F).hom := by
    dsimp [eProd, Iso.trans, prodMapIso]
    rw [hTp, E.assoc, prodIso_pair, T.prodMap_pair,
      show mkHom (X := topPure) (Y := omegaPure) ⟨Mor.true, Mor.true_isPure⟩ = truePure from rfl,
      omegaIso_comm, ← T.pair_comp]
    rfl
  simpa [eProd, Iso.trans, E.assoc] using
    logicalFunctor_chi_iso T F tp₀ truePairMono truePairMono_isPure
      (topIso T F) eProd T.truePair T.truePair_isMono hSq

theorem logicalFunctor_impOp {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨impOp, impOp_isPure⟩)) =
      E.comp T.impOp (E.comp (prodMapIso T (omegaIso T F) (omegaIso T F)).hom
        (prodIso T F omegaPure omegaPure).hom) := by
  let π₁ := F.map (fstPure (X := omegaPure) (Y := omegaPure))
  let andF := F.map (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨andOp, andOp_isPure⟩)
  have hImpDecomp :
      mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨impOp, impOp_isPure⟩ =
      pureCat.comp
        (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨eqOp Ob.omega, eqOp_isPure Ob.omega_isPure⟩)
        (pairPure ⟨andOp, andOp_isPure⟩ ⟨Mor.fst, Mor.fst_isPure Ob.omega_isPure Ob.omega_isPure⟩) := rfl
  have hPair : E.comp (prodIso T F omegaPure omegaPure).hom
      (F.map (pairPure ⟨andOp, andOp_isPure⟩ ⟨Mor.fst, Mor.fst_isPure Ob.omega_isPure Ob.omega_isPure⟩)) =
      T.pair andF π₁ := prodIso_pair T F _ _
  calc
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨impOp, impOp_isPure⟩))
      = E.comp (E.comp (omegaIso T F).hom
          (F.map (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure)
            ⟨eqOp Ob.omega, eqOp_isPure Ob.omega_isPure⟩)))
          (F.map (pairPure ⟨andOp, andOp_isPure⟩ ⟨Mor.fst, Mor.fst_isPure Ob.omega_isPure Ob.omega_isPure⟩)) := by
        rw [hImpDecomp, F.map_comp, ← E.assoc]
    _ = E.comp (T.eqOp (F.obj omegaPure)) (T.pair andF π₁) := by
        rw [show mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure)
            ⟨eqOp Ob.omega, eqOp_isPure Ob.omega_isPure⟩ =
            mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure)
              ⟨eqOp omegaPure.1, eqOp_isPure omegaPure.2⟩ from rfl,
          logicalFunctor_eqOp, E.assoc, hPair]
    _ = E.comp (E.comp (T.eqOp T.omega) (prodMapIso T (omegaIso T F) (omegaIso T F)).hom)
          (T.pair andF π₁) := by
        rw [show (prodMapIso T (omegaIso T F) (omegaIso T F)).hom =
          T.prodMap (omegaIso T F).hom (omegaIso T F).hom from rfl,
          eqOp_iso_nat T (omegaIso T F)]
    _ = E.comp (T.eqOp T.omega)
          (T.pair (E.comp (omegaIso T F).hom andF) (E.comp (omegaIso T F).hom π₁)) := by
        rw [E.assoc]
        dsimp [prodMapIso]
        rw [T.prodMap_pair]
    _ = E.comp (T.eqOp T.omega)
          (E.comp (T.pair T.andOp T.fst)
            (E.comp (prodMapIso T (omegaIso T F) (omegaIso T F)).hom (prodIso T F omegaPure omegaPure).hom)) := by
        have hAnd : E.comp (omegaIso T F).hom andF =
            E.comp T.andOp (E.comp (prodMapIso T (omegaIso T F) (omegaIso T F)).hom
              (prodIso T F omegaPure omegaPure).hom) := logicalFunctor_andOp T F
        have hFst : E.comp (omegaIso T F).hom π₁ =
            E.comp T.fst (E.comp (prodMapIso T (omegaIso T F) (omegaIso T F)).hom
              (prodIso T F omegaPure omegaPure).hom) := by
          dsimp [prodMapIso, π₁]
          rw [← prodIso_fst T F omegaPure omegaPure, ← E.assoc T.fst, T.prodMap_fst, E.assoc]
        rw [T.pair_comp, ← hAnd, ← hFst]
    _ = E.comp T.impOp
          (E.comp (prodMapIso T (omegaIso T F) (omegaIso T F)).hom (prodIso T F omegaPure omegaPure).hom) := by
        rw [← E.assoc, StdTopos.impOp]

theorem logicalFunctor_imp {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {Γ : PureOb} (φ ψ : PureMor Γ.1 Ob.omega) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := Γ) (Y := omegaPure) ⟨φ.1 ⇒ₜ ψ.1, imp_isPure φ.2 ψ.2⟩)) =
      E.comp T.impOp
        (T.pair (E.comp (omegaIso T F).hom (F.map (mkHom (X := Γ) (Y := omegaPure) φ)))
                (E.comp (omegaIso T F).hom (F.map (mkHom (X := Γ) (Y := omegaPure) ψ)))) := by
  have hImp : mkHom (X := Γ) (Y := omegaPure) ⟨φ.1 ⇒ₜ ψ.1, imp_isPure φ.2 ψ.2⟩ =
      pureCat.comp (mkHom (X := prodPure omegaPure omegaPure) (Y := omegaPure) ⟨impOp, impOp_isPure⟩)
        (pairPure φ ψ) := rfl
  rw [hImp, F.map_comp, ← E.assoc, logicalFunctor_impOp, E.assoc, E.assoc, prodIso_pair]
  dsimp [prodMapIso]
  rw [T.prodMap_pair]

private theorem expOmegaIso_exists {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X : PureOb) :
    ∃ eE : Iso (C := E) (F.obj (expPure omegaPure X)) (T.exp T.omega (F.obj X)),
      ∃ eP : E.Hom (F.obj (prodPure (expPure omegaPure X) X)) (T.prod (T.exp T.omega (F.obj X)) (F.obj X)),
        E.comp (T.fst (X := T.exp T.omega (F.obj X)) (Y := F.obj X)) eP =
          E.comp eE.hom (F.map (fstPure (X := expPure omegaPure X) (Y := X))) ∧
        E.comp (T.snd (X := T.exp T.omega (F.obj X)) (Y := F.obj X)) eP =
          E.comp (Iso.refl (C := E) (F.obj X)).hom (F.map (sndPure (X := expPure omegaPure X) (Y := X))) ∧
        E.comp (T.eval (X := F.obj X) (Y := T.omega)) eP =
          E.comp (omegaIso T F).hom (F.map (evalPure (X := X) (Y := omegaPure))) :=
  isExponential_iso_of_isos
    (F.preserves_exponential (exp_isExponential X omegaPure))
    (T.exp_isExponential (X := F.obj X) (Y := T.omega))
    (Iso.refl (C := E) (F.obj X))
    (omegaIso T F)

noncomputable def expOmegaIso {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X : PureOb) :
    Iso (C := E) (F.obj (expPure omegaPure X)) (T.exp T.omega (F.obj X)) :=
  Classical.choose (expOmegaIso_exists T F X)

private theorem expOmegaIso_eval_eq {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X : PureOb) :
    E.comp (T.eval (X := F.obj X) (Y := T.omega))
        (E.comp (T.prodMap (expOmegaIso T F X).hom (E.id (F.obj X)))
          (prodIso T F (expPure omegaPure X) X).hom) =
      E.comp (omegaIso T F).hom (F.map (evalPure (X := X) (Y := omegaPure))) := by
  rcases Classical.choose_spec (expOmegaIso_exists T F X) with ⟨eP, hp1, hp2, hev⟩
  have hPEq : eP =
      E.comp (T.prodMap (expOmegaIso T F X).hom (E.id (F.obj X)))
        (prodIso T F (expPure omegaPure X) X).hom := by
    apply T.pair_unique
    · dsimp [expOmegaIso]
      rw [hp1, ← E.assoc, T.prodMap_fst, E.assoc, prodIso_fst]
    · dsimp [Iso.refl] at hp2
      rw [hp2, E.id_comp, ← E.assoc, T.prodMap_snd, E.id_comp, prodIso_snd]
  rw [← hPEq]
  exact hev

theorem expOmegaIso_curry {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {Γ X : PureOb} (φ : PureMor (prodPure Γ X).1 Ob.omega) :
    E.comp (expOmegaIso T F X).hom
        (F.map (mkHom (X := Γ) (Y := expPure omegaPure X) ⟨Mor.curry φ.1, Mor.curry_isPure φ.2⟩)) =
      T.curry (E.comp (E.comp (omegaIso T F).hom (F.map (mkHom (X := prodPure Γ X) (Y := omegaPure) φ)))
        (prodIso T F Γ X).inv) := by
  apply T.curry_unique
  let g₀ : PureMor Γ.1 (expPure omegaPure X).1 := ⟨Mor.curry φ.1, Mor.curry_isPure φ.2⟩
  let σ : pureCat.Hom (prodPure Γ X) (prodPure (expPure omegaPure X) X) :=
    mkHom ⟨Mor.pair (g₀.1 ∘ Mor.fst) Mor.snd,
      Mor.pair_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Γ.2 X.2)) (Mor.snd_isPure Γ.2 X.2)⟩
  have hPairFst : pureCat.comp (fstPure (X := expPure omegaPure X) (Y := X)) σ =
      pureCat.comp (mkHom (X := Γ) (Y := expPure omegaPure X) g₀) (fstPure (X := Γ) (Y := X)) :=
    mkHom_eq _ _ (Protop.Proof.pair1 (g₀.1 ∘ Mor.fst) Mor.snd)
      (Protop.Proof.pair1_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Γ.2 X.2)) (Mor.snd_isPure Γ.2 X.2))
  have hPairSnd : pureCat.comp (sndPure (X := expPure omegaPure X) (Y := X)) σ =
      sndPure (X := Γ) (Y := X) :=
    mkHom_eq _ _ (Protop.Proof.pair2 (g₀.1 ∘ Mor.fst) Mor.snd)
      (Protop.Proof.pair2_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Γ.2 X.2)) (Mor.snd_isPure Γ.2 X.2))
  have hPairComm : E.comp (prodIso T F (expPure omegaPure X) X).hom (F.map σ) =
      E.comp (T.prodMap (F.map (mkHom (X := Γ) (Y := expPure omegaPure X) g₀)) (E.id (F.obj X)))
        (prodIso T F Γ X).hom := by
    apply T.pair_unique
    · rw [← E.assoc, prodIso_fst, ← F.map_comp, hPairFst,
        F.map_comp, ← E.assoc, T.prodMap_fst, E.assoc, prodIso_fst]
    · rw [← E.assoc, prodIso_snd, ← F.map_comp, hPairSnd,
        ← E.assoc, T.prodMap_snd, E.id_comp, prodIso_snd]
  have hBeta : pureCat.comp (evalPure (X := X) (Y := omegaPure)) σ =
      mkHom (X := prodPure Γ X) (Y := omegaPure) φ :=
    mkHom_eq _ _ (Protop.Proof.curryEval φ.1)
      (Protop.Proof.curryEval_isPure φ.2
        (Protop.Proof.term_isPure
          (Mor.comp_isPure (Mor.bang_isPure (expPure omegaPure X).2)
            (Mor.comp_isPure g₀.2 (Mor.fst_isPure Γ.2 X.2)))
          (Mor.comp_isPure (Mor.bang_isPure X.2) (Mor.snd_isPure Γ.2 X.2))))
  calc
    E.comp T.eval (T.prodMap (E.comp (expOmegaIso T F X).hom (F.map (mkHom (X := Γ) (Y := expPure omegaPure X) g₀))) (E.id (F.obj X)))
      = E.comp T.eval
          (E.comp (T.prodMap (expOmegaIso T F X).hom (E.id (F.obj X)))
            (T.prodMap (F.map (mkHom (X := Γ) (Y := expPure omegaPure X) g₀)) (E.id (F.obj X)))) := by
        rw [← T.prodMap_comp, E.id_comp]
    _ = E.comp (E.comp T.eval (T.prodMap (expOmegaIso T F X).hom (E.id (F.obj X))))
          (E.comp (E.comp (prodIso T F (expPure omegaPure X) X).hom (F.map σ)) (prodIso T F Γ X).inv) := by
        rw [E.assoc, hPairComm, E.assoc, (prodIso T F Γ X).inv_hom, E.comp_id]
    _ = E.comp (E.comp (omegaIso T F).hom (F.map (evalPure (X := X) (Y := omegaPure))))
          (E.comp (F.map σ) (prodIso T F Γ X).inv) := by
        have hEv := expOmegaIso_eval_eq T F X
        calc
          E.comp (E.comp T.eval (T.prodMap (expOmegaIso T F X).hom (E.id (F.obj X))))
              (E.comp (E.comp (prodIso T F (expPure omegaPure X) X).hom (F.map σ)) (prodIso T F Γ X).inv)
            = E.comp (E.comp T.eval (E.comp (T.prodMap (expOmegaIso T F X).hom (E.id (F.obj X)))
                (prodIso T F (expPure omegaPure X) X).hom))
                (E.comp (F.map σ) (prodIso T F Γ X).inv) := by
              simp only [E.assoc]
          _ = E.comp (E.comp (omegaIso T F).hom (F.map (evalPure (X := X) (Y := omegaPure))))
                (E.comp (F.map σ) (prodIso T F Γ X).inv) := by rw [hEv]
    _ = E.comp (E.comp (omegaIso T F).hom (F.map (mkHom (X := prodPure Γ X) (Y := omegaPure) φ))) (prodIso T F Γ X).inv := by
        calc
          E.comp (E.comp (omegaIso T F).hom (F.map (evalPure (X := X) (Y := omegaPure))))
              (E.comp (F.map σ) (prodIso T F Γ X).inv)
            = E.comp (omegaIso T F).hom
                (E.comp (E.comp (F.map (evalPure (X := X) (Y := omegaPure))) (F.map σ))
                  (prodIso T F Γ X).inv) := by simp only [E.assoc]
          _ = E.comp (omegaIso T F).hom
                (E.comp (F.map (mkHom (X := prodPure Γ X) (Y := omegaPure) φ)) (prodIso T F Γ X).inv) := by
              rw [← F.map_comp, hBeta]
          _ = E.comp (E.comp (omegaIso T F).hom
                (F.map (mkHom (X := prodPure Γ X) (Y := omegaPure) φ))) (prodIso T F Γ X).inv :=
              (E.assoc _ _ _).symm

theorem logicalFunctor_forallOp {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) (X : PureOb) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := expPure omegaPure X) (Y := omegaPure) ⟨forallOp X.1, forallOp_isPure X.2⟩)) =
      E.comp (T.allOp (F.obj X)) (expOmegaIso T F X).hom := by
  let ΩX := expPure omegaPure X
  let tTop : PureMor (prodPure topPure X).1 Ob.omega :=
    ⟨Mor.true ∘ Mor.bang (Ob.top ×ₜ X.1),
      Mor.comp_isPure Mor.true_isPure (Mor.bang_isPure (prodPure topPure X).2)⟩
  have hAllTrueF :
      E.comp (expOmegaIso T F X).hom
        (F.map (mkHom (X := topPure) (Y := ΩX) ⟨allTrue X.1, allTrue_isPure X.2⟩)) =
      E.comp (T.allTrue (F.obj X)) (topIso T F).hom := by
    have hCurry := expOmegaIso_curry T F tTop
    have htTop : mkHom (X := prodPure topPure X) (Y := omegaPure) tTop =
        pureCat.comp truePure (bangPure (prodPure topPure X)) := rfl
    have hRight : E.comp (E.comp (omegaIso T F).hom
          (F.map (mkHom (X := prodPure topPure X) (Y := omegaPure) tTop)))
        (prodIso T F topPure X).inv =
        E.comp T.trueMor (T.bang (T.prod (F.obj topPure) (F.obj X))) := by
      rw [htTop, F.map_comp]
      calc
        E.comp (E.comp (omegaIso T F).hom (E.comp (F.map truePure) (F.map (bangPure (prodPure topPure X)))))
            (prodIso T F topPure X).inv
          = E.comp (E.comp (E.comp (omegaIso T F).hom (F.map truePure))
              (F.map (bangPure (prodPure topPure X)))) (prodIso T F topPure X).inv := by
            simp only [E.assoc]
        _ = E.comp (E.comp (E.comp T.trueMor (topIso T F).hom)
              (F.map (bangPure (prodPure topPure X)))) (prodIso T F topPure X).inv := by
            rw [omegaIso_comm]
        _ = E.comp T.trueMor
              (E.comp (E.comp (topIso T F).hom (F.map (bangPure (prodPure topPure X))))
                (prodIso T F topPure X).inv) := by
            simp only [E.assoc]
        _ = E.comp T.trueMor (T.bang (T.prod (F.obj topPure) (F.obj X))) := by
            rw [T.bang_unique (E.comp (E.comp (topIso T F).hom (F.map (bangPure (prodPure topPure X))))
              (prodIso T F topPure X).inv)]
    rw [show mkHom (X := topPure) (Y := ΩX) ⟨allTrue X.1, allTrue_isPure X.2⟩ =
        mkHom (X := topPure) (Y := expPure omegaPure X) ⟨Mor.curry tTop.1, Mor.curry_isPure tTop.2⟩ from rfl,
      hCurry, hRight, StdTopos.allTrue, T.curry_comp, E.assoc T.trueMor, T.bang_comp]
  let allBangMor : PureMor ΩX.1 ΩX.1 :=
    ⟨allTrue X.1 ∘ Mor.bang ΩX.1, Mor.comp_isPure (allTrue_isPure X.2) (Mor.bang_isPure ΩX.2)⟩
  have hForallDecomp : mkHom (X := ΩX) (Y := omegaPure) ⟨forallOp X.1, forallOp_isPure X.2⟩ =
      pureCat.comp
        (mkHom (X := prodPure ΩX ΩX) (Y := omegaPure) ⟨eqOp ΩX.1, eqOp_isPure ΩX.2⟩)
        (pairPure ⟨Mor.id, Mor.id_isPure ΩX.2⟩ allBangMor) := rfl
  let allF : E.Hom (F.obj ΩX) (F.obj ΩX) := F.map (mkHom (X := ΩX) (Y := ΩX) allBangMor)
  have hPairF : E.comp (prodIso T F ΩX ΩX).hom
      (F.map (pairPure ⟨Mor.id, Mor.id_isPure ΩX.2⟩ allBangMor)) =
      T.pair (E.id (F.obj ΩX)) allF := by
    rw [prodIso_pair, show mkHom (X := ΩX) (Y := ΩX) ⟨Mor.id, Mor.id_isPure ΩX.2⟩ = pureCat.id ΩX from rfl,
      F.map_id]
  have hAllEq : E.comp (expOmegaIso T F X).hom allF =
      E.comp (E.comp (T.allTrue (F.obj X)) (T.bang (T.exp T.omega (F.obj X))))
        (expOmegaIso T F X).hom := by
    dsimp [allF]
    rw [show mkHom (X := ΩX) (Y := ΩX) allBangMor =
        pureCat.comp (mkHom (X := topPure) (Y := ΩX) ⟨allTrue X.1, allTrue_isPure X.2⟩) (bangPure ΩX) from rfl,
      F.map_comp, ← E.assoc, hAllTrueF, E.assoc,
      T.bang_unique (E.comp (topIso T F).hom (F.map (bangPure ΩX))), E.assoc, T.bang_comp]
  calc
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := ΩX) (Y := omegaPure) ⟨forallOp X.1, forallOp_isPure X.2⟩))
      = E.comp (E.comp (omegaIso T F).hom
          (F.map (mkHom (X := prodPure ΩX ΩX) (Y := omegaPure) ⟨eqOp ΩX.1, eqOp_isPure ΩX.2⟩)))
          (F.map (pairPure ⟨Mor.id, Mor.id_isPure ΩX.2⟩ allBangMor)) := by
        rw [hForallDecomp, F.map_comp, ← E.assoc]
    _ = E.comp (T.eqOp (F.obj ΩX)) (T.pair (E.id (F.obj ΩX)) allF) := by
        rw [logicalFunctor_eqOp, E.assoc, hPairF]
    _ = E.comp (E.comp (T.eqOp (T.exp T.omega (F.obj X)))
          (T.prodMap (expOmegaIso T F X).hom (expOmegaIso T F X).hom))
          (T.pair (E.id (F.obj ΩX)) allF) := by
        rw [eqOp_iso_nat T (expOmegaIso T F X)]
    _ = E.comp (T.eqOp (T.exp T.omega (F.obj X)))
          (T.pair (E.comp (E.id (T.exp T.omega (F.obj X))) (expOmegaIso T F X).hom)
            (E.comp (expOmegaIso T F X).hom allF)) := by
        rw [E.assoc, T.prodMap_pair, E.comp_id, E.id_comp]
    _ = E.comp (T.eqOp (T.exp T.omega (F.obj X)))
          (E.comp (T.pair (E.id (T.exp T.omega (F.obj X))) (E.comp (T.allTrue (F.obj X)) (T.bang _)))
            (expOmegaIso T F X).hom) := by
        rw [T.pair_comp, hAllEq]
    _ = E.comp (T.allOp (F.obj X)) (expOmegaIso T F X).hom := by
        rw [← E.assoc, StdTopos.allOp]

theorem logicalFunctor_forall {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {Γ X : PureOb} (φ : PureMor (prodPure Γ X).1 Ob.omega) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := Γ) (Y := omegaPure) ⟨forallₜ φ.1, forallₜ_isPure φ.2⟩)) =
      E.comp (T.allOp (F.obj X))
        (T.curry (E.comp (E.comp (omegaIso T F).hom
          (F.map (mkHom (X := prodPure Γ X) (Y := omegaPure) φ))) (prodIso T F Γ X).inv)) := by
  have hForall : mkHom (X := Γ) (Y := omegaPure) ⟨forallₜ φ.1, forallₜ_isPure φ.2⟩ =
      pureCat.comp
        (mkHom (X := expPure omegaPure X) (Y := omegaPure) ⟨forallOp X.1, forallOp_isPure X.2⟩)
        (mkHom (X := Γ) (Y := expPure omegaPure X) ⟨Mor.curry φ.1, Mor.curry_isPure φ.2⟩) := rfl
  rw [hForall, F.map_comp, ← E.assoc, logicalFunctor_forallOp, E.assoc, expOmegaIso_curry]

theorem logicalFunctor_imImpred_eq_toposIm {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {A B : PureOb} (p : PureMor A.1 B.1) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := B) (Y := omegaPure) ⟨imImpred p.1, imImpred_isPure p.2⟩)) =
      T.im (F.map (mkHom (X := A) (Y := B) p)) := by
  let p' := F.map (mkHom (X := A) (Y := B) p)
  let BΩ := prodPure B omegaPure
  let innerPure : PureMor (prodPure BΩ A).1 Ob.omega :=
    ⟨((p.1 ∘ Mor.snd) =ₜ (Mor.fst ∘ Mor.fst)) ⇒ₜ (Mor.snd ∘ Mor.fst),
      imp_isPure
        (eq_isPure
          (Mor.comp_isPure p.2 (Mor.snd_isPure BΩ.2 A.2))
          (Mor.comp_isPure (Mor.fst_isPure B.2 omegaPure.2) (Mor.fst_isPure BΩ.2 A.2)))
        (Mor.comp_isPure (Mor.snd_isPure B.2 omegaPure.2) (Mor.fst_isPure BΩ.2 A.2))⟩
  let outerPure : PureMor BΩ.1 Ob.omega :=
    ⟨forallₜ innerPure.1 ⇒ₜ Mor.snd,
      imp_isPure (forallₜ_isPure innerPure.2) (Mor.snd_isPure B.2 omegaPure.2)⟩
  have hImDecomp : mkHom (X := B) (Y := omegaPure) ⟨imImpred p.1, imImpred_isPure p.2⟩ =
      mkHom (X := B) (Y := omegaPure) ⟨forallₜ outerPure.1, forallₜ_isPure outerPure.2⟩ := rfl
  let eBΩ : Iso (C := E) (F.obj BΩ) (T.prod (F.obj B) T.omega) :=
    Iso.trans (prodIso T F B omegaPure) (prodMapIso T (Iso.refl (F.obj B)) (omegaIso T F))
  have hInnerEq :
      E.comp (E.comp (omegaIso T F).hom (F.map (mkHom (X := prodPure BΩ A) (Y := omegaPure) innerPure)))
          (prodIso T F BΩ A).inv =
        E.comp (T.imInner p') (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
    let t₁ : PureMor (prodPure BΩ A).1 B.1 :=
      ⟨p.1 ∘ Mor.snd, Mor.comp_isPure p.2 (Mor.snd_isPure BΩ.2 A.2)⟩
    let t₂ : PureMor (prodPure BΩ A).1 B.1 :=
      ⟨Mor.fst ∘ Mor.fst, Mor.comp_isPure (Mor.fst_isPure B.2 omegaPure.2) (Mor.fst_isPure BΩ.2 A.2)⟩
    let eqPred : PureMor (prodPure BΩ A).1 Ob.omega := ⟨t₁.1 =ₜ t₂.1, eq_isPure t₁.2 t₂.2⟩
    let rPred : PureMor (prodPure BΩ A).1 Ob.omega :=
      ⟨Mor.snd ∘ Mor.fst, Mor.comp_isPure (Mor.snd_isPure B.2 omegaPure.2) (Mor.fst_isPure BΩ.2 A.2)⟩
    have hFstBΩ : E.comp (T.fst (X := F.obj B) (Y := T.omega)) eBΩ.hom =
        F.map (fstPure (X := B) (Y := omegaPure)) := by
      dsimp [eBΩ, Iso.trans, prodMapIso, Iso.refl]
      rw [← E.assoc, T.prodMap_fst, E.id_comp, prodIso_fst]
    have hSndBΩ : E.comp (T.snd (X := F.obj B) (Y := T.omega)) eBΩ.hom =
        E.comp (omegaIso T F).hom (F.map (sndPure (X := B) (Y := omegaPure))) := by
      dsimp [eBΩ, Iso.trans, prodMapIso]
      rw [← E.assoc, T.prodMap_snd, E.assoc, prodIso_snd]
    have ht1 : E.comp (F.map (mkHom (X := prodPure BΩ A) (Y := B) t₁)) (prodIso T F BΩ A).inv =
        E.comp (E.comp p' T.snd) (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
      rw [show mkHom (X := prodPure BΩ A) (Y := B) t₁ =
          pureCat.comp (mkHom (X := A) (Y := B) p) (sndPure (X := BΩ) (Y := A)) from rfl,
        F.map_comp, ← prodIso_snd T F BΩ A, ← E.assoc, E.assoc (E.comp p' T.snd),
        (prodIso T F BΩ A).inv_hom, E.comp_id, E.assoc p' T.snd, T.prodMap_snd, E.id_comp]
    have ht2 : E.comp (F.map (mkHom (X := prodPure BΩ A) (Y := B) t₂)) (prodIso T F BΩ A).inv =
        E.comp (E.comp (T.fst (X := F.obj B) (Y := T.omega)) (T.fst (X := T.prod (F.obj B) T.omega) (Y := F.obj A)))
          (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
      rw [show mkHom (X := prodPure BΩ A) (Y := B) t₂ =
          pureCat.comp (fstPure (X := B) (Y := omegaPure)) (fstPure (X := BΩ) (Y := A)) from rfl,
        F.map_comp, ← hFstBΩ, ← prodIso_fst T F BΩ A]
      calc
        E.comp (E.comp (E.comp T.fst eBΩ.hom) (E.comp T.fst (prodIso T F BΩ A).hom)) (prodIso T F BΩ A).inv
          = E.comp (E.comp T.fst eBΩ.hom)
              (E.comp T.fst (E.comp (prodIso T F BΩ A).hom (prodIso T F BΩ A).inv)) := by simp only [E.assoc]
        _ = E.comp (E.comp T.fst eBΩ.hom) T.fst := by rw [(prodIso T F BΩ A).inv_hom, E.comp_id]
        _ = E.comp (E.comp T.fst T.fst) (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
            rw [E.assoc, ← T.prodMap_fst (v := E.id (F.obj A)), ← E.assoc]
    have hr : E.comp (E.comp (omegaIso T F).hom
          (F.map (mkHom (X := prodPure BΩ A) (Y := omegaPure) rPred))) (prodIso T F BΩ A).inv =
        E.comp (E.comp (T.snd (X := F.obj B) (Y := T.omega)) (T.fst (X := T.prod (F.obj B) T.omega) (Y := F.obj A)))
          (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
      rw [show mkHom (X := prodPure BΩ A) (Y := omegaPure) rPred =
          pureCat.comp (sndPure (X := B) (Y := omegaPure)) (fstPure (X := BΩ) (Y := A)) from rfl,
        F.map_comp, ← E.assoc, ← hSndBΩ, ← prodIso_fst T F BΩ A]
      calc
        E.comp (E.comp (E.comp T.snd eBΩ.hom) (E.comp T.fst (prodIso T F BΩ A).hom)) (prodIso T F BΩ A).inv
          = E.comp (E.comp T.snd eBΩ.hom)
              (E.comp T.fst (E.comp (prodIso T F BΩ A).hom (prodIso T F BΩ A).inv)) := by simp only [E.assoc]
        _ = E.comp (E.comp T.snd eBΩ.hom) T.fst := by rw [(prodIso T F BΩ A).inv_hom, E.comp_id]
        _ = E.comp (E.comp T.snd T.fst) (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
            rw [E.assoc, ← T.prodMap_fst (v := E.id (F.obj A)), ← E.assoc]
    have hEqP : E.comp (E.comp (omegaIso T F).hom
          (F.map (mkHom (X := prodPure BΩ A) (Y := omegaPure) eqPred))) (prodIso T F BΩ A).inv =
        E.comp (E.comp (T.eqOp (F.obj B)) (T.pair (E.comp p' T.snd) (E.comp T.fst T.fst)))
          (T.prodMap eBΩ.hom (E.id (F.obj A))) := by
      rw [show mkHom (X := prodPure BΩ A) (Y := omegaPure) eqPred =
          mkHom (X := prodPure BΩ A) (Y := omegaPure) ⟨t₁.1 =ₜ t₂.1, eq_isPure t₁.2 t₂.2⟩ from rfl,
        logicalFunctor_eq T F t₁ t₂, E.assoc, T.pair_comp, ht1, ht2, ← T.pair_comp, ← E.assoc]
    rw [show mkHom (X := prodPure BΩ A) (Y := omegaPure) innerPure =
        mkHom (X := prodPure BΩ A) (Y := omegaPure) ⟨eqPred.1 ⇒ₜ rPred.1, imp_isPure eqPred.2 rPred.2⟩ from rfl,
      logicalFunctor_imp T F eqPred rPred, E.assoc, T.pair_comp, hEqP, hr, ← T.pair_comp, ← E.assoc,
      StdTopos.imInner]
  have hOuterEq :
      E.comp (E.comp (omegaIso T F).hom (F.map (mkHom (X := BΩ) (Y := omegaPure) outerPure)))
          (prodIso T F B omegaPure).inv =
        E.comp (T.imOuter p') (T.prodMap (E.id (F.obj B)) (omegaIso T F).hom) := by
    let allInnerPure : PureMor BΩ.1 Ob.omega :=
      ⟨forallₜ innerPure.1, forallₜ_isPure innerPure.2⟩
    let sndOmegaPure : PureMor BΩ.1 Ob.omega :=
      ⟨Mor.snd, Mor.snd_isPure B.2 omegaPure.2⟩
    have hAllInner :
        E.comp (E.comp (omegaIso T F).hom (F.map (mkHom (X := BΩ) (Y := omegaPure) allInnerPure)))
            (prodIso T F B omegaPure).inv =
          E.comp (E.comp (T.allOp (F.obj A)) (T.curry (T.imInner p')))
            (T.prodMap (E.id (F.obj B)) (omegaIso T F).hom) := by
      rw [show mkHom (X := BΩ) (Y := omegaPure) allInnerPure =
          mkHom (X := BΩ) (Y := omegaPure) ⟨forallₜ innerPure.1, forallₜ_isPure innerPure.2⟩ from rfl,
        logicalFunctor_forall T F innerPure, hInnerEq, ← T.curry_comp]
      dsimp [eBΩ, Iso.trans, prodMapIso, Iso.refl]
      simp only [E.assoc]
      rw [(prodIso T F B omegaPure).inv_hom, E.comp_id]
    have hSndOmega :
        E.comp (E.comp (omegaIso T F).hom (F.map (mkHom (X := BΩ) (Y := omegaPure) sndOmegaPure)))
            (prodIso T F B omegaPure).inv =
          E.comp T.snd (T.prodMap (E.id (F.obj B)) (omegaIso T F).hom) := by
      rw [show mkHom (X := BΩ) (Y := omegaPure) sndOmegaPure = sndPure (X := B) (Y := omegaPure) from rfl,
        ← prodIso_snd T F B omegaPure]
      calc
        E.comp (E.comp (omegaIso T F).hom (E.comp T.snd (prodIso T F B omegaPure).hom))
            (prodIso T F B omegaPure).inv
          = E.comp (E.comp (omegaIso T F).hom T.snd)
              (E.comp (prodIso T F B omegaPure).hom (prodIso T F B omegaPure).inv) := by
            simp only [E.assoc]
        _ = E.comp (omegaIso T F).hom T.snd := by rw [(prodIso T F B omegaPure).inv_hom, E.comp_id]
        _ = E.comp T.snd (T.prodMap (E.id (F.obj B)) (omegaIso T F).hom) := (T.prodMap_snd _ _).symm
    rw [show mkHom (X := BΩ) (Y := omegaPure) outerPure =
        mkHom (X := BΩ) (Y := omegaPure)
          ⟨allInnerPure.1 ⇒ₜ sndOmegaPure.1, imp_isPure allInnerPure.2 sndOmegaPure.2⟩ from rfl,
      logicalFunctor_imp T F allInnerPure sndOmegaPure, E.assoc, T.pair_comp, hAllInner, hSndOmega,
      ← T.pair_comp, ← E.assoc, StdTopos.imOuter]
  rw [hImDecomp, logicalFunctor_forall T F outerPure, hOuterEq,
    allOp_reindex_iso T (omegaIso T F) (T.imOuter p')]
  rfl

theorem logicalFunctor_im_eq_toposIm {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {A B : PureOb} (p : PureMor A.1 B.1) :
    E.comp (omegaIso T F).hom
        (F.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩)) =
      T.im (F.map (mkHom (X := A) (Y := B) p)) := by
  change E.comp (omegaIso T F).hom
      (F.map (Quotient.mk (pureMorSetoid B.1 Ob.omega) ⟨Mor.im p.1, Mor.im_isPure p.2⟩)) = _
  rw [im_eq_impredicative_hom p]
  exact logicalFunctor_imImpred_eq_toposIm T F p

theorem logicalFunctor_preserves_imageParamMap_epi {E : Category.{u, v}} (T : StdTopos E)
    (F : LogicalFunctor pureCat E) {P A B : PureOb} (p : PureMor A.1 B.1) :
    IsEpi (C := E) (F.map (imageParamMapPure (P := P) p)) := by
  let PI := prodPure P (imageObPure p)
  let ePureRep : PureMor (prodPure P A).1 PI.1 :=
    ⟨imageParamMap p.1, imageParamMap_isPure P.2 p.2⟩
  let ePure : pureCat.Hom (prodPure P A) PI := imageParamMapPure (P := P) p
  let phi1 : pureCat.Hom PI omegaPure :=
    mkHom (X := PI) (Y := omegaPure) ⟨Mor.im (imageParamMap p.1), Mor.im_isPure (imageParamMap_isPure P.2 p.2)⟩
  let phi2 : pureCat.Hom PI omegaPure :=
    pureCat.comp truePure (bangPure PI)
  have hCompEq : pureCat.comp phi1 ePure = pureCat.comp phi2 ePure := by
    have hL : pureCat.comp phi1 ePure =
        mkHom (X := prodPure P A) (Y := omegaPure)
          ⟨Mor.true ∘ Mor.bang (prodPure P A).1,
            Mor.comp_isPure Mor.true_isPure (Mor.bang_isPure (prodPure P A).2)⟩ :=
      mkHom_eq _ _ (Protop.Proof.imIntro (imageParamMap p.1))
        (Protop.Proof.imIntro_isPure (imageParamMap_isPure P.2 p.2))
    have hR : pureCat.comp phi2 ePure =
        mkHom (X := prodPure P A) (Y := omegaPure)
          ⟨Mor.true ∘ Mor.bang (prodPure P A).1,
            Mor.comp_isPure Mor.true_isPure (Mor.bang_isPure (prodPure P A).2)⟩ :=
      mkHom_eq _ _
        (Protop.Proof.ass Mor.true (Mor.bang PI.1) (imageParamMap p.1) ⟫
          Internal.Proof.compCongR Mor.true (Internal.Proof.bangComp (imageParamMap p.1)))
        (Protop.Proof.trans_isPure
          (Protop.Proof.ass_isPure Mor.true_isPure (Mor.bang_isPure PI.2) (imageParamMap_isPure P.2 p.2))
          (Internal.Proof.compCongR_isPure Mor.true_isPure
            (Internal.Proof.bangComp_isPure (imageParamMap_isPure P.2 p.2))))
    exact hL.trans hR.symm
  have hPhiEq : phi1 = phi2 := imageParamMap_isEpi p hCompEq
  have hHoldsIm : T.Holds (T.im (F.map ePure)) := by
    change T.im (F.map ePure) = E.comp T.trueMor (T.bang (F.obj PI))
    have hMapIm := logicalFunctor_im_eq_toposIm T F ePureRep
    have hImPhi : mkHom (X := PI) (Y := omegaPure)
        ⟨Mor.im ePureRep.1, Mor.im_isPure ePureRep.2⟩ = phi1 := rfl
    rw [show mkHom (X := prodPure P A) (Y := PI) ePureRep = ePure from rfl, hImPhi] at hMapIm
    rw [← hMapIm, hPhiEq]
    dsimp [phi2]
    rw [F.map_comp, ← E.assoc, omegaIso_comm, E.assoc,
      T.bang_unique (E.comp (topIso T F).hom (F.map (bangPure PI)))]
  exact (T.isEpi_of_im_eq_true (F.map ePure) hHoldsIm : IsEpi (C := E) (F.map ePure))

theorem logicalFunctor_im_nat {E : Category.{u, v}} (T : StdTopos E)
    (F G : LogicalFunctor pureCat E) {A B : PureOb} (p : PureMor A.1 B.1)
    (eA : Iso (C := E) (F.obj A) (G.obj A)) (eB : Iso (C := E) (F.obj B) (G.obj B))
    (hSq : E.comp eB.hom (F.map (mkHom (X := A) (Y := B) p)) =
      E.comp (G.map (mkHom (X := A) (Y := B) p)) eA.hom) :
    E.comp (Iso.trans (omegaIso T F) (omegaIso T G).symm).hom
        (F.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩)) =
      E.comp (G.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩))
        eB.hom := by
  apply iso_isMono (omegaIso T G)
  dsimp [Iso.trans, Iso.symm]
  calc
    E.comp (omegaIso T G).hom
        (E.comp (E.comp (omegaIso T G).inv (omegaIso T F).hom)
          (F.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩)))
      = E.comp (E.comp (omegaIso T G).hom (omegaIso T G).inv)
          (E.comp (omegaIso T F).hom
            (F.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩))) := by
          simp only [E.assoc]
    _ = E.comp (omegaIso T F).hom
          (F.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩)) := by
          rw [(omegaIso T G).inv_hom, E.id_comp]
    _ = T.im (F.map (mkHom (X := A) (Y := B) p)) := logicalFunctor_im_eq_toposIm T F p
    _ = E.comp (T.im (G.map (mkHom (X := A) (Y := B) p))) eB.hom :=
          T.im_iso_nat eA eB (F.map (mkHom (X := A) (Y := B) p))
            (G.map (mkHom (X := A) (Y := B) p)) hSq
    _ = E.comp (E.comp (omegaIso T G).hom
          (G.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩))) eB.hom := by
          rw [logicalFunctor_im_eq_toposIm T G p]
    _ = E.comp (omegaIso T G).hom
          (E.comp (G.map (mkHom (X := B) (Y := omegaPure) ⟨Mor.im p.1, Mor.im_isPure p.2⟩)) eB.hom) :=
          E.assoc _ _ _

end InternalLogicBridge

-- ============================================================
-- 3. Canonical isomorphism relation and uniqueness
-- ============================================================

section CanIsoSection

inductive CanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E) :
    (X : PureOb) → Iso (C := E) (F.obj X) (G.obj X) → Prop where
  | top : (e : Iso (C := E) (F.obj topPure) (G.obj topPure)) → CanIso F G topPure e
  | nat : {eT : Iso (C := E) (F.obj topPure) (G.obj topPure)} → CanIso F G topPure eT →
      (eN : Iso (C := E) (F.obj natPure) (G.obj natPure)) →
      E.comp eN.hom (F.map zeroPure) = E.comp (G.map zeroPure) eT.hom →
      E.comp eN.hom (F.map sucPure) = E.comp (G.map sucPure) eN.hom →
      CanIso F G natPure eN
  | omega : {eT : Iso (C := E) (F.obj topPure) (G.obj topPure)} → CanIso F G topPure eT →
      (eΩ : Iso (C := E) (F.obj omegaPure) (G.obj omegaPure)) →
      IsPullback eΩ.hom (G.map truePure) (F.map truePure) eT.hom →
      CanIso F G omegaPure eΩ
  | exp : {X Y : PureOb} →
      {eX : Iso (C := E) (F.obj X) (G.obj X)} → CanIso F G X eX →
      {eY : Iso (C := E) (F.obj Y) (G.obj Y)} → CanIso F G Y eY →
      (eE : Iso (C := E) (F.obj (expPure Y X)) (G.obj (expPure Y X))) →
      (eP : E.Hom (F.obj (prodPure (expPure Y X) X)) (G.obj (prodPure (expPure Y X) X))) →
      E.comp (G.map (fstPure (X := expPure Y X) (Y := X))) eP =
        E.comp eE.hom (F.map (fstPure (X := expPure Y X) (Y := X))) →
      E.comp (G.map (sndPure (X := expPure Y X) (Y := X))) eP =
        E.comp eX.hom (F.map (sndPure (X := expPure Y X) (Y := X))) →
      E.comp (G.map (evalPure (X := X) (Y := Y))) eP =
        E.comp eY.hom (F.map (evalPure (X := X) (Y := Y))) →
      CanIso F G (expPure Y X) eE
  | fib : {X Y S : PureOb} → {f₀ : PureMor X.1 S.1} → {g₀ : PureMor Y.1 S.1} →
      {eX : Iso (C := E) (F.obj X) (G.obj X)} → CanIso F G X eX →
      {eY : Iso (C := E) (F.obj Y) (G.obj Y)} → CanIso F G Y eY →
      {eS : Iso (C := E) (F.obj S) (G.obj S)} → CanIso F G S eS →
      (eP : Iso (C := E) (F.obj (fibPure f₀ g₀)) (G.obj (fibPure f₀ g₀))) →
      E.comp (G.map (pi1Pure f₀ g₀)) eP.hom = E.comp eX.hom (F.map (pi1Pure f₀ g₀)) →
      E.comp (G.map (pi2Pure f₀ g₀)) eP.hom = E.comp eY.hom (F.map (pi2Pure f₀ g₀)) →
      CanIso F G (fibPure f₀ g₀) eP

private theorem canIso_transport {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {A B : PureOb} (h : A = B) {e : Iso (C := E) (F.obj A) (G.obj A)} :
    CanIso F G A e → CanIso F G B (h ▸ e) := by
  cases h
  exact id

private theorem canIso_nat_inv {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {eN : Iso (C := E) (F.obj natPure) (G.obj natPure)} (h : CanIso F G natPure eN) :
    ∃ eT : Iso (C := E) (F.obj topPure) (G.obj topPure),
      CanIso F G topPure eT ∧
      E.comp eN.hom (F.map zeroPure) = E.comp (G.map zeroPure) eT.hom ∧
      E.comp eN.hom (F.map sucPure) = E.comp (G.map sucPure) eN.hom := by
  have aux : ∀ {Z : PureOb} {eZ : Iso (C := E) (F.obj Z) (G.obj Z)},
      CanIso F G Z eZ → (hEq : Z = natPure) →
      ∃ eT : Iso (C := E) (F.obj topPure) (G.obj topPure),
        CanIso F G topPure eT ∧
        E.comp (hEq ▸ eZ).hom (F.map zeroPure) = E.comp (G.map zeroPure) eT.hom ∧
        E.comp (hEq ▸ eZ).hom (F.map sucPure) = E.comp (G.map sucPure) (hEq ▸ eZ).hom := by
    intro Z eZ hZ hEq
    cases hZ with
    | nat hT₁ eN₁ hz hs => exact ⟨_, hT₁, hz, hs⟩
    | top _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | omega _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | exp _ _ _ _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | fib _ _ _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
  exact aux h rfl

private theorem canIso_omega_inv {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {eΩ : Iso (C := E) (F.obj omegaPure) (G.obj omegaPure)} (h : CanIso F G omegaPure eΩ) :
    ∃ eT : Iso (C := E) (F.obj topPure) (G.obj topPure),
      CanIso F G topPure eT ∧ IsPullback eΩ.hom (G.map truePure) (F.map truePure) eT.hom := by
  have aux : ∀ {Z : PureOb} {eZ : Iso (C := E) (F.obj Z) (G.obj Z)},
      CanIso F G Z eZ → (hEq : Z = omegaPure) →
      ∃ eT : Iso (C := E) (F.obj topPure) (G.obj topPure),
        CanIso F G topPure eT ∧
        IsPullback (hEq ▸ eZ).hom (G.map truePure) (F.map truePure) eT.hom := by
    intro Z eZ hZ hEq
    cases hZ with
    | omega hT₁ eΩ₁ hpb => exact ⟨_, hT₁, hpb⟩
    | top _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | nat _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | exp _ _ _ _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | fib _ _ _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
  exact aux h rfl

private theorem canIso_exp_inv {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {X Y : PureOb} {eE : Iso (C := E) (F.obj (expPure Y X)) (G.obj (expPure Y X))}
    (h : CanIso F G (expPure Y X) eE) :
    ∃ (eX : Iso (C := E) (F.obj X) (G.obj X))
      (eY : Iso (C := E) (F.obj Y) (G.obj Y))
      (eP : E.Hom (F.obj (prodPure (expPure Y X) X)) (G.obj (prodPure (expPure Y X) X))),
      CanIso F G X eX ∧ CanIso F G Y eY ∧
      E.comp (G.map (fstPure (X := expPure Y X) (Y := X))) eP =
        E.comp eE.hom (F.map (fstPure (X := expPure Y X) (Y := X))) ∧
      E.comp (G.map (sndPure (X := expPure Y X) (Y := X))) eP =
        E.comp eX.hom (F.map (sndPure (X := expPure Y X) (Y := X))) ∧
      E.comp (G.map (evalPure (X := X) (Y := Y))) eP =
        E.comp eY.hom (F.map (evalPure (X := X) (Y := Y))) := by
  have aux : ∀ {Z : PureOb} {eZ : Iso (C := E) (F.obj Z) (G.obj Z)},
      CanIso F G Z eZ → (hEq : Z = expPure Y X) →
      ∃ (eX : Iso (C := E) (F.obj X) (G.obj X))
        (eY : Iso (C := E) (F.obj Y) (G.obj Y))
        (eP : E.Hom (F.obj (prodPure (expPure Y X) X)) (G.obj (prodPure (expPure Y X) X))),
        CanIso F G X eX ∧ CanIso F G Y eY ∧
        E.comp (G.map (fstPure (X := expPure Y X) (Y := X))) eP =
          E.comp (hEq ▸ eZ).hom (F.map (fstPure (X := expPure Y X) (Y := X))) ∧
        E.comp (G.map (sndPure (X := expPure Y X) (Y := X))) eP =
          E.comp eX.hom (F.map (sndPure (X := expPure Y X) (Y := X))) ∧
        E.comp (G.map (evalPure (X := X) (Y := Y))) eP =
          E.comp eY.hom (F.map (evalPure (X := X) (Y := Y))) := by
    intro Z eZ hZ hEq
    cases hZ with
    | @exp X₁ Y₁ eX₁ hX₁ eY₁ hY₁ eE₁ eP₁ hp1 hp2 hev =>
      have hRaw := congrArg (fun W : PureOb => W.1.raw) hEq
      injection hRaw with hYraw hXraw
      have hXEq : X₁ = X := PureOb.ext_raw hXraw
      have hYEq : Y₁ = Y := PureOb.ext_raw hYraw
      subst hXEq; subst hYEq
      exact ⟨eX₁, eY₁, eP₁, hX₁, hY₁, hp1, hp2, hev⟩
    | top _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | nat _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | omega _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | fib _ _ _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
  exact aux h rfl

private theorem canIso_fib_inv {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {X Y S : PureOb} {f₀ : PureMor X.1 S.1} {g₀ : PureMor Y.1 S.1}
    {eP : Iso (C := E) (F.obj (fibPure f₀ g₀)) (G.obj (fibPure f₀ g₀))}
    (h : CanIso F G (fibPure f₀ g₀) eP) :
    ∃ (eX : Iso (C := E) (F.obj X) (G.obj X))
      (eY : Iso (C := E) (F.obj Y) (G.obj Y))
      (eS : Iso (C := E) (F.obj S) (G.obj S)),
      CanIso F G X eX ∧ CanIso F G Y eY ∧ CanIso F G S eS ∧
      E.comp (G.map (pi1Pure f₀ g₀)) eP.hom = E.comp eX.hom (F.map (pi1Pure f₀ g₀)) ∧
      E.comp (G.map (pi2Pure f₀ g₀)) eP.hom = E.comp eY.hom (F.map (pi2Pure f₀ g₀)) := by
  have aux : ∀ {Z : PureOb} {eZ : Iso (C := E) (F.obj Z) (G.obj Z)},
      CanIso F G Z eZ → (hEq : Z = fibPure f₀ g₀) →
      ∃ (eX : Iso (C := E) (F.obj X) (G.obj X))
        (eY : Iso (C := E) (F.obj Y) (G.obj Y))
        (eS : Iso (C := E) (F.obj S) (G.obj S)),
        CanIso F G X eX ∧ CanIso F G Y eY ∧ CanIso F G S eS ∧
        E.comp (G.map (pi1Pure f₀ g₀)) (hEq ▸ eZ).hom = E.comp eX.hom (F.map (pi1Pure f₀ g₀)) ∧
        E.comp (G.map (pi2Pure f₀ g₀)) (hEq ▸ eZ).hom = E.comp eY.hom (F.map (pi2Pure f₀ g₀)) := by
    intro Z eZ hZ hEq
    cases hZ with
    | @fib X₁ Y₁ S₁ f₁ g₁ eX₁ hX₁ eY₁ hY₁ eS₁ hS₁ eP₁ hp1 hp2 =>
      have hRaw := congrArg (fun W : PureOb => W.1.raw) hEq
      injection hRaw with hXraw hYraw hSraw hfraw hgraw
      have hXEq : X₁ = X := PureOb.ext_raw hXraw
      have hYEq : Y₁ = Y := PureOb.ext_raw hYraw
      have hSEq : S₁ = S := PureOb.ext_raw hSraw
      subst hXEq; subst hYEq; subst hSEq
      have hπ1 := cast_pureHom_dom_eq hEq
        ⟨Mor.pi1 f₀.1 g₀.1, Mor.pi1_isPure f₀.2 g₀.2⟩
        ⟨Mor.pi1 f₁.1 g₁.1, Mor.pi1_isPure f₁.2 g₁.2⟩
        (by change RawMor.pi1 X₁.1.raw Y₁.1.raw S₁.1.raw f₀.1.raw g₀.1.raw =
              RawMor.pi1 X₁.1.raw Y₁.1.raw S₁.1.raw f₁.1.raw g₁.1.raw
            rw [hfraw, hgraw])
      have hπ2 := cast_pureHom_dom_eq hEq
        ⟨Mor.pi2 f₀.1 g₀.1, Mor.pi2_isPure f₀.2 g₀.2⟩
        ⟨Mor.pi2 f₁.1 g₁.1, Mor.pi2_isPure f₁.2 g₁.2⟩
        (by change RawMor.pi2 X₁.1.raw Y₁.1.raw S₁.1.raw f₀.1.raw g₀.1.raw =
              RawMor.pi2 X₁.1.raw Y₁.1.raw S₁.1.raw f₁.1.raw g₁.1.raw
            rw [hfraw, hgraw])
      exact ⟨eX₁, eY₁, eS₁, hX₁, hY₁, hS₁,
        map_comm_transport_dom hEq hπ1 hp1, map_comm_transport_dom hEq hπ2 hp2⟩
    | top _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | nat _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | omega _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
    | exp _ _ _ _ _ _ _ => exact RawOb.noConfusion (congrArg (fun W : PureOb => W.1.raw) hEq)
  exact aux h rfl

private theorem canIso_prod_inv {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {X Y : PureOb} {eP : Iso (C := E) (F.obj (prodPure X Y)) (G.obj (prodPure X Y))}
    (h : CanIso F G (prodPure X Y) eP) :
    ∃ (eX : Iso (C := E) (F.obj X) (G.obj X))
      (eY : Iso (C := E) (F.obj Y) (G.obj Y)),
      CanIso F G X eX ∧ CanIso F G Y eY ∧
      E.comp (G.map (fstPure (X := X) (Y := Y))) eP.hom =
        E.comp eX.hom (F.map (fstPure (X := X) (Y := Y))) ∧
      E.comp (G.map (sndPure (X := X) (Y := Y))) eP.hom =
        E.comp eY.hom (F.map (sndPure (X := X) (Y := Y))) := by
  let bX : PureMor X.1 topPure.1 := ⟨Mor.bang X.1, Mor.bang_isPure X.2⟩
  let bY : PureMor Y.1 topPure.1 := ⟨Mor.bang Y.1, Mor.bang_isPure Y.2⟩
  have hEq : prodPure X Y = fibPure bX bY := PureOb.ext_raw rfl
  let eFib : Iso (C := E) (F.obj (fibPure bX bY)) (G.obj (fibPure bX bY)) := hEq ▸ eP
  have hcFib : CanIso F G (fibPure bX bY) eFib := canIso_transport hEq h
  rcases canIso_fib_inv hcFib with ⟨eX, eY, _, hcX, hcY, _, hp1, hp2⟩
  have hFst : (hEq.symm ▸ pi1Pure bX bY) = fstPure (X := X) (Y := Y) :=
    cast_pureHom_dom_eq hEq.symm
      ⟨Mor.fst, Mor.fst_isPure X.2 Y.2⟩
      ⟨Mor.pi1 bX.1 bY.1, Mor.pi1_isPure bX.2 bY.2⟩ rfl
  have hSnd : (hEq.symm ▸ pi2Pure bX bY) = sndPure (X := X) (Y := Y) :=
    cast_pureHom_dom_eq hEq.symm
      ⟨Mor.snd, Mor.snd_isPure X.2 Y.2⟩
      ⟨Mor.pi2 bX.1 bY.1, Mor.pi2_isPure bX.2 bY.2⟩ rfl
  have hp1' := map_comm_transport_dom hEq.symm hFst hp1
  have hp2' := map_comm_transport_dom hEq.symm hSnd hp2
  have heEq : (hEq.symm ▸ eFib) = eP := by
    dsimp [eFib]
  rw [heEq] at hp1' hp2'
  exact ⟨eX, eY, hcX, hcY, hp1', hp2'⟩

private theorem iso_heq_of_pullback_transport {E : Category.{u, v}}
    {F G : LogicalFunctor pureCat E}
    {P₁ P₂ X Y S : PureOb} (hP : P₁ = P₂)
    {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P₁ X} {π₂ : pureCat.Hom P₁ Y}
    {q₁ : pureCat.Hom P₂ X} {q₂ : pureCat.Hom P₂ Y}
    (hpb : IsPullback f g π₁ π₂)
    (hq1 : (hP ▸ π₁) = q₁) (hq2 : (hP ▸ π₂) = q₂)
    {eX : Iso (C := E) (F.obj X) (G.obj X)}
    {eY : Iso (C := E) (F.obj Y) (G.obj Y)}
    {e₁ : Iso (C := E) (F.obj P₁) (G.obj P₁)}
    {e₂ : Iso (C := E) (F.obj P₂) (G.obj P₂)}
    (h1a : E.comp (G.map π₁) e₁.hom = E.comp eX.hom (F.map π₁))
    (h1b : E.comp (G.map π₂) e₁.hom = E.comp eY.hom (F.map π₂))
    (h2a : E.comp (G.map q₁) e₂.hom = E.comp eX.hom (F.map q₁))
    (h2b : E.comp (G.map q₂) e₂.hom = E.comp eY.hom (F.map q₂)) :
    HEq e₁ e₂ := by
  subst hP
  dsimp only at hq1 hq2
  subst hq1; subst hq2
  have hpbG := G.preserves_pullback hpb
  have hComm : E.comp (G.map f) (E.comp eX.hom (F.map π₁)) =
      E.comp (G.map g) (E.comp eY.hom (F.map π₂)) := by
    calc
      E.comp (G.map f) (E.comp eX.hom (F.map π₁))
        = E.comp (G.map f) (E.comp (G.map π₁) e₁.hom) := by rw [h1a]
      _ = E.comp (E.comp (G.map f) (G.map π₁)) e₁.hom := (E.assoc _ _ _).symm
      _ = E.comp (E.comp (G.map g) (G.map π₂)) e₁.hom := by
          rw [← G.map_comp, ← G.map_comp, hpb.1]
      _ = E.comp (G.map g) (E.comp (G.map π₂) e₁.hom) := E.assoc _ _ _
      _ = E.comp (G.map g) (E.comp eY.hom (F.map π₂)) := by rw [h1b]
  rcases hpbG.2 (E.comp eX.hom (F.map π₁)) (E.comp eY.hom (F.map π₂)) hComm with
    ⟨_, _, hUniq⟩
  have heq : e₁.hom = e₂.hom :=
    (hUniq e₁.hom h1a h1b).trans (hUniq e₂.hom h2a h2b).symm
  exact heq_of_eq (Iso.eq_of_hom_eq heq)

private theorem canIso_unique_aux {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {X₁ : PureOb} {e₁ : Iso (C := E) (F.obj X₁) (G.obj X₁)}
    (h₁ : CanIso F G X₁ e₁) :
    ∀ {X₂ : PureOb} {e₂ : Iso (C := E) (F.obj X₂) (G.obj X₂)},
      CanIso F G X₂ e₂ → X₁ = X₂ → HEq e₁ e₂ := by
  induction h₁ with
  | top e₁ =>
    intro X₂ e₂ h₂ hEq
    cases h₂ with
    | top e₂ =>
      have htF : IsTerminal E (F.obj topPure) := F.preserves_terminal terminal_isTerminal
      have htG : IsTerminal E (G.obj topPure) := G.preserves_terminal terminal_isTerminal
      rcases isTerminal_unique_iso htF htG with ⟨_, htUniq⟩
      exact heq_of_eq ((htUniq e₁).trans (htUniq e₂).symm)
    | _ => exact RawOb.noConfusion (congrArg (fun Z : PureOb => Z.1.raw) hEq)
  | @nat eT₁ hT₁ e₁ hz₁ hs₁ ihT =>
    intro X₂ e₂ h₂ hEq
    cases h₂ with
    | @nat eT₂ hT₂ e₂ hz₂ hs₂ =>
      have hTEq : eT₁ = eT₂ := eq_of_heq (ihT hT₂ rfl)
      rw [← hTEq] at hz₂
      have hNnoG : IsNNO (G.map zeroPure) (G.map sucPure) := G.preserves_nno nno_isNNO
      rcases isNNO_unique_iso (F.preserves_nno nno_isNNO) hNnoG with ⟨tIso, _, _, _, hUniq⟩
      have htG : IsTerminal E (G.obj topPure) := G.preserves_terminal terminal_isTerminal
      rcases isTerminal_unique_iso (F.preserves_terminal terminal_isTerminal) htG with ⟨_, htUniq⟩
      have htEq : eT₁ = tIso := (htUniq eT₁).trans (htUniq tIso).symm
      rw [htEq] at hz₁ hz₂
      exact heq_of_eq ((hUniq e₁ hz₁ hs₁).trans (hUniq e₂ hz₂ hs₂).symm)
    | _ => exact RawOb.noConfusion (congrArg (fun Z : PureOb => Z.1.raw) hEq)
  | @omega eT₁ hT₁ e₁ hpb₁ ihT =>
    intro X₂ e₂ h₂ hEq
    cases h₂ with
    | @omega eT₂ hT₂ e₂ hpb₂ =>
      have hTEq : eT₁ = eT₂ := eq_of_heq (ihT hT₂ rfl)
      rw [← hTEq] at hpb₂
      rcases isClassifier_iso_unique
          (F.preserves_classifier classifier_isSubobjectClassifier)
          (G.preserves_classifier classifier_isSubobjectClassifier) with ⟨tIso, _, _, hUniq⟩
      have htG : IsTerminal E (G.obj topPure) := G.preserves_terminal terminal_isTerminal
      rcases isTerminal_unique_iso (F.preserves_terminal terminal_isTerminal) htG with ⟨_, htUniq⟩
      have htEq : eT₁ = tIso := (htUniq eT₁).trans (htUniq tIso).symm
      rw [htEq] at hpb₁ hpb₂
      exact heq_of_eq ((hUniq e₁ hpb₁).trans (hUniq e₂ hpb₂).symm)
    | _ => exact RawOb.noConfusion (congrArg (fun Z : PureOb => Z.1.raw) hEq)
  | @exp X₀ Y₀ eX₁ hX₁ eY₁ hY₁ e₁ eP₁ h1a h1b h1c ihX ihY =>
    intro X₂ e₂ h₂ hEq
    cases h₂ with
    | @exp X₁ Y₁ eX₂ hX₂ eY₂ hY₂ e₂ eP₂ h2a h2b h2c =>
      have hRaw := congrArg (fun Z : PureOb => Z.1.raw) hEq
      injection hRaw with hYraw hXraw
      have hXEq : X₀ = X₁ := PureOb.ext_raw hXraw
      have hYEq : Y₀ = Y₁ := PureOb.ext_raw hYraw
      have ihX' := ihX hX₂ hXEq
      have ihY' := ihY hY₂ hYEq
      subst hXEq; subst hYEq
      have hxEq : eX₁ = eX₂ := eq_of_heq ihX'
      have hyEq : eY₁ = eY₂ := eq_of_heq ihY'
      rw [← hxEq] at h2b
      rw [← hyEq] at h2c
      have hExpG : IsExponential (C := E)
          (G.map (fstPure (X := expPure Y₀ X₀) (Y := X₀)))
          (G.map (sndPure (X := expPure Y₀ X₀) (Y := X₀)))
          (G.map (evalPure (X := X₀) (Y := Y₀))) :=
        G.preserves_exponential (exp_isExponential X₀ Y₀)
      have hProdF : IsProduct (C := E)
          (F.map (fstPure (X := expPure Y₀ X₀) (Y := X₀)))
          (F.map (sndPure (X := expPure Y₀ X₀) (Y := X₀))) :=
        F.preserves_product terminal_isTerminal (prod_isProduct (expPure Y₀ X₀) X₀)
      have hProdG : IsProduct (C := E)
          (F.map (fstPure (X := expPure Y₀ X₀) (Y := X₀)))
          (E.comp eX₁.hom (F.map (sndPure (X := expPure Y₀ X₀) (Y := X₀)))) :=
        isProduct_comp_right_iso hProdF eX₁
      rcases hExpG.2
          (F.map (fstPure (X := expPure Y₀ X₀) (Y := X₀)))
          (E.comp eX₁.hom (F.map (sndPure (X := expPure Y₀ X₀) (Y := X₀))))
          hProdG
          (E.comp eY₁.hom (F.map (evalPure (X := X₀) (Y := Y₀)))) with ⟨_, _, hgUniq⟩
      have heq1 : e₁.hom = _ := hgUniq e₁.hom eP₁ h1a h1b h1c
      have heq2 : e₂.hom = _ := hgUniq e₂.hom eP₂ h2a h2b h2c
      exact heq_of_eq (Iso.eq_of_hom_eq (heq1.trans heq2.symm))
    | _ => exact RawOb.noConfusion (congrArg (fun Z : PureOb => Z.1.raw) hEq)
  | @fib X₀ Y₀ S₀ f₀ g₀ eX₁ hX₁ eY₁ hY₁ eS₁ hS₁ e₁ h1a h1b ihX ihY ihS =>
    intro X₂ e₂ h₂ hEq
    cases h₂ with
    | @fib X₁ Y₁ S₁ f₁ g₁ eX₂ hX₂ eY₂ hY₂ eS₂ hS₂ e₂ h2a h2b =>
      have hRaw := congrArg (fun Z : PureOb => Z.1.raw) hEq
      injection hRaw with hXraw hYraw hSraw hfraw hgraw
      have hXEq : X₀ = X₁ := PureOb.ext_raw hXraw
      have hYEq : Y₀ = Y₁ := PureOb.ext_raw hYraw
      have hSEq : S₀ = S₁ := PureOb.ext_raw hSraw
      have ihX' := ihX hX₂ hXEq
      have ihY' := ihY hY₂ hYEq
      have ihS' := ihS hS₂ hSEq
      subst hXEq; subst hYEq; subst hSEq
      have hxEq : eX₁ = eX₂ := eq_of_heq ihX'
      have hyEq : eY₁ = eY₂ := eq_of_heq ihY'
      have hsEq : eS₁ = eS₂ := eq_of_heq ihS'
      subst hxEq; subst hyEq; subst hsEq
      exact iso_heq_of_pullback_transport hEq (pullback_of_rep_isPullback f₀ g₀)
        (cast_pureHom_dom_eq hEq
          ⟨Mor.pi1 f₁.1 g₁.1, Mor.pi1_isPure f₁.2 g₁.2⟩
          ⟨Mor.pi1 f₀.1 g₀.1, Mor.pi1_isPure f₀.2 g₀.2⟩
          (by change RawMor.pi1 X₀.1.raw Y₀.1.raw S₀.1.raw f₁.1.raw g₁.1.raw =
                RawMor.pi1 X₀.1.raw Y₀.1.raw S₀.1.raw f₀.1.raw g₀.1.raw
              rw [hfraw, hgraw]))
        (cast_pureHom_dom_eq hEq
          ⟨Mor.pi2 f₁.1 g₁.1, Mor.pi2_isPure f₁.2 g₁.2⟩
          ⟨Mor.pi2 f₀.1 g₀.1, Mor.pi2_isPure f₀.2 g₀.2⟩
          (by change RawMor.pi2 X₀.1.raw Y₀.1.raw S₀.1.raw f₁.1.raw g₁.1.raw =
                RawMor.pi2 X₀.1.raw Y₀.1.raw S₀.1.raw f₀.1.raw g₀.1.raw
              rw [hfraw, hgraw]))
        h1a h1b h2a h2b
    | _ => exact RawOb.noConfusion (congrArg (fun Z : PureOb => Z.1.raw) hEq)

theorem canIso_unique {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {X : PureOb} {e₁ e₂ : Iso (C := E) (F.obj X) (G.obj X)}
    (h₁ : CanIso F G X e₁) (h₂ : CanIso F G X e₂) : e₁ = e₂ :=
  eq_of_heq (canIso_unique_aux h₁ h₂ rfl)

private theorem mkTopCanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E) :
    ∃ e : Iso (C := E) (F.obj topPure) (G.obj topPure), CanIso F G topPure e := by
  rcases isTerminal_unique_iso
      (F.preserves_terminal terminal_isTerminal)
      (G.preserves_terminal terminal_isTerminal) with ⟨e, _⟩
  exact ⟨e, CanIso.top e⟩

private theorem mkNatCanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E) :
    ∃ e : Iso (C := E) (F.obj natPure) (G.obj natPure), CanIso F G natPure e := by
  rcases isNNO_unique_iso (F.preserves_nno nno_isNNO) (G.preserves_nno nno_isNNO) with
    ⟨eT, eN, hz, hs, _⟩
  exact ⟨eN, CanIso.nat (CanIso.top eT) eN hz hs⟩

private theorem mkOmegaCanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E) :
    ∃ e : Iso (C := E) (F.obj omegaPure) (G.obj omegaPure), CanIso F G omegaPure e := by
  rcases isClassifier_iso_unique
      (F.preserves_classifier classifier_isSubobjectClassifier)
      (G.preserves_classifier classifier_isSubobjectClassifier) with ⟨eT, eΩ, hpb, _⟩
  exact ⟨eΩ, CanIso.omega (CanIso.top eT) eΩ hpb⟩

private theorem omegaIso_fg_canIso {E : Category.{u, v}} (T : StdTopos E)
    (F G : LogicalFunctor pureCat E) :
    CanIso F G omegaPure (Iso.trans (omegaIso T F) (omegaIso T G).symm) := by
  let eT := Iso.trans (topIso T F) (topIso T G).symm
  let eΩ := Iso.trans (omegaIso T F) (omegaIso T G).symm
  refine CanIso.omega (CanIso.top eT) eΩ ?_
  have hComm : E.comp eΩ.hom (F.map truePure) = E.comp (G.map truePure) eT.hom := by
    apply iso_isMono (omegaIso T G)
    dsimp [eΩ, eT, Iso.trans, Iso.symm]
    calc
      E.comp (omegaIso T G).hom (E.comp (E.comp (omegaIso T G).inv (omegaIso T F).hom) (F.map truePure))
        = E.comp (E.comp (omegaIso T G).hom (omegaIso T G).inv) (E.comp (omegaIso T F).hom (F.map truePure)) := by
          simp only [E.assoc]
      _ = E.comp T.trueMor (topIso T F).hom := by
          rw [(omegaIso T G).inv_hom, E.id_comp, omegaIso_comm T F]
      _ = E.comp (E.comp T.trueMor (topIso T G).hom) (E.comp (topIso T G).inv (topIso T F).hom) := by
          rw [E.assoc, ← E.assoc (topIso T G).hom, (topIso T G).inv_hom, E.id_comp]
      _ = E.comp (omegaIso T G).hom (E.comp (G.map truePure) (E.comp (topIso T G).inv (topIso T F).hom)) := by
          rw [← omegaIso_comm T G, E.assoc]
  exact isPullback_of_iso_square eT eΩ hComm

private theorem mkFibCanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E)
    {X Y S : PureOb} (f₀ : PureMor X.1 S.1) (g₀ : PureMor Y.1 S.1)
    {eX : Iso (C := E) (F.obj X) (G.obj X)} (hX : CanIso F G X eX)
    {eY : Iso (C := E) (F.obj Y) (G.obj Y)} (hY : CanIso F G Y eY)
    {eS : Iso (C := E) (F.obj S) (G.obj S)} (hS : CanIso F G S eS)
    (hSq1 : E.comp eS.hom (F.map (mkHom (X := X) (Y := S) f₀)) =
      E.comp (G.map (mkHom (X := X) (Y := S) f₀)) eX.hom)
    (hSq2 : E.comp eS.hom (F.map (mkHom (X := Y) (Y := S) g₀)) =
      E.comp (G.map (mkHom (X := Y) (Y := S) g₀)) eY.hom) :
    ∃ eP : Iso (C := E) (F.obj (fibPure f₀ g₀)) (G.obj (fibPure f₀ g₀)),
      CanIso F G (fibPure f₀ g₀) eP := by
  have hPb := pullback_of_rep_isPullback f₀ g₀
  rcases isPullback_iso_of_isos (F.preserves_pullback hPb) (G.preserves_pullback hPb)
      eX eY eS hSq1 hSq2 with ⟨eP, hp1, hp2⟩
  exact ⟨eP, CanIso.fib hX hY hS eP hp1 hp2⟩

private theorem mkProdCanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E)
    {X Y : PureOb}
    {eX : Iso (C := E) (F.obj X) (G.obj X)} (hX : CanIso F G X eX)
    {eY : Iso (C := E) (F.obj Y) (G.obj Y)} (hY : CanIso F G Y eY) :
    ∃ eP : Iso (C := E) (F.obj (prodPure X Y)) (G.obj (prodPure X Y)),
      CanIso F G (prodPure X Y) eP := by
  rcases mkTopCanIso F G with ⟨eT, hT⟩
  have hB1 : E.comp eT.hom (F.map (bangPure X)) = E.comp (G.map (bangPure X)) eX.hom := by
    rcases G.preserves_terminal terminal_isTerminal (F.obj X) with ⟨_, hU⟩
    exact (hU _).trans (hU _).symm
  have hB2 : E.comp eT.hom (F.map (bangPure Y)) = E.comp (G.map (bangPure Y)) eY.hom := by
    rcases G.preserves_terminal terminal_isTerminal (F.obj Y) with ⟨_, hU⟩
    exact (hU _).trans (hU _).symm
  exact mkFibCanIso F G ⟨Mor.bang X.1, Mor.bang_isPure X.2⟩ ⟨Mor.bang Y.1, Mor.bang_isPure Y.2⟩
    hX hY hT (by exact hB1) (by exact hB2)

private theorem mkExpCanIso {E : Category.{u, v}} (F G : LogicalFunctor pureCat E)
    {X Y : PureOb}
    {eX : Iso (C := E) (F.obj X) (G.obj X)} (hX : CanIso F G X eX)
    {eY : Iso (C := E) (F.obj Y) (G.obj Y)} (hY : CanIso F G Y eY) :
    ∃ eE : Iso (C := E) (F.obj (expPure Y X)) (G.obj (expPure Y X)),
      CanIso F G (expPure Y X) eE := by
  rcases isExponential_iso_of_isos
      (F.preserves_exponential (exp_isExponential X Y))
      (G.preserves_exponential (exp_isExponential X Y))
      eX eY with ⟨eE, eP, hp1, hp2, hev⟩
  exact ⟨eE, CanIso.exp hX hY eE eP hp1 hp2 hev⟩

private theorem chi_nat_helper {E : Category.{u, v}} {F G : LogicalFunctor pureCat E}
    {X Y : PureOb} (m₀ : PureMor X.1 Y.1)
    (mono : Mor.pi1 m₀.1 m₀.1 ≅ Mor.pi2 m₀.1 m₀.1) (hMonoPure : mono.isPure = true)
    {eX : Iso (C := E) (F.obj X) (G.obj X)}
    {eY : Iso (C := E) (F.obj Y) (G.obj Y)}
    {eT : Iso (C := E) (F.obj topPure) (G.obj topPure)}
    {eΩ : Iso (C := E) (F.obj omegaPure) (G.obj omegaPure)}
    (hpbΩ : IsPullback eΩ.hom (G.map truePure) (F.map truePure) eT.hom)
    (hSq : E.comp eY.hom (F.map (mkHom (X := X) (Y := Y) m₀)) =
      E.comp (G.map (mkHom (X := X) (Y := Y) m₀)) eX.hom) :
    E.comp eΩ.hom
        (F.map (mkHom (X := Y) (Y := omegaPure) ⟨Mor.chi mono, Mor.chi_isPure m₀.2 hMonoPure⟩)) =
      E.comp (G.map (mkHom (X := Y) (Y := omegaPure) ⟨Mor.chi mono, Mor.chi_isPure m₀.2 hMonoPure⟩))
        eY.hom := by
  have hPbPure := chi_isPullback_pure m₀ mono hMonoPure
  have hPbF := F.preserves_pullback hPbPure
  have hPbG := G.preserves_pullback hPbPure
  have hPbL := isPullback_symm (isPullback_pasting_comp
    (isPullback_symm hPbF) (isPullback_symm hpbΩ))
  have hPbSq := isPullback_of_iso_square eX eY hSq
  have hPbR := isPullback_symm (isPullback_pasting_comp
    (isPullback_symm hPbSq) (isPullback_symm hPbG))
  have hmF : IsMono (F.map (mkHom (X := X) (Y := Y) m₀)) :=
    F.preserves_mono ((isMono_iff_rep_kernelPair_eq m₀).mpr ⟨mono, hMonoPure⟩)
  rcases (G.preserves_classifier classifier_isSubobjectClassifier).2
      (F.map (mkHom (X := X) (Y := Y) m₀)) hmF with ⟨_, _, hUniq⟩
  have h1 := hUniq _ _ hPbL
  have h2 := hUniq _ _ hPbR
  exact h1.trans h2.symm

end CanIsoSection

-- ============================================================
-- 4. Simultaneous existence and naturality on all pure syntax
-- ============================================================

section MutualNaturality

mutual
  theorem wfOb_canIso {E : Category.{u, v}} (T : StdTopos E) (F G : LogicalFunctor pureCat E) :
      {r : RawOb} → WfOb r → r.isPure = true →
      ∀ (X : PureOb), X.1.raw = r → ∃ e : Iso (C := E) (F.obj X) (G.obj X), CanIso F G X e
    | _, .top, _, X, hX => by
      rcases mkTopCanIso F G with ⟨e, he⟩
      have hEq : topPure = X := PureOb.ext_raw hX.symm
      subst hEq
      exact ⟨e, he⟩
    | _, .nat, _, X, hX => by
      rcases mkNatCanIso F G with ⟨e, he⟩
      have hEq : natPure = X := PureOb.ext_raw hX.symm
      subst hEq
      exact ⟨e, he⟩
    | _, .omega, _, X, hX => by
      rcases mkOmegaCanIso F G with ⟨e, he⟩
      have hEq : omegaPure = X := PureOb.ext_raw hX.symm
      subst hEq
      exact ⟨e, he⟩
    | _, .exp (Y := rY) (X := rX) hY hX, hPure, P, hP => by
      simp only [RawOb.isPure, Bool.and_eq_true] at hPure
      let Y₀ := pureObOf rY hY hPure.1
      let X₀ := pureObOf rX hX hPure.2
      rcases wfOb_canIso T F G hX hPure.2 X₀ rfl with ⟨eX, hcX⟩
      rcases wfOb_canIso T F G hY hPure.1 Y₀ rfl with ⟨eY, hcY⟩
      rcases mkExpCanIso F G hcX hcY with ⟨eE, hcE⟩
      have hEq : expPure Y₀ X₀ = P := PureOb.ext_raw hP.symm
      subst hEq
      exact ⟨eE, hcE⟩
    | _, .fib (X := rX) (Y := rY) (S := rS) (f := rf) (g := rg) hX hY hS hf hg, hPure, P, hP => by
      simp only [RawOb.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX hX hPure.1.1.1.1
      let Y₀ := pureObOf rY hY hPure.1.1.1.2
      let S₀ := pureObOf rS hS hPure.1.1.2
      let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
      let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw rg hg, hPure.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 X₀ S₀ rfl rfl f₀ rfl with
        ⟨eX, eS₁, hcX, hcS₁, hSq1⟩
      rcases wfMor_canIso_nat T F G hg hPure.2 Y₀ S₀ rfl rfl g₀ rfl with
        ⟨eY, eS₂, hcY, hcS₂, hSq2⟩
      have hSEq : eS₂ = eS₁ := canIso_unique hcS₂ hcS₁
      subst hSEq
      rcases mkFibCanIso F G f₀ g₀ hcX hcY hcS₁ hSq1 hSq2 with ⟨eP, hcP⟩
      have hEq : fibPure f₀ g₀ = P := PureOb.ext_raw hP.symm
      subst hEq
      exact ⟨eP, hcP⟩

  theorem wfMor_canIso_nat {E : Category.{u, v}} (T : StdTopos E) (F G : LogicalFunctor pureCat E) :
      {m : RawMor} → {rX rY : RawOb} → WfMor m rX rY → m.isPure = true →
      ∀ (X Y : PureOb), X.1.raw = rX → Y.1.raw = rY →
      ∀ (f : PureMor X.1 Y.1), f.1.raw = m →
      ∃ (eX : Iso (C := E) (F.obj X) (G.obj X)) (eY : Iso (C := E) (F.obj Y) (G.obj Y)),
        CanIso F G X eX ∧ CanIso F G Y eY ∧
        E.comp eY.hom (F.map (mkHom (X := X) (Y := Y) f)) =
          E.comp (G.map (mkHom (X := X) (Y := Y) f)) eX.hom
    | _, _, _, .id hX, hPure, X, Y, hXr, hYr, f, hfRaw => by
      rcases wfOb_canIso T F G hX hPure X hXr with ⟨eX, hcX⟩
      have hEq : X = Y := PureOb.ext_raw (hXr.trans hYr.symm)
      subst hEq
      refine ⟨eX, eX, hcX, hcX, ?_⟩
      let f₀ : PureMor X.1 X.1 := ⟨Mor.id, Mor.id_isPure X.2⟩
      rw [mkHom_eq_raw f f₀ (by rw [hfRaw]; have hId : f₀.1.raw = RawMor.id X.1.raw := rfl; rw [hId, hXr])]
      change E.comp eX.hom (F.map (pureCat.id X)) = E.comp (G.map (pureCat.id X)) eX.hom
      rw [F.map_id, G.map_id, E.comp_id, E.id_comp]
    | _, _, _, .comp (X := rX) (Y := rY) (Z := rZ) (f := rf) (g := rg) hf hg,
        hPure, X, Z, hXr, hZr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let Y := pureObOf rY (wfOb_of_wfMor hf).1 hPure.1.1.1.2
      let f₀ : PureMor Y.1 Z.1 := ⟨Mor.ofRaw rf (by rw [hZr]; exact hf), hPure.1.2⟩
      let g₀ : PureMor X.1 Y.1 := ⟨Mor.ofRaw rg (by rw [hXr]; exact hg), hPure.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 Y Z rfl hZr f₀ rfl with
        ⟨eY₁, eZ, hcY₁, hcZ, hNatF⟩
      rcases wfMor_canIso_nat T F G hg hPure.2 X Y hXr rfl g₀ rfl with
        ⟨eX, eY₂, hcX, hcY₂, hNatG⟩
      rw [canIso_unique hcY₂ hcY₁] at hNatG
      refine ⟨eX, eZ, hcX, hcZ, ?_⟩
      let fg₀ : PureMor X.1 Z.1 := ⟨f₀.1 ∘ g₀.1, Mor.comp_isPure f₀.2 g₀.2⟩
      rw [mkHom_eq_raw f fg₀
        (by rw [hfRaw]; have hFg : fg₀.1.raw = RawMor.comp X.1.raw rY Z.1.raw rf rg := rfl
            rw [hFg, hXr, hZr])]
      change E.comp eZ.hom (F.map (pureCat.comp (mkHom f₀) (mkHom g₀))) =
        E.comp (G.map (pureCat.comp (mkHom f₀) (mkHom g₀))) eX.hom
      calc
        E.comp eZ.hom (F.map (pureCat.comp (mkHom f₀) (mkHom g₀)))
          = E.comp (E.comp eZ.hom (F.map (mkHom f₀))) (F.map (mkHom g₀)) := by
            rw [F.map_comp, ← E.assoc]
        _ = E.comp (E.comp (G.map (mkHom f₀)) eY₁.hom) (F.map (mkHom g₀)) := by
            rw [hNatF]
        _ = E.comp (G.map (mkHom f₀)) (E.comp eY₁.hom (F.map (mkHom g₀))) := E.assoc _ _ _
        _ = E.comp (G.map (mkHom f₀)) (E.comp (G.map (mkHom g₀)) eX.hom) := by rw [hNatG]
        _ = E.comp (G.map (pureCat.comp (mkHom f₀) (mkHom g₀))) eX.hom := by
            rw [G.map_comp, ← E.assoc]
    | _, _, _, .bang hX, hPure, X, Y, hXr, hYr, f, _ => by
      rcases wfOb_canIso T F G hX hPure X hXr with ⟨eX, hcX⟩
      rcases mkTopCanIso F G with ⟨eT, hcT⟩
      have hYEq : topPure = Y := PureOb.ext_raw hYr.symm
      subst hYEq
      refine ⟨eX, eT, hcX, hcT, ?_⟩
      rcases G.preserves_terminal terminal_isTerminal (F.obj X) with ⟨_, hU⟩
      exact (hU _).trans (hU _).symm
    | _, _, _, .pi1 (X := rX) (Y := rY) (S := rS) (f := rf) (g := rg) hf hg,
        hPure, P, X, hPr, hXr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX (wfOb_of_wfMor hf).1 hPure.1.1.1.1
      let Y₀ := pureObOf rY (wfOb_of_wfMor hg).1 hPure.1.1.1.2
      let S₀ := pureObOf rS (wfOb_of_wfMor hf).2 hPure.1.1.2
      let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
      let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw rg hg, hPure.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 X₀ S₀ rfl rfl f₀ rfl with
        ⟨eX, eS₁, hcX, hcS₁, hSq1⟩
      rcases wfMor_canIso_nat T F G hg hPure.2 Y₀ S₀ rfl rfl g₀ rfl with
        ⟨eY, eS₂, hcY, hcS₂, hSq2⟩
      have hSEq : eS₂ = eS₁ := canIso_unique hcS₂ hcS₁
      subst hSEq
      rcases mkFibCanIso F G f₀ g₀ hcX hcY hcS₁ hSq1 hSq2 with ⟨eP, hcP⟩
      rcases canIso_fib_inv hcP with ⟨eX', eY', _, hcX', _, _, hp1, _⟩
      rw [canIso_unique hcX' hcX] at hp1
      have hPEq : P = fibPure f₀ g₀ := PureOb.ext_raw hPr
      have hXEq : X = X₀ := PureOb.ext_raw hXr
      subst hPEq; subst hXEq
      refine ⟨eP, eX, hcP, hcX, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.pi1 f₀.1 g₀.1, Mor.pi1_isPure f₀.2 g₀.2⟩ (by rw [hfRaw]; rfl)]
      exact hp1.symm
    | _, _, _, .pi2 (X := rX) (Y := rY) (S := rS) (f := rf) (g := rg) hf hg,
        hPure, P, Y, hPr, hYr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX (wfOb_of_wfMor hf).1 hPure.1.1.1.1
      let Y₀ := pureObOf rY (wfOb_of_wfMor hg).1 hPure.1.1.1.2
      let S₀ := pureObOf rS (wfOb_of_wfMor hf).2 hPure.1.1.2
      let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
      let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw rg hg, hPure.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 X₀ S₀ rfl rfl f₀ rfl with
        ⟨eX, eS₁, hcX, hcS₁, hSq1⟩
      rcases wfMor_canIso_nat T F G hg hPure.2 Y₀ S₀ rfl rfl g₀ rfl with
        ⟨eY, eS₂, hcY, hcS₂, hSq2⟩
      have hSEq : eS₂ = eS₁ := canIso_unique hcS₂ hcS₁
      subst hSEq
      rcases mkFibCanIso F G f₀ g₀ hcX hcY hcS₁ hSq1 hSq2 with ⟨eP, hcP⟩
      rcases canIso_fib_inv hcP with ⟨_, eY', _, _, hcY', _, _, hp2⟩
      rw [canIso_unique hcY' hcY] at hp2
      have hPEq : P = fibPure f₀ g₀ := PureOb.ext_raw hPr
      have hYEq : Y = Y₀ := PureOb.ext_raw hYr
      subst hPEq; subst hYEq
      refine ⟨eP, eY, hcP, hcY, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.pi2 f₀.1 g₀.1, Mor.pi2_isPure f₀.2 g₀.2⟩ (by rw [hfRaw]; rfl)]
      exact hp2.symm
    | _, _, _, .fib (X := rX) (Y := rY) (S := rS) (Z := rZ)
          (f := rf) (g := rg) (u := ru) (v := rv) (p := rp) hf hg hu hv hp,
        hPure, Z, P, hZr, hPr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX (wfOb_of_wfMor hf).1 hPure.1.1.1.1.1.1.1.1
      let Y₀ := pureObOf rY (wfOb_of_wfMor hg).1 hPure.1.1.1.1.1.1.1.2
      let S₀ := pureObOf rS (wfOb_of_wfMor hf).2 hPure.1.1.1.1.1.1.2
      let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.1.1.1.2⟩
      let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw rg hg, hPure.1.1.1.2⟩
      let u₀ : PureMor Z.1 X₀.1 := ⟨Mor.ofRaw ru (by rw [hZr]; exact hu), hPure.1.1.2⟩
      let v₀ : PureMor Z.1 Y₀.1 := ⟨Mor.ofRaw rv (by rw [hZr]; exact hv), hPure.1.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.1.1.1.2 X₀ S₀ rfl rfl f₀ rfl with
        ⟨eX, eS₁, hcX, hcS₁, hSqF⟩
      rcases wfMor_canIso_nat T F G hg hPure.1.1.1.2 Y₀ S₀ rfl rfl g₀ rfl with
        ⟨eY, eS₂, hcY, hcS₂, hSqG⟩
      rcases wfMor_canIso_nat T F G hu hPure.1.1.2 Z X₀ hZr rfl u₀ rfl with
        ⟨eZ₁, eX₂, hcZ₁, hcX₂, hSqU⟩
      rcases wfMor_canIso_nat T F G hv hPure.1.2 Z Y₀ hZr rfl v₀ rfl with
        ⟨eZ₂, eY₂, hcZ₂, hcY₂, hSqV⟩
      rw [canIso_unique hcS₂ hcS₁] at hSqG
      rw [canIso_unique hcX₂ hcX] at hSqU
      rw [canIso_unique hcY₂ hcY] at hSqV
      rw [canIso_unique hcZ₂ hcZ₁] at hSqV
      rcases mkFibCanIso F G f₀ g₀ hcX hcY hcS₁ hSqF hSqG with ⟨eP, hcP⟩
      rcases canIso_fib_inv hcP with ⟨eX', eY', _, hcX', hcY', _, hp1, hp2⟩
      rw [canIso_unique hcX' hcX] at hp1
      rw [canIso_unique hcY' hcY] at hp2
      have hPEq : P = fibPure f₀ g₀ := PureOb.ext_raw hPr
      subst hPEq
      have hp' : WfProof rp Z.1.raw S₀.1.raw (f₀.1 ∘ u₀.1).raw (g₀.1 ∘ v₀.1).raw := by
        change WfProof rp Z.1.raw rS (RawMor.comp Z.1.raw rX rS rf ru) (RawMor.comp Z.1.raw rY rS rg rv)
        rw [hZr]
        exact hp
      let pSyn : (f₀.1 ∘ u₀.1) ≅ (g₀.1 ∘ v₀.1) := Proof.ofRaw rp hp'
      have hpSynPure : pSyn.isPure = true := hPure.2
      let fibRep : PureMor Z.1 (fibPure f₀ g₀).1 :=
        ⟨Mor.fib f₀.1 g₀.1 u₀.1 v₀.1 pSyn,
          Mor.fib_isPure f₀.2 g₀.2 u₀.2 v₀.2 hpSynPure⟩
      have hFib1 : pureCat.comp (pi1Pure f₀ g₀) (mkHom fibRep) = mkHom (X := Z) (Y := X₀) u₀ :=
        mkHom_eq _ _ (Protop.Proof.fib1 f₀.1 g₀.1 u₀.1 v₀.1 pSyn)
          (Protop.Proof.fib1_isPure f₀.2 g₀.2 u₀.2 v₀.2 hpSynPure)
      have hFib2 : pureCat.comp (pi2Pure f₀ g₀) (mkHom fibRep) = mkHom (X := Z) (Y := Y₀) v₀ :=
        mkHom_eq _ _ (Protop.Proof.fib2 f₀.1 g₀.1 u₀.1 v₀.1 pSyn)
          (Protop.Proof.fib2_isPure f₀.2 g₀.2 u₀.2 v₀.2 hpSynPure)
      have hFibEq : pureCat.comp (mkHom f₀) (mkHom u₀) = pureCat.comp (mkHom g₀) (mkHom v₀) :=
        mkHom_eq _ _ pSyn hpSynPure
      have hpbG := G.preserves_pullback (pullback_of_rep_isPullback f₀ g₀)
      have hL1 : E.comp (G.map (pi1Pure f₀ g₀)) (E.comp eP.hom (F.map (mkHom fibRep))) =
          E.comp (G.map (mkHom u₀)) eZ₁.hom := by
        calc
          E.comp (G.map (pi1Pure f₀ g₀)) (E.comp eP.hom (F.map (mkHom fibRep)))
            = E.comp (E.comp (G.map (pi1Pure f₀ g₀)) eP.hom) (F.map (mkHom fibRep)) :=
              (E.assoc _ _ _).symm
          _ = E.comp (E.comp eX.hom (F.map (pi1Pure f₀ g₀))) (F.map (mkHom fibRep)) := by
              rw [hp1]
          _ = E.comp eX.hom (F.map (pureCat.comp (pi1Pure f₀ g₀) (mkHom fibRep))) := by
              rw [E.assoc, ← F.map_comp]
          _ = E.comp eX.hom (F.map (mkHom u₀)) := by rw [hFib1]
          _ = E.comp (G.map (mkHom u₀)) eZ₁.hom := hSqU
      have hL2 : E.comp (G.map (pi2Pure f₀ g₀)) (E.comp eP.hom (F.map (mkHom fibRep))) =
          E.comp (G.map (mkHom v₀)) eZ₁.hom := by
        calc
          E.comp (G.map (pi2Pure f₀ g₀)) (E.comp eP.hom (F.map (mkHom fibRep)))
            = E.comp (E.comp (G.map (pi2Pure f₀ g₀)) eP.hom) (F.map (mkHom fibRep)) :=
              (E.assoc _ _ _).symm
          _ = E.comp (E.comp eY.hom (F.map (pi2Pure f₀ g₀))) (F.map (mkHom fibRep)) := by
              rw [hp2]
          _ = E.comp eY.hom (F.map (pureCat.comp (pi2Pure f₀ g₀) (mkHom fibRep))) := by
              rw [E.assoc, ← F.map_comp]
          _ = E.comp eY.hom (F.map (mkHom v₀)) := by rw [hFib2]
          _ = E.comp (G.map (mkHom v₀)) eZ₁.hom := hSqV
      have hR1 : E.comp (G.map (pi1Pure f₀ g₀)) (E.comp (G.map (mkHom fibRep)) eZ₁.hom) =
          E.comp (G.map (mkHom u₀)) eZ₁.hom := by
        rw [← E.assoc, ← G.map_comp, hFib1]
      have hR2 : E.comp (G.map (pi2Pure f₀ g₀)) (E.comp (G.map (mkHom fibRep)) eZ₁.hom) =
          E.comp (G.map (mkHom v₀)) eZ₁.hom := by
        rw [← E.assoc, ← G.map_comp, hFib2]
      have hCommG : E.comp (G.map (mkHom f₀)) (E.comp (G.map (mkHom u₀)) eZ₁.hom) =
          E.comp (G.map (mkHom g₀)) (E.comp (G.map (mkHom v₀)) eZ₁.hom) := by
        rw [← E.assoc, ← E.assoc, ← G.map_comp, ← G.map_comp, hFibEq]
      rcases hpbG.2 _ _ hCommG with ⟨_, _, hUniq⟩
      refine ⟨eZ₁, eP, hcZ₁, hcP, ?_⟩
      rw [mkHom_eq_raw f fibRep
        (by rw [hfRaw]; have hFibR : fibRep.1.raw = RawMor.fib rX rY rS Z.1.raw rf rg ru rv rp := rfl
            rw [hFibR, hZr])]
      exact (hUniq _ hL1 hL2).trans (hUniq _ hR1 hR2).symm
    | _, _, _, .eval (X := rX) (Y := rY) hX hY, hPure, P, Y, hPr, hYr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX hX hPure.1
      let Y₀ := pureObOf rY hY hPure.2
      rcases wfOb_canIso T F G hX hPure.1 X₀ rfl with ⟨eX, hcX⟩
      rcases wfOb_canIso T F G hY hPure.2 Y₀ rfl with ⟨eY, hcY⟩
      rcases mkExpCanIso F G hcX hcY with ⟨eE, hcE⟩
      rcases mkProdCanIso F G hcE hcX with ⟨eProd, hcProd⟩
      rcases canIso_exp_inv hcE with ⟨eX', eY', eP, hcX', hcY', hp1, hp2, hev⟩
      rw [canIso_unique hcX' hcX] at hp2
      rw [canIso_unique hcY' hcY] at hev
      rcases canIso_prod_inv hcProd with ⟨eE'', eX'', hcE'', hcX'', hpProd1, hpProd2⟩
      rw [canIso_unique hcE'' hcE] at hpProd1
      rw [canIso_unique hcX'' hcX] at hpProd2
      have hpeq : eProd.hom = eP := by
        have hProdG : IsProduct (C := E)
            (G.map (fstPure (X := expPure Y₀ X₀) (Y := X₀)))
            (G.map (sndPure (X := expPure Y₀ X₀) (Y := X₀))) :=
          G.preserves_product terminal_isTerminal (prod_isProduct (expPure Y₀ X₀) X₀)
        rcases hProdG (E.comp eE.hom (F.map (fstPure (X := expPure Y₀ X₀) (Y := X₀))))
            (E.comp eX.hom (F.map (sndPure (X := expPure Y₀ X₀) (Y := X₀)))) with ⟨_, _, hUniq⟩
        exact (hUniq eProd.hom hpProd1 hpProd2).trans (hUniq eP hp1 hp2).symm
      have hPEq : P = prodPure (expPure Y₀ X₀) X₀ := PureOb.ext_raw hPr
      have hYEq : Y = Y₀ := PureOb.ext_raw hYr
      subst hPEq; subst hYEq
      refine ⟨eProd, eY, hcProd, hcY, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.eval, Mor.eval_isPure X₀.2 Y₀.2⟩ (by rw [hfRaw]; rfl)]
      change E.comp eY.hom (F.map (evalPure (X := X₀) (Y := Y₀))) =
        E.comp (G.map (evalPure (X := X₀) (Y := Y₀))) eProd.hom
      rw [hpeq]
      exact hev.symm
    | _, _, _, .curry (X := rX) (Y := rY) (Z := rZ) (f := rf) hX hY hZ hf,
        hPure, Z, E₀, hZr, hEr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX hX hPure.1.1.1
      let Y₀ := pureObOf rY hY hPure.1.1.2
      let Z₀ := pureObOf rZ hZ hPure.1.2
      let f₀ : PureMor (prodPure Z₀ X₀).1 Y₀.1 := ⟨Mor.ofRaw rf hf, hPure.2⟩
      rcases wfOb_canIso T F G hX hPure.1.1.1 X₀ rfl with ⟨eX, hcX⟩
      rcases wfMor_canIso_nat T F G hf hPure.2 (prodPure Z₀ X₀) Y₀ rfl rfl f₀ rfl with
        ⟨eProdZX, eY, hcProdZX, hcY, hSqF⟩
      rcases wfOb_canIso T F G hZ hPure.1.2 Z₀ rfl with ⟨eZ, hcZ⟩
      rcases mkProdCanIso F G hcZ hcX with ⟨eProdZX', hcProdZX'⟩
      rcases canIso_prod_inv hcProdZX' with ⟨eZ', eX', hcZ', hcX', hpf1, hpf2⟩
      rw [canIso_unique hcZ' hcZ] at hpf1
      rw [canIso_unique hcX' hcX] at hpf2
      rw [canIso_unique hcProdZX' hcProdZX] at hpf1 hpf2
      rcases mkExpCanIso F G hcX hcY with ⟨eE, hcE⟩
      rcases canIso_exp_inv hcE with ⟨eX'', eY'', eP, hcX'', hcY'', hp1, hp2, hev⟩
      rw [canIso_unique hcX'' hcX] at hp2
      rw [canIso_unique hcY'' hcY] at hev
      have hZEq : Z = Z₀ := PureOb.ext_raw hZr
      have hEEq : E₀ = expPure Y₀ X₀ := PureOb.ext_raw hEr
      subst hZEq; subst hEEq
      let g₀ : PureMor Z₀.1 (expPure Y₀ X₀).1 := ⟨Mor.curry f₀.1, Mor.curry_isPure f₀.2⟩
      let σ : pureCat.Hom (prodPure Z₀ X₀) (prodPure (expPure Y₀ X₀) X₀) :=
        mkHom ⟨Mor.pair (g₀.1 ∘ Mor.fst) Mor.snd,
          Mor.pair_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z₀.2 X₀.2))
            (Mor.snd_isPure Z₀.2 X₀.2)⟩
      have hPair1 : pureCat.comp (fstPure (X := expPure Y₀ X₀) (Y := X₀)) σ =
          pureCat.comp (mkHom (X := Z₀) (Y := expPure Y₀ X₀) g₀) (fstPure (X := Z₀) (Y := X₀)) :=
        mkHom_eq _ _ (Protop.Proof.pair1 (g₀.1 ∘ Mor.fst) Mor.snd)
          (Protop.Proof.pair1_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z₀.2 X₀.2))
            (Mor.snd_isPure Z₀.2 X₀.2))
      have hPair2 : pureCat.comp (sndPure (X := expPure Y₀ X₀) (Y := X₀)) σ =
          sndPure (X := Z₀) (Y := X₀) :=
        mkHom_eq _ _ (Protop.Proof.pair2 (g₀.1 ∘ Mor.fst) Mor.snd)
          (Protop.Proof.pair2_isPure (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z₀.2 X₀.2))
            (Mor.snd_isPure Z₀.2 X₀.2))
      let eP' : E.Hom (F.obj (prodPure Z₀ X₀)) (G.obj (prodPure (expPure Y₀ X₀) X₀)) :=
        E.comp eP (F.map σ)
      have hL1 : E.comp (G.map (fstPure (X := expPure Y₀ X₀) (Y := X₀))) eP' =
          E.comp (E.comp eE.hom (F.map (mkHom g₀))) (F.map (fstPure (X := Z₀) (Y := X₀))) := by
        dsimp [eP']
        rw [← E.assoc, hp1, E.assoc, ← F.map_comp, hPair1, F.map_comp, ← E.assoc]
      have hL2 : E.comp (G.map (sndPure (X := expPure Y₀ X₀) (Y := X₀))) eP' =
          E.comp eX.hom (F.map (sndPure (X := Z₀) (Y := X₀))) := by
        dsimp [eP']
        rw [← E.assoc, hp2, E.assoc, ← F.map_comp, hPair2]
      have hBeta : pureCat.comp (evalPure (X := X₀) (Y := Y₀)) σ = mkHom (X := prodPure Z₀ X₀) (Y := Y₀) f₀ :=
        mkHom_eq _ _ (Protop.Proof.curryEval f₀.1)
          (Protop.Proof.curryEval_isPure f₀.2
            (Protop.Proof.term_isPure
              (Mor.comp_isPure (Mor.bang_isPure (expPure Y₀ X₀).2)
                (Mor.comp_isPure g₀.2 (Mor.fst_isPure Z₀.2 X₀.2)))
              (Mor.comp_isPure (Mor.bang_isPure X₀.2) (Mor.snd_isPure Z₀.2 X₀.2))))
      have hLev : E.comp (G.map (evalPure (X := X₀) (Y := Y₀))) eP' =
          E.comp eY.hom (F.map (mkHom f₀)) := by
        dsimp [eP']
        rw [← E.assoc, hev, E.assoc, ← F.map_comp, hBeta]
      let gP' : E.Hom (F.obj (prodPure Z₀ X₀)) (G.obj (prodPure (expPure Y₀ X₀) X₀)) :=
        E.comp (G.map σ) eProdZX.hom
      have hR1 : E.comp (G.map (fstPure (X := expPure Y₀ X₀) (Y := X₀))) gP' =
          E.comp (E.comp (G.map (mkHom g₀)) eZ.hom) (F.map (fstPure (X := Z₀) (Y := X₀))) := by
        dsimp [gP']
        rw [← E.assoc, ← G.map_comp, hPair1, G.map_comp, E.assoc, hpf1, ← E.assoc]
      have hR2 : E.comp (G.map (sndPure (X := expPure Y₀ X₀) (Y := X₀))) gP' =
          E.comp eX.hom (F.map (sndPure (X := Z₀) (Y := X₀))) := by
        dsimp [gP']
        rw [← E.assoc, ← G.map_comp, hPair2, hpf2]
      have hRev : E.comp (G.map (evalPure (X := X₀) (Y := Y₀))) gP' =
          E.comp eY.hom (F.map (mkHom f₀)) := by
        dsimp [gP']
        rw [← E.assoc, ← G.map_comp, hBeta, hSqF]
      have hProdF : IsProduct (C := E)
          (F.map (fstPure (X := Z₀) (Y := X₀)))
          (F.map (sndPure (X := Z₀) (Y := X₀))) :=
        F.preserves_product terminal_isTerminal (prod_isProduct Z₀ X₀)
      have hProdX : IsProduct (C := E)
          (F.map (fstPure (X := Z₀) (Y := X₀)))
          (E.comp eX.hom (F.map (sndPure (X := Z₀) (Y := X₀)))) :=
        isProduct_comp_right_iso hProdF eX
      have hExpG := G.preserves_exponential (exp_isExponential X₀ Y₀)
      rcases hExpG.2 _ _ hProdX (E.comp eY.hom (F.map (mkHom f₀))) with ⟨_, _, hUniq⟩
      refine ⟨eZ, eE, hcZ, hcE, ?_⟩
      rw [mkHom_eq_raw f g₀ (by rw [hfRaw]; rfl)]
      exact (hUniq _ eP' hL1 hL2 hLev).trans (hUniq _ gP' hR1 hR2 hRev).symm
    | _, _, _, .zero, _, X, Y, hXr, hYr, f, hfRaw => by
      rcases mkTopCanIso F G with ⟨eT, hcT⟩
      rcases mkNatCanIso F G with ⟨eN, hcN⟩
      rcases canIso_nat_inv hcN with ⟨eT', hcT', hz, _⟩
      rw [canIso_unique hcT' hcT] at hz
      have hXEq : X = topPure := PureOb.ext_raw hXr
      have hYEq : Y = natPure := PureOb.ext_raw hYr
      subst hXEq; subst hYEq
      refine ⟨eT, eN, hcT, hcN, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.zero, Mor.zero_isPure⟩ (by rw [hfRaw]; rfl)]
      exact hz
    | _, _, _, .suc, _, X, Y, hXr, hYr, f, hfRaw => by
      rcases mkNatCanIso F G with ⟨eN, hcN⟩
      rcases canIso_nat_inv hcN with ⟨_, _, _, hs⟩
      have hXEq : X = natPure := PureOb.ext_raw hXr
      have hYEq : Y = natPure := PureOb.ext_raw hYr
      subst hXEq; subst hYEq
      refine ⟨eN, eN, hcN, hcN, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.suc, Mor.suc_isPure⟩ (by rw [hfRaw]; rfl)]
      exact hs
    | _, _, _, .natRec (X := rX) (z := rz) (s := rs) hz hs, hPure, N, X, hNr, hXr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX (wfOb_of_wfMor hz).2 hPure.1.1
      let z₀ : PureMor topPure.1 X₀.1 := ⟨Mor.ofRaw rz hz, hPure.1.2⟩
      let s₀ : PureMor X₀.1 X₀.1 := ⟨Mor.ofRaw rs hs, hPure.2⟩
      rcases wfMor_canIso_nat T F G hz hPure.1.2 topPure X₀ rfl rfl z₀ rfl with
        ⟨eT, eX₁, hcT, hcX₁, hSqZ⟩
      rcases wfMor_canIso_nat T F G hs hPure.2 X₀ X₀ rfl rfl s₀ rfl with
        ⟨eX₂, eX₃, hcX₂, hcX₃, hSqS⟩
      rw [canIso_unique hcX₂ hcX₁, canIso_unique hcX₃ hcX₁] at hSqS
      rcases mkNatCanIso F G with ⟨eN, hcN⟩
      rcases canIso_nat_inv hcN with ⟨eT', hcT', hzN, hsN⟩
      rw [canIso_unique hcT' hcT] at hzN
      have hNEq : N = natPure := PureOb.ext_raw hNr
      have hXEq : X = X₀ := PureOb.ext_raw hXr
      subst hNEq; subst hXEq
      let rec₀ : PureMor natPure.1 X₀.1 := ⟨Mor.natRec z₀.1 s₀.1, Mor.natRec_isPure z₀.2 s₀.2⟩
      have hRecZ : pureCat.comp (mkHom rec₀) zeroPure = mkHom (X := topPure) (Y := X₀) z₀ :=
        mkHom_eq _ _ (Protop.Proof.recZ z₀.1 s₀.1) (Protop.Proof.recZ_isPure z₀.2 s₀.2)
      have hRecS : pureCat.comp (mkHom rec₀) sucPure =
          pureCat.comp (mkHom (X := X₀) (Y := X₀) s₀) (mkHom rec₀) :=
        mkHom_eq _ _ (Protop.Proof.recS z₀.1 s₀.1) (Protop.Proof.recS_isPure z₀.2 s₀.2)
      have hNnoF := F.preserves_nno nno_isNNO
      have hZcomm : E.comp (E.comp eX₁.hom (F.map (mkHom rec₀))) (F.map zeroPure) =
          E.comp (G.map (mkHom z₀)) eT.hom := by
        rw [E.assoc, ← F.map_comp, hRecZ]
        exact hSqZ
      have hScomm : E.comp (E.comp eX₁.hom (F.map (mkHom rec₀))) (F.map sucPure) =
          E.comp (G.map (mkHom s₀)) (E.comp eX₁.hom (F.map (mkHom rec₀))) := by
        rw [E.assoc, ← F.map_comp, hRecS, F.map_comp, ← E.assoc, hSqS, E.assoc]
      have hZcommR : E.comp (E.comp (G.map (mkHom rec₀)) eN.hom) (F.map zeroPure) =
          E.comp (G.map (mkHom z₀)) eT.hom := by
        rw [E.assoc, hzN, ← E.assoc, ← G.map_comp, hRecZ]
      have hScommR : E.comp (E.comp (G.map (mkHom rec₀)) eN.hom) (F.map sucPure) =
          E.comp (G.map (mkHom s₀)) (E.comp (G.map (mkHom rec₀)) eN.hom) := by
        rw [E.assoc, hsN, ← E.assoc, ← E.assoc, ← G.map_comp, hRecS, G.map_comp]
      rcases hNnoF.2
          (E.comp eX₁.inv (E.comp (G.map (mkHom z₀)) eT.hom))
          (E.comp eX₁.inv (E.comp (G.map (mkHom s₀)) eX₁.hom)) with ⟨_, _, hUniq⟩
      have hA := hUniq (F.map (mkHom rec₀))
        (by
          calc
            E.comp (F.map (mkHom rec₀)) (F.map zeroPure)
              = E.comp (E.id (F.obj X₀)) (E.comp (F.map (mkHom rec₀)) (F.map zeroPure)) := (E.id_comp _).symm
            _ = E.comp eX₁.inv (E.comp (E.comp eX₁.hom (F.map (mkHom rec₀))) (F.map zeroPure)) := by
                rw [← eX₁.hom_inv, E.assoc, E.assoc]
            _ = E.comp eX₁.inv (E.comp (G.map (mkHom z₀)) eT.hom) := by rw [hZcomm])
        (by
          calc
            E.comp (F.map (mkHom rec₀)) (F.map sucPure)
              = E.comp (E.id (F.obj X₀)) (E.comp (F.map (mkHom rec₀)) (F.map sucPure)) := (E.id_comp _).symm
            _ = E.comp eX₁.inv (E.comp (E.comp eX₁.hom (F.map (mkHom rec₀))) (F.map sucPure)) := by
                rw [← eX₁.hom_inv, E.assoc, E.assoc]
            _ = E.comp eX₁.inv (E.comp (G.map (mkHom s₀)) (E.comp eX₁.hom (F.map (mkHom rec₀)))) := by
                rw [hScomm]
            _ = E.comp (E.comp eX₁.inv (E.comp (G.map (mkHom s₀)) eX₁.hom)) (F.map (mkHom rec₀)) := by
                simp only [E.assoc])
      have hB := hUniq (E.comp eX₁.inv (E.comp (G.map (mkHom rec₀)) eN.hom))
        (by rw [E.assoc, hZcommR])
        (by
          calc
            E.comp (E.comp eX₁.inv (E.comp (G.map (mkHom rec₀)) eN.hom)) (F.map sucPure)
              = E.comp eX₁.inv (E.comp (E.comp (G.map (mkHom rec₀)) eN.hom) (F.map sucPure)) := by
                  simp only [E.assoc]
            _ = E.comp eX₁.inv (E.comp (G.map (mkHom s₀)) (E.comp (G.map (mkHom rec₀)) eN.hom)) := by
                  rw [hScommR]
            _ = E.comp eX₁.inv (E.comp (E.comp (G.map (mkHom s₀)) (E.id (G.obj X₀)))
                  (E.comp (G.map (mkHom rec₀)) eN.hom)) := by rw [E.comp_id]
            _ = E.comp eX₁.inv (E.comp (E.comp (G.map (mkHom s₀)) (E.comp eX₁.hom eX₁.inv))
                  (E.comp (G.map (mkHom rec₀)) eN.hom)) := by rw [← eX₁.inv_hom]
            _ = E.comp (E.comp eX₁.inv (E.comp (G.map (mkHom s₀)) eX₁.hom))
                  (E.comp eX₁.inv (E.comp (G.map (mkHom rec₀)) eN.hom)) := by simp only [E.assoc])
      have hEqInv : F.map (mkHom rec₀) =
          E.comp eX₁.inv (E.comp (G.map (mkHom rec₀)) eN.hom) := hA.trans hB.symm
      refine ⟨eN, eX₁, hcN, hcX₁, ?_⟩
      rw [mkHom_eq_raw f rec₀ (by rw [hfRaw]; rfl)]
      calc
        E.comp eX₁.hom (F.map (mkHom rec₀))
          = E.comp eX₁.hom (E.comp eX₁.inv (E.comp (G.map (mkHom rec₀)) eN.hom)) := by
            rw [hEqInv]
        _ = E.comp (G.map (mkHom rec₀)) eN.hom := by
            rw [← E.assoc, eX₁.inv_hom, E.id_comp]
    | _, _, _, .true, _, X, Y, hXr, hYr, f, hfRaw => by
      rcases mkTopCanIso F G with ⟨eT, hcT⟩
      rcases mkOmegaCanIso F G with ⟨eΩ, hcΩ⟩
      rcases canIso_omega_inv hcΩ with ⟨eT', hcT', hpb⟩
      rw [canIso_unique hcT' hcT] at hpb
      have hXEq : X = topPure := PureOb.ext_raw hXr
      have hYEq : Y = omegaPure := PureOb.ext_raw hYr
      subst hXEq; subst hYEq
      refine ⟨eT, eΩ, hcT, hcΩ, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.true, Mor.true_isPure⟩ (by rw [hfRaw]; rfl)]
      exact hpb.1
    | _, _, _, .chi (X := rX) (Y := rY) (f := rf) (mono := rMono) hf hmono,
        hPure, Y, Ω, hYr, hΩr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX (wfOb_of_wfMor hf).1 hPure.1.1.1
      let Y₀ := pureObOf rY (wfOb_of_wfMor hf).2 hPure.1.1.2
      let m₀ : PureMor X₀.1 Y₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 X₀ Y₀ rfl rfl m₀ rfl with
        ⟨eX, eY, hcX, hcY, hSq⟩
      rcases mkOmegaCanIso F G with ⟨eΩ, hcΩ⟩
      rcases canIso_omega_inv hcΩ with ⟨_, _, hpb⟩
      have hYEq : Y = Y₀ := PureOb.ext_raw hYr
      have hΩEq : Ω = omegaPure := PureOb.ext_raw hΩr
      subst hYEq; subst hΩEq
      let monoSyn : Mor.pi1 m₀.1 m₀.1 ≅ Mor.pi2 m₀.1 m₀.1 := Proof.ofRaw rMono hmono
      have hMonoPure : monoSyn.isPure = true := hPure.2
      refine ⟨eY, eΩ, hcY, hcΩ, ?_⟩
      rw [mkHom_eq_raw f ⟨Mor.chi monoSyn, Mor.chi_isPure m₀.2 hMonoPure⟩
        (by rw [hfRaw]; rfl)]
      exact chi_nat_helper m₀ monoSyn hMonoPure hpb hSq
    | _, _, _, .omega (X := rX) (Y := rY) (f := rf) (mono := rMono) hf hmono,
        hPure, F₀, X, hFr, hXr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let X₀ := pureObOf rX (wfOb_of_wfMor hf).1 hPure.1.1.1
      let Y₀ := pureObOf rY (wfOb_of_wfMor hf).2 hPure.1.1.2
      let m₀ : PureMor X₀.1 Y₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 X₀ Y₀ rfl rfl m₀ rfl with
        ⟨eX, eY, hcX, hcY, hSq⟩
      rcases mkOmegaCanIso F G with ⟨eΩ, hcΩ⟩
      rcases canIso_omega_inv hcΩ with ⟨eT, hcT, hpbΩ⟩
      let monoSyn : Mor.pi1 m₀.1 m₀.1 ≅ Mor.pi2 m₀.1 m₀.1 := Proof.ofRaw rMono hmono
      have hMonoPure : monoSyn.isPure = true := hPure.2
      let chi₀ : PureMor Y₀.1 omegaPure.1 := ⟨Mor.chi monoSyn, Mor.chi_isPure m₀.2 hMonoPure⟩
      let true₀ : PureMor topPure.1 omegaPure.1 := ⟨Mor.true, Mor.true_isPure⟩
      have hSqChi := chi_nat_helper m₀ monoSyn hMonoPure hpbΩ hSq
      rcases mkFibCanIso F G (X := Y₀) (Y := topPure) (S := omegaPure) chi₀ true₀
          hcY hcT hcΩ (by exact hSqChi) (by exact hpbΩ.1) with ⟨eFib, hcFib⟩
      rcases canIso_fib_inv hcFib with ⟨eY', _, _, hcY', _, _, hp1, _⟩
      rw [canIso_unique hcY' hcY] at hp1
      have hFEq : F₀ = fibPure (S := omegaPure) chi₀ true₀ := PureOb.ext_raw (by rw [hFr]; rfl)
      have hXEq : X = X₀ := PureOb.ext_raw hXr
      subst hFEq; subst hXEq
      let om₀ : PureMor (fibPure (S := omegaPure) chi₀ true₀).1 X₀.1 :=
        ⟨Mor.omega monoSyn, Mor.omega_isPure m₀.2 hMonoPure⟩
      have hOmFac : pureCat.comp (mkHom m₀) (mkHom om₀) = pi1Pure (S := omegaPure) chi₀ true₀ :=
        mkHom_eq _ _ (Protop.Proof.omegaFactor monoSyn)
          (Protop.Proof.omegaFactor_isPure m₀.2 hMonoPure)
      have hmG : IsMono (G.map (mkHom (X := X₀) (Y := Y₀) m₀)) :=
        G.preserves_mono ((isMono_iff_rep_kernelPair_eq m₀).mpr ⟨monoSyn, hMonoPure⟩)
      refine ⟨eFib, eX, hcFib, hcX, ?_⟩
      rw [mkHom_eq_raw f om₀ (by rw [hfRaw]; rfl)]
      apply hmG
      calc
        E.comp (G.map (mkHom m₀)) (E.comp eX.hom (F.map (mkHom om₀)))
          = E.comp (E.comp (G.map (mkHom m₀)) eX.hom) (F.map (mkHom om₀)) := (E.assoc _ _ _).symm
        _ = E.comp (E.comp eY.hom (F.map (mkHom m₀))) (F.map (mkHom om₀)) := by rw [hSq]
        _ = E.comp eY.hom (F.map (pureCat.comp (mkHom m₀) (mkHom om₀))) := by
            rw [E.assoc, ← F.map_comp]
        _ = E.comp eY.hom (F.map (pi1Pure (S := omegaPure) chi₀ true₀)) := by rw [hOmFac]
        _ = E.comp (G.map (pi1Pure (S := omegaPure) chi₀ true₀)) eFib.hom := hp1.symm
        _ = E.comp (G.map (mkHom m₀)) (E.comp (G.map (mkHom om₀)) eFib.hom) := by
            rw [← hOmFac, G.map_comp, E.assoc]
    | _, _, _, .im (E := rA) (B := rB) (p := rp) hpMor, hPure, B, Ω, hBr, hΩr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let A₀ := pureObOf rA (wfOb_of_wfMor hpMor).1 hPure.1.1
      let B₀ := pureObOf rB (wfOb_of_wfMor hpMor).2 hPure.1.2
      let p₀ : PureMor A₀.1 B₀.1 := ⟨Mor.ofRaw rp hpMor, hPure.2⟩
      rcases wfMor_canIso_nat T F G hpMor hPure.2 A₀ B₀ rfl rfl p₀ rfl with
        ⟨eA, eB, hcA, hcB, hSq⟩
      rcases mkOmegaCanIso F G with ⟨eΩ, hcΩ⟩
      have hBEq : B = B₀ := PureOb.ext_raw hBr
      have hΩEq : Ω = omegaPure := PureOb.ext_raw hΩr
      subst hBEq; subst hΩEq
      let im₀ : PureMor B₀.1 omegaPure.1 := ⟨Mor.im p₀.1, Mor.im_isPure p₀.2⟩
      have hOmegaEq : Iso.trans (omegaIso T F) (omegaIso T G).symm = eΩ :=
        canIso_unique (omegaIso_fg_canIso T F G) hcΩ
      refine ⟨eB, eΩ, hcB, hcΩ, ?_⟩
      rw [mkHom_eq_raw f im₀ (by rw [hfRaw]; rfl), ← hOmegaEq]
      exact logicalFunctor_im_nat T F G p₀ eA eB hSq
    | _, _, _, .imDescParam (P := rP) (E := rA) (B := rB) (Z := rZ)
          (p := rp) (f := rf) (hResp := rResp) hP hZ hpMor hf hResp,
        hPure, PI, Z, hPIr, hZr, f, hfRaw => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hPure
      let P₀ := pureObOf rP hP hPure.1.1.1.1.1.1
      let A₀ := pureObOf rA (wfOb_of_wfMor hpMor).1 hPure.1.1.1.1.1.2
      let B₀ := pureObOf rB (wfOb_of_wfMor hpMor).2 hPure.1.1.1.1.2
      let Z₀ := pureObOf rZ hZ hPure.1.1.1.2
      let p₀ : PureMor A₀.1 B₀.1 := ⟨Mor.ofRaw rp hpMor, hPure.1.1.2⟩
      let f₀ : PureMor (prodPure P₀ A₀).1 Z₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
      rcases wfOb_canIso T F G hP hPure.1.1.1.1.1.1 P₀ rfl with ⟨eP, hcP⟩
      rcases wfMor_canIso_nat T F G hpMor hPure.1.1.2 A₀ B₀ rfl rfl p₀ rfl with
        ⟨eA, eB, hcA, hcB, hSqP⟩
      rcases wfMor_canIso_nat T F G hf hPure.1.2 (prodPure P₀ A₀) Z₀ rfl rfl f₀ rfl with
        ⟨ePA, eZ, hcPA, hcZ, hSqF⟩
      rcases mkProdCanIso F G hcP hcA with ⟨ePA', hcPA'⟩
      rcases canIso_prod_inv hcPA' with ⟨eP', eA', hcP', hcA', hp1PA, hp2PA⟩
      rw [canIso_unique hcP' hcP] at hp1PA
      rw [canIso_unique hcA' hcA] at hp2PA
      rw [canIso_unique hcPA' hcPA] at hp1PA hp2PA
      rcases mkOmegaCanIso F G with ⟨eΩ, hcΩ⟩
      rcases canIso_omega_inv hcΩ with ⟨eT, hcT, hpbΩ⟩
      have hOmegaEq : Iso.trans (omegaIso T F) (omegaIso T G).symm = eΩ :=
        canIso_unique (omegaIso_fg_canIso T F G) hcΩ
      have hSqIm : E.comp eΩ.hom
            (F.map (mkHom (X := B₀) (Y := omegaPure) ⟨Mor.im p₀.1, Mor.im_isPure p₀.2⟩)) =
          E.comp (G.map (mkHom (X := B₀) (Y := omegaPure) ⟨Mor.im p₀.1, Mor.im_isPure p₀.2⟩))
            eB.hom := by
        rw [← hOmegaEq]
        exact logicalFunctor_im_nat T F G p₀ eA eB hSqP
      let im₀ : PureMor B₀.1 omegaPure.1 := ⟨Mor.im p₀.1, Mor.im_isPure p₀.2⟩
      let true₀ : PureMor topPure.1 omegaPure.1 := ⟨Mor.true, Mor.true_isPure⟩
      rcases mkFibCanIso F G (X := B₀) (Y := topPure) (S := omegaPure) im₀ true₀
          hcB hcT hcΩ (by exact hSqIm) (by exact hpbΩ.1) with ⟨eI, hcI⟩
      rcases canIso_fib_inv hcI with ⟨eB', _, _, hcB', _, _, hp1I, _⟩
      rw [canIso_unique hcB' hcB] at hp1I
      have hIdef : fibPure (S := omegaPure) im₀ true₀ = imageObPure p₀ := PureOb.ext_raw rfl
      let eI' : Iso (C := E) (F.obj (imageObPure p₀)) (G.obj (imageObPure p₀)) := hIdef ▸ eI
      have hcI' : CanIso F G (imageObPure p₀) eI' := canIso_transport hIdef hcI
      let inc₀ : pureCat.Hom (imageObPure p₀) B₀ :=
        mkHom ⟨Mor.pi1 (Mor.im p₀.1) Mor.true, Mor.pi1_isPure (Mor.im_isPure p₀.2) Mor.true_isPure⟩
      have hIncCast : (hIdef ▸ pi1Pure (S := omegaPure) im₀ true₀) = inc₀ :=
        cast_pureHom_dom_eq hIdef
          ⟨Mor.pi1 (Mor.im p₀.1) Mor.true, Mor.pi1_isPure (Mor.im_isPure p₀.2) Mor.true_isPure⟩
          ⟨Mor.pi1 im₀.1 true₀.1, Mor.pi1_isPure im₀.2 true₀.2⟩ rfl
      have hp1I' : E.comp (G.map inc₀) eI'.hom = E.comp eB.hom (F.map inc₀) :=
        map_comm_transport_dom hIdef hIncCast hp1I
      rcases mkProdCanIso F G hcP hcI' with ⟨ePI, hcPI⟩
      rcases canIso_prod_inv hcPI with ⟨eP'', eI'', hcP'', hcI'', hp1PI, hp2PI⟩
      rw [canIso_unique hcP'' hcP] at hp1PI
      rw [canIso_unique hcI'' hcI'] at hp2PI
      have hPIEq : PI = prodPure P₀ (imageObPure p₀) := PureOb.ext_raw (by rw [hPIr]; rfl)
      have hZEq : Z = Z₀ := PureOb.ext_raw hZr
      subst hPIEq; subst hZEq
      have hpRespWf :
          WfProof rResp
            (Ob.fib (Mor.bang P₀.1) (Mor.bang (Ob.fib p₀.1 p₀.1))).raw
            Z₀.1.raw
            (f₀.1 ∘ Mor.fib (Mor.bang P₀.1) (Mor.bang A₀.1)
              (Mor.id ∘ Mor.pi1 (Mor.bang P₀.1) (Mor.bang (Ob.fib p₀.1 p₀.1)))
              (Mor.pi1 p₀.1 p₀.1 ∘ Mor.pi2 (Mor.bang P₀.1) (Mor.bang (Ob.fib p₀.1 p₀.1)))
              (Proof.term _ _)).raw
            (f₀.1 ∘ Mor.fib (Mor.bang P₀.1) (Mor.bang A₀.1)
              (Mor.id ∘ Mor.pi1 (Mor.bang P₀.1) (Mor.bang (Ob.fib p₀.1 p₀.1)))
              (Mor.pi2 p₀.1 p₀.1 ∘ Mor.pi2 (Mor.bang P₀.1) (Mor.bang (Ob.fib p₀.1 p₀.1)))
              (Proof.term _ _)).raw := by
        change WfProof rResp (rawProd rP (rA.fib rA rB rp rp)) rZ
          (RawMor.comp (rawProd rP (rA.fib rA rB rp rp)) (rawProd rP rA) rZ rf
            (rawProdMap rP (rA.fib rA rB rp rp) rP rA (RawMor.id rP) (RawMor.pi1 rA rA rB rp rp)))
          (RawMor.comp (rawProd rP (rA.fib rA rB rp rp)) (rawProd rP rA) rZ rf
            (rawProdMap rP (rA.fib rA rB rp rp) rP rA (RawMor.id rP) (RawMor.pi2 rA rA rB rp rp)))
        exact hResp
      let pResp : RespectsKernel p₀.1 f₀.1 := Proof.ofRaw rResp hpRespWf
      have hpRespPure : pResp.isPure = true := hPure.2
      let desc₀ : PureMor (prodPure P₀ (imageObPure p₀)).1 Z₀.1 :=
        ⟨Mor.imDescParam p₀.1 f₀.1 pResp, Mor.imDescParam_isPure p₀.2 f₀.2 hpRespPure⟩
      have hLiftNat : E.comp eI'.hom (F.map (imageLiftPure p₀)) =
          E.comp (G.map (imageLiftPure p₀)) eA.hom := by
        have hIncMonoPure : IsMono (C := pureCat) inc₀ := by
          intro Z u v heq
          have hpb' : IsPullback (C := pureCat) (mkHom im₀) truePure inc₀
              (hIdef ▸ pi2Pure (S := omegaPure) im₀ true₀) :=
            isPullback_transport_left hIdef hIncCast rfl
              (pullback_of_rep_isPullback (S := omegaPure) im₀ true₀)
          have hTrueMono : IsMono (C := pureCat) truePure :=
            fun {W} {a b} h => isMono_of_terminal_dom terminal_isTerminal truePure h
          exact isPullback_mono_left hpb' hTrueMono heq
        have hIncMonoG : IsMono (G.map inc₀) := G.preserves_mono hIncMonoPure
        have hLiftComm : pureCat.comp inc₀ (imageLiftPure p₀) = mkHom p₀ :=
          mkHom_eq _ _ (Protop.Proof.fib1 (Mor.im p₀.1) Mor.true p₀.1 (Mor.bang A₀.1) (Protop.Proof.imIntro p₀.1))
            (Protop.Proof.fib1_isPure (Mor.im_isPure p₀.2) Mor.true_isPure p₀.2 (Mor.bang_isPure A₀.2)
              (Protop.Proof.imIntro_isPure p₀.2))
        apply hIncMonoG
        calc
          E.comp (G.map inc₀) (E.comp eI'.hom (F.map (imageLiftPure p₀)))
            = E.comp (E.comp (G.map inc₀) eI'.hom) (F.map (imageLiftPure p₀)) :=
              (E.assoc _ _ _).symm
          _ = E.comp (E.comp eB.hom (F.map inc₀)) (F.map (imageLiftPure p₀)) := by
              rw [hp1I']
          _ = E.comp eB.hom (F.map (pureCat.comp inc₀ (imageLiftPure p₀))) := by
              rw [E.assoc, ← F.map_comp]
          _ = E.comp eB.hom (F.map (mkHom p₀)) := by rw [hLiftComm]
          _ = E.comp (G.map (mkHom p₀)) eA.hom := hSqP
          _ = E.comp (G.map inc₀) (E.comp (G.map (imageLiftPure p₀)) eA.hom) := by
              rw [← hLiftComm, G.map_comp, E.assoc]
      have hParamNat : E.comp ePI.hom (F.map (imageParamMapPure (P := P₀) p₀)) =
          E.comp (G.map (imageParamMapPure (P := P₀) p₀)) ePA.hom := by
        have hMapFst : pureCat.comp (fstPure (X := P₀) (Y := imageObPure p₀)) (imageParamMapPure p₀) =
            pureCat.comp (pureCat.id P₀) (fstPure (X := P₀) (Y := A₀)) :=
          mkHom_eq _ _ (Protop.Proof.pair1 ((Mor.id : P₀.1 ⟶ P₀.1) ∘ Mor.fst) (imageLift p₀.1 ∘ Mor.snd))
            (Protop.Proof.pair1_isPure
              (Mor.comp_isPure (Mor.id_isPure P₀.2) (Mor.fst_isPure P₀.2 A₀.2))
              (Mor.comp_isPure (imageLift_isPure p₀.2) (Mor.snd_isPure P₀.2 A₀.2)))
        have hMapSnd : pureCat.comp (sndPure (X := P₀) (Y := imageObPure p₀)) (imageParamMapPure p₀) =
            pureCat.comp (imageLiftPure p₀) (sndPure (X := P₀) (Y := A₀)) :=
          mkHom_eq _ _ (Protop.Proof.pair2 ((Mor.id : P₀.1 ⟶ P₀.1) ∘ Mor.fst) (imageLift p₀.1 ∘ Mor.snd))
            (Protop.Proof.pair2_isPure
              (Mor.comp_isPure (Mor.id_isPure P₀.2) (Mor.fst_isPure P₀.2 A₀.2))
              (Mor.comp_isPure (imageLift_isPure p₀.2) (Mor.snd_isPure P₀.2 A₀.2)))
        have hProdG : IsProduct (C := E)
            (G.map (fstPure (X := P₀) (Y := imageObPure p₀)))
            (G.map (sndPure (X := P₀) (Y := imageObPure p₀))) :=
          G.preserves_product terminal_isTerminal (prod_isProduct P₀ (imageObPure p₀))
        rcases hProdG
            (E.comp eP.hom (F.map (fstPure (X := P₀) (Y := A₀))))
            (E.comp (G.map (imageLiftPure p₀)) (E.comp eA.hom (F.map (sndPure (X := P₀) (Y := A₀))))) with
          ⟨_, _, hUniq⟩
        have hL1 : E.comp (G.map (fstPure (X := P₀) (Y := imageObPure p₀)))
            (E.comp ePI.hom (F.map (imageParamMapPure p₀))) =
            E.comp eP.hom (F.map (fstPure (X := P₀) (Y := A₀))) := by
          rw [← E.assoc, hp1PI, E.assoc, ← F.map_comp, hMapFst, F.map_comp, F.map_id, E.id_comp]
        have hR1 : E.comp (G.map (fstPure (X := P₀) (Y := imageObPure p₀)))
            (E.comp (G.map (imageParamMapPure p₀)) ePA.hom) =
            E.comp eP.hom (F.map (fstPure (X := P₀) (Y := A₀))) := by
          rw [← E.assoc, ← G.map_comp, hMapFst, G.map_comp, G.map_id, E.id_comp, hp1PA]
        have hL2 : E.comp (G.map (sndPure (X := P₀) (Y := imageObPure p₀)))
            (E.comp ePI.hom (F.map (imageParamMapPure p₀))) =
            E.comp (G.map (imageLiftPure p₀)) (E.comp eA.hom (F.map (sndPure (X := P₀) (Y := A₀)))) := by
          rw [← E.assoc, hp2PI, E.assoc, ← F.map_comp, hMapSnd, F.map_comp, ← E.assoc, hLiftNat, E.assoc]
        have hR2 : E.comp (G.map (sndPure (X := P₀) (Y := imageObPure p₀)))
            (E.comp (G.map (imageParamMapPure p₀)) ePA.hom) =
            E.comp (G.map (imageLiftPure p₀)) (E.comp eA.hom (F.map (sndPure (X := P₀) (Y := A₀)))) := by
          rw [← E.assoc, ← G.map_comp, hMapSnd, G.map_comp, E.assoc, hp2PA]
        exact (hUniq _ hL1 hL2).trans (hUniq _ hR1 hR2).symm
      have hBeta : pureCat.comp (mkHom desc₀) (imageParamMapPure (P := P₀) p₀) = mkHom f₀ :=
        mkHom_eq _ _ (Protop.Proof.imDescParamBeta p₀.1 f₀.1 pResp)
          (Protop.Proof.imDescParamBeta_isPure p₀.2 f₀.2 hpRespPure)
      have hEpi : IsEpi (C := E) (F.map (imageParamMapPure (P := P₀) p₀)) :=
        logicalFunctor_preserves_imageParamMap_epi T F (P := P₀) p₀
      refine ⟨ePI, eZ, hcPI, hcZ, ?_⟩
      rw [mkHom_eq_raw f desc₀ (by rw [hfRaw]; rfl)]
      exact hEpi (by
        calc
          E.comp (E.comp eZ.hom (F.map (mkHom desc₀))) (F.map (imageParamMapPure (P := P₀) p₀))
            = E.comp eZ.hom (F.map (pureCat.comp (mkHom desc₀) (imageParamMapPure p₀))) := by
              rw [E.assoc, ← F.map_comp]
          _ = E.comp eZ.hom (F.map (mkHom f₀)) := by rw [hBeta]
          _ = E.comp (G.map (mkHom f₀)) ePA.hom := hSqF
          _ = E.comp (G.map (mkHom desc₀))
                (E.comp (G.map (imageParamMapPure (P := P₀) p₀)) ePA.hom) := by
              rw [← hBeta, G.map_comp, E.assoc]
          _ = E.comp (G.map (mkHom desc₀))
                (E.comp ePI.hom (F.map (imageParamMapPure (P := P₀) p₀))) := by
              rw [hParamNat]
          _ = E.comp (E.comp (G.map (mkHom desc₀)) ePI.hom)
                (F.map (imageParamMapPure (P := P₀) p₀)) := (E.assoc _ _ _).symm)
end

end MutualNaturality

-- ============================================================
-- 5. Canonical natural isomorphism, uniqueness & bi-initiality
-- ============================================================

section BiInitiality

noncomputable def canonicalNatIso {E : Category.{u, v}} (T : StdTopos E)
    (F G : LogicalFunctor pureCat E) : NatIso F.toFunctor G.toFunctor where
  hom := fun X => (Classical.choose (wfOb_canIso T F G X.1.wf X.2 X rfl)).hom
  inv := fun X => (Classical.choose (wfOb_canIso T F G X.1.wf X.2 X rfl)).inv
  hom_inv := fun X => (Classical.choose (wfOb_canIso T F G X.1.wf X.2 X rfl)).hom_inv
  inv_hom := fun X => (Classical.choose (wfOb_canIso T F G X.1.wf X.2 X rfl)).inv_hom
  naturality := fun {X Y} f => by
    refine Quotient.inductionOn f fun f₀ => ?_
    rcases wfMor_canIso_nat T F G f₀.1.wf f₀.2 X Y rfl rfl f₀ rfl with
      ⟨eX, eY, hcX, hcY, hSq⟩
    have hX := Classical.choose_spec (wfOb_canIso T F G X.1.wf X.2 X rfl)
    have hY := Classical.choose_spec (wfOb_canIso T F G Y.1.wf Y.2 Y rfl)
    rw [canIso_unique hX hcX, canIso_unique hY hcY]
    exact hSq

private theorem wfOb_natIso_canIso {E : Category.{u, v}}
    {F G : LogicalFunctor pureCat E} (β : NatIso F.toFunctor G.toFunctor) :
    {r : RawOb} → WfOb r → r.isPure = true →
    ∀ (X : PureOb), X.1.raw = r → CanIso F G X (β.componentIso X)
  | _, .top, _, X, hX => by
    have hEq : topPure = X := PureOb.ext_raw hX.symm
    subst hEq
    exact CanIso.top (β.componentIso topPure)
  | _, .nat, _, X, hX => by
    have hEq : natPure = X := PureOb.ext_raw hX.symm
    subst hEq
    exact CanIso.nat (CanIso.top (β.componentIso topPure)) (β.componentIso natPure)
      (β.naturality zeroPure) (β.naturality sucPure)
  | _, .omega, _, X, hX => by
    have hEq : omegaPure = X := PureOb.ext_raw hX.symm
    subst hEq
    exact CanIso.omega (CanIso.top (β.componentIso topPure)) (β.componentIso omegaPure)
      (isPullback_of_iso_square (β.componentIso topPure) (β.componentIso omegaPure)
        (β.naturality truePure))
  | _, .exp (Y := rY) (X := rX) hY hX, hPure, P, hP => by
    simp only [RawOb.isPure, Bool.and_eq_true] at hPure
    let Y₀ := pureObOf rY hY hPure.1
    let X₀ := pureObOf rX hX hPure.2
    have hEq : expPure Y₀ X₀ = P := PureOb.ext_raw hP.symm
    subst hEq
    have hcX := wfOb_natIso_canIso β hX hPure.2 X₀ rfl
    have hcY := wfOb_natIso_canIso β hY hPure.1 Y₀ rfl
    exact CanIso.exp hcX hcY (β.componentIso (expPure Y₀ X₀))
      (β.hom (prodPure (expPure Y₀ X₀) X₀))
      (β.naturality (fstPure (X := expPure Y₀ X₀) (Y := X₀))).symm
      (β.naturality (sndPure (X := expPure Y₀ X₀) (Y := X₀))).symm
      (β.naturality (evalPure (X := X₀) (Y := Y₀))).symm
  | _, .fib (X := rX) (Y := rY) (S := rS) (f := rf) (g := rg) hX hY hS hf hg, hPure, P, hP => by
    simp only [RawOb.isPure, Bool.and_eq_true] at hPure
    let X₀ := pureObOf rX hX hPure.1.1.1.1
    let Y₀ := pureObOf rY hY hPure.1.1.1.2
    let S₀ := pureObOf rS hS hPure.1.1.2
    let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw rf hf, hPure.1.2⟩
    let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw rg hg, hPure.2⟩
    have hEq : fibPure f₀ g₀ = P := PureOb.ext_raw hP.symm
    subst hEq
    have hcX := wfOb_natIso_canIso β hX hPure.1.1.1.1 X₀ rfl
    have hcY := wfOb_natIso_canIso β hY hPure.1.1.1.2 Y₀ rfl
    have hcS := wfOb_natIso_canIso β hS hPure.1.1.2 S₀ rfl
    exact CanIso.fib hcX hcY hcS (β.componentIso (fibPure f₀ g₀))
      (β.naturality (pi1Pure f₀ g₀)).symm (β.naturality (pi2Pure f₀ g₀)).symm

theorem canonicalNatIso_unique {E : Category.{u, v}} (T : StdTopos E)
    (F G : LogicalFunctor pureCat E) (β : NatIso F.toFunctor G.toFunctor) :
    β = canonicalNatIso T F G := by
  apply NatIso.eq_of_hom_eq
  intro X
  have hβ := wfOb_natIso_canIso β X.1.wf X.2 X rfl
  have hCan := Classical.choose_spec (wfOb_canIso T F G X.1.wf X.2 X rfl)
  exact congrArg Iso.hom (canIso_unique hβ hCan)

/-- Main Track C theorem: Protop's pure syntactic category `pureCat` is bi-initial
among all elementary toposes with a natural numbers object (`ToposWithNNO`). -/
theorem pureCat_isBiInitial.{u, v} : IsBiInitial.{u, v, 0, 0} pureCat := by
  intro E hE
  let T := StdTopos.ofToposWithNNO hE
  refine ⟨⟨interpretFunctor T⟩, fun F G => ⟨canonicalNatIso T F G, fun β => canonicalNatIso_unique T F G β⟩⟩

end BiInitiality

end Protop.FreeTopos
