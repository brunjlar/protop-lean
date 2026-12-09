set_option relaxedAutoImplicit false

/-!
Universe-polymorphic categorical interfaces for Protop's free elementary topos
with a natural numbers object (NNO).

No Mathlib dependency is required; all universal properties (`IsTerminal`,
`IsProduct`, `IsPullback`, `IsExponential`, `IsSubobjectClassifier`, `IsNNO`)
are formulated representation-independently in `Prop` without extra semantic
fields beyond standard elementary topos with NNO structure.
-/

namespace Protop.FreeTopos

/-- A category with objects in `Type u` and morphisms in `Type v`. -/
structure Category.{u, v} where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  assoc : {W X Y Z : Obj} → (f : Hom Y Z) → (g : Hom X Y) → (h : Hom W X) →
    comp (comp f g) h = comp f (comp g h)

attribute [simp] Category.id_comp Category.comp_id Category.assoc

/-- An isomorphism `X ≅ Y` in a category `C`. -/
structure Iso {C : Category.{u, v}} (X Y : C.Obj) : Type v where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

namespace Iso

def refl {C : Category.{u, v}} (X : C.Obj) : Iso (C := C) X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

def symm {C : Category.{u, v}} {X Y : C.Obj} (e : Iso (C := C) X Y) : Iso (C := C) Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def trans {C : Category.{u, v}} {X Y Z : C.Obj}
    (e₁ : Iso (C := C) X Y) (e₂ : Iso (C := C) Y Z) : Iso (C := C) X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    calc
      C.comp (C.comp e₁.inv e₂.inv) (C.comp e₂.hom e₁.hom)
        = C.comp e₁.inv (C.comp (C.comp e₂.inv e₂.hom) e₁.hom) := by simp only [C.assoc]
      _ = C.comp e₁.inv (C.comp (C.id Y) e₁.hom) := by rw [e₂.hom_inv]
      _ = C.comp e₁.inv e₁.hom := by rw [C.id_comp]
      _ = C.id X := e₁.hom_inv
  inv_hom := by
    calc
      C.comp (C.comp e₂.hom e₁.hom) (C.comp e₁.inv e₂.inv)
        = C.comp e₂.hom (C.comp (C.comp e₁.hom e₁.inv) e₂.inv) := by simp only [C.assoc]
      _ = C.comp e₂.hom (C.comp (C.id Y) e₂.inv) := by rw [e₁.inv_hom]
      _ = C.comp e₂.hom e₂.inv := by rw [C.id_comp]
      _ = C.id Z := e₂.inv_hom

theorem eq_of_hom_eq {C : Category.{u, v}} {X Y : C.Obj}
    {e₁ e₂ : Iso (C := C) X Y} (h : e₁.hom = e₂.hom) : e₁ = e₂ := by
  have hInv : e₁.inv = e₂.inv := by
    calc
      e₁.inv = C.comp (C.id X) e₁.inv := (C.id_comp e₁.inv).symm
      _ = C.comp (C.comp e₂.inv e₂.hom) e₁.inv := by rw [e₂.hom_inv]
      _ = C.comp e₂.inv (C.comp e₁.hom e₁.inv) := by rw [C.assoc, h]
      _ = C.comp e₂.inv (C.id Y) := by rw [e₁.inv_hom]
      _ = e₂.inv := C.comp_id e₂.inv
  cases e₁
  cases e₂
  simp only at h hInv
  subst h
  subst hInv
  rfl

end Iso

-- ============================================================
-- 1. Universal properties (representation-independent, in Prop)
-- ============================================================

def IsMono {C : Category.{u, v}} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} {u v : C.Hom Z X}, C.comp f u = C.comp f v → u = v

def IsEpi {C : Category.{u, v}} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} {u v : C.Hom Y Z}, C.comp u f = C.comp v f → u = v

def IsTerminal (C : Category.{u, v}) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ t : C.Hom X T, ∀ t' : C.Hom X T, t' = t

def IsProduct {C : Category.{u, v}} {X Y P : C.Obj}
    (π₁ : C.Hom P X) (π₂ : C.Hom P Y) : Prop :=
  ∀ {Z : C.Obj} (u : C.Hom Z X) (v : C.Hom Z Y),
    ∃ h : C.Hom Z P, (C.comp π₁ h = u ∧ C.comp π₂ h = v) ∧
      ∀ h' : C.Hom Z P, C.comp π₁ h' = u → C.comp π₂ h' = v → h' = h

def IsPullback {C : Category.{u, v}} {X Y S P : C.Obj}
    (f : C.Hom X S) (g : C.Hom Y S) (π₁ : C.Hom P X) (π₂ : C.Hom P Y) : Prop :=
  C.comp f π₁ = C.comp g π₂ ∧
  ∀ {Z : C.Obj} (u : C.Hom Z X) (v : C.Hom Z Y),
    C.comp f u = C.comp g v →
      ∃ h : C.Hom Z P, (C.comp π₁ h = u ∧ C.comp π₂ h = v) ∧
        ∀ h' : C.Hom Z P, C.comp π₁ h' = u → C.comp π₂ h' = v → h' = h

/-- Representation-independent exponential diagram: `(P, π₁, π₂)` is a binary product `E × X`,
`ev : P → Y` is evaluation, and for every object `Z`, every binary product `(PX, q₁, q₂)` of
`Z × X`, and every morphism `h : PX → Y`, there exists a unique transpose `g : Z → E` such that
`ev ∘ (g × id_X) = h`. -/
def IsExponential {C : Category.{u, v}} {X Y E P : C.Obj}
    (π₁ : C.Hom P E) (π₂ : C.Hom P X) (ev : C.Hom P Y) : Prop :=
  IsProduct π₁ π₂ ∧
  ∀ {Z PX : C.Obj} (q₁ : C.Hom PX Z) (q₂ : C.Hom PX X),
    IsProduct q₁ q₂ →
    ∀ h : C.Hom PX Y,
      ∃ g : C.Hom Z E,
        (∃ gId : C.Hom PX P,
          C.comp π₁ gId = C.comp g q₁ ∧ C.comp π₂ gId = q₂ ∧ C.comp ev gId = h) ∧
        ∀ (g' : C.Hom Z E) (gId' : C.Hom PX P),
          C.comp π₁ gId' = C.comp g' q₁ → C.comp π₂ gId' = q₂ → C.comp ev gId' = h →
          g' = g

/-- Representation-independent subobject classifier: `T` is terminal, `trueMor : T → Ω`, and
every monomorphism `m : X → Y` is the pullback of `trueMor` along a unique characteristic
morphism `χ : Y → Ω`. -/
def IsSubobjectClassifier {C : Category.{u, v}} {T Ω : C.Obj} (trueMor : C.Hom T Ω) : Prop :=
  IsTerminal C T ∧
  ∀ {X Y : C.Obj} (m : C.Hom X Y), IsMono m →
    ∃ χ : C.Hom Y Ω,
      (∃ bang : C.Hom X T, IsPullback χ trueMor m bang) ∧
      ∀ (χ' : C.Hom Y Ω) (bang' : C.Hom X T), IsPullback χ' trueMor m bang' → χ' = χ

/-- Lawvere natural numbers object: `T` is terminal, `z : T → N`, `s : N → N`, and every
`(q : T → X, f : X → X)` induces a unique `u : N → X` with `u ∘ z = q` and `u ∘ s = f ∘ u`. -/
def IsNNO {C : Category.{u, v}} {T N : C.Obj} (z : C.Hom T N) (s : C.Hom N N) : Prop :=
  IsTerminal C T ∧
  ∀ {X : C.Obj} (q : C.Hom T X) (f : C.Hom X X),
    ∃ u : C.Hom N X, (C.comp u z = q ∧ C.comp u s = C.comp f u) ∧
      ∀ u' : C.Hom N X, C.comp u' z = q → C.comp u' s = C.comp f u' → u' = u

/-- Standard elementary topos with a natural numbers object (no extra primitive fields). -/
structure ToposWithNNO (C : Category.{u, v}) : Prop where
  has_terminal : ∃ T : C.Obj, IsTerminal C T
  has_products : ∀ X Y : C.Obj,
    ∃ (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y), IsProduct π₁ π₂
  has_pullbacks : ∀ {X Y S : C.Obj} (f : C.Hom X S) (g : C.Hom Y S),
    ∃ (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y), IsPullback f g π₁ π₂
  has_exponentials : ∀ X Y : C.Obj,
    ∃ (E P : C.Obj) (π₁ : C.Hom P E) (π₂ : C.Hom P X) (ev : C.Hom P Y),
      IsExponential π₁ π₂ ev
  has_classifier : ∃ (T Ω : C.Obj) (trueMor : C.Hom T Ω), IsSubobjectClassifier trueMor
  has_nno : ∃ (T N : C.Obj) (z : C.Hom T N) (s : C.Hom N N), IsNNO z s

-- ============================================================
-- 2. Monomorphism, isomorphism, and transport lemmas
-- ============================================================

theorem iso_isMono {C : Category.{u, v}} {X Y : C.Obj} (e : Iso (C := C) X Y) :
    IsMono e.hom := by
  intro Z u v h
  calc
    u = C.comp (C.id X) u := (C.id_comp u).symm
    _ = C.comp (C.comp e.inv e.hom) u := by rw [e.hom_inv]
    _ = C.comp e.inv (C.comp e.hom u) := C.assoc _ _ _
    _ = C.comp e.inv (C.comp e.hom v) := by rw [h]
    _ = C.comp (C.comp e.inv e.hom) v := (C.assoc _ _ _).symm
    _ = C.comp (C.id X) v := by rw [e.hom_inv]
    _ = v := C.id_comp v

theorem iso_isEpi {C : Category.{u, v}} {X Y : C.Obj} (e : Iso (C := C) X Y) :
    IsEpi e.hom := by
  intro Z u v h
  calc
    u = C.comp u (C.id Y) := (C.comp_id u).symm
    _ = C.comp u (C.comp e.hom e.inv) := by rw [e.inv_hom]
    _ = C.comp (C.comp u e.hom) e.inv := (C.assoc _ _ _).symm
    _ = C.comp (C.comp v e.hom) e.inv := by rw [h]
    _ = C.comp v (C.comp e.hom e.inv) := C.assoc _ _ _
    _ = C.comp v (C.id Y) := by rw [e.inv_hom]
    _ = v := C.comp_id v

theorem isMono_id {C : Category.{u, v}} (X : C.Obj) : IsMono (C.id X) := by
  intro Z u v h
  simpa using h

theorem isMono_comp {C : Category.{u, v}} {X Y Z : C.Obj}
    {f : C.Hom Y Z} {g : C.Hom X Y} (hf : IsMono f) (hg : IsMono g) :
    IsMono (C.comp f g) := by
  intro W u v h
  apply hg
  apply hf
  simpa [C.assoc] using h

theorem isMono_of_comp {C : Category.{u, v}} {X Y Z : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} (hgf : IsMono (C.comp g f)) :
    IsMono f := by
  intro W u v h
  apply hgf
  calc
    C.comp (C.comp g f) u = C.comp g (C.comp f u) := C.assoc _ _ _
    _ = C.comp g (C.comp f v) := by rw [h]
    _ = C.comp (C.comp g f) v := (C.assoc _ _ _).symm

theorem isMono_of_terminal_dom {C : Category.{u, v}} {T Y : C.Obj}
    (hT : IsTerminal C T) (f : C.Hom T Y) : IsMono f := by
  intro Z u v _
  rcases hT Z with ⟨t, ht⟩
  exact (ht u).trans (ht v).symm

theorem isMono_iff_kernelPair_self {C : Category.{u, v}} {X Y : C.Obj} (f : C.Hom X Y) :
    IsMono f ↔ IsPullback f f (C.id X) (C.id X) := by
  constructor
  · intro hf
    refine ⟨rfl, ?_⟩
    intro Z u v heq
    have huv : u = v := hf heq
    refine ⟨u, ⟨C.id_comp u, huv ▸ C.id_comp u⟩, ?_⟩
    intro h' hh1 _
    simpa using hh1
  · intro hpb Z u v heq
    rcases hpb.2 u v heq with ⟨h, ⟨h1, h2⟩, _⟩
    calc
      u = C.comp (C.id X) h := h1.symm
      _ = v := h2

theorem isMono_iff_kernelPair_eq {C : Category.{u, v}} {X Y P : C.Obj}
    {f : C.Hom X Y} {π₁ π₂ : C.Hom P X}
    (hpb : IsPullback f f π₁ π₂) :
    IsMono f ↔ π₁ = π₂ := by
  constructor
  · intro hf
    exact hf hpb.1
  · intro heq Z u v hcomp
    rcases hpb.2 u v hcomp with ⟨h, ⟨h1, h2⟩, _⟩
    calc
      u = C.comp π₁ h := h1.symm
      _ = C.comp π₂ h := by rw [heq]
      _ = v := h2

theorem isTerminal_of_iso {C : Category.{u, v}} {T₁ T₂ : C.Obj}
    (hT : IsTerminal C T₁) (e : Iso (C := C) T₁ T₂) : IsTerminal C T₂ := by
  intro X
  rcases hT X with ⟨t, ht⟩
  refine ⟨C.comp e.hom t, ?_⟩
  intro t'
  have ht' : C.comp e.inv t' = t := ht (C.comp e.inv t')
  calc
    t' = C.comp (C.id T₂) t' := (C.id_comp t').symm
    _ = C.comp (C.comp e.hom e.inv) t' := by rw [e.inv_hom]
    _ = C.comp e.hom (C.comp e.inv t') := C.assoc _ _ _
    _ = C.comp e.hom t := by rw [ht']

theorem isTerminal_unique_iso {C : Category.{u, v}} {T₁ T₂ : C.Obj}
    (h₁ : IsTerminal C T₁) (h₂ : IsTerminal C T₂) :
    ∃ e : Iso (C := C) T₁ T₂, ∀ e' : Iso (C := C) T₁ T₂, e' = e := by
  rcases h₂ T₁ with ⟨t12, ht12⟩
  rcases h₁ T₂ with ⟨t21, ht21⟩
  rcases h₁ T₁ with ⟨u1, hu1⟩
  rcases h₂ T₂ with ⟨u2, hu2⟩
  let e : Iso (C := C) T₁ T₂ :=
    { hom := t12
      inv := t21
      hom_inv := (hu1 (C.comp t21 t12)).trans (hu1 (C.id T₁)).symm
      inv_hom := (hu2 (C.comp t12 t21)).trans (hu2 (C.id T₂)).symm }
  refine ⟨e, fun e' => Iso.eq_of_hom_eq (ht12 e'.hom)⟩

theorem isProduct_of_iso {C : Category.{u, v}} {X Y P Q : C.Obj}
    {π₁ : C.Hom P X} {π₂ : C.Hom P Y} (hp : IsProduct π₁ π₂)
    (e : Iso (C := C) P Q) :
    IsProduct (C.comp π₁ e.inv) (C.comp π₂ e.inv) := by
  intro Z u v
  rcases hp u v with ⟨h, ⟨h1, h2⟩, huniq⟩
  refine ⟨C.comp e.hom h, ⟨?_, ?_⟩, ?_⟩
  · calc
      C.comp (C.comp π₁ e.inv) (C.comp e.hom h)
        = C.comp π₁ (C.comp (C.comp e.inv e.hom) h) := by simp only [C.assoc]
      _ = u := by rw [e.hom_inv, C.id_comp, h1]
  · calc
      C.comp (C.comp π₂ e.inv) (C.comp e.hom h)
        = C.comp π₂ (C.comp (C.comp e.inv e.hom) h) := by simp only [C.assoc]
      _ = v := by rw [e.hom_inv, C.id_comp, h2]
  · intro h' hh1 hh2
    have hEq : C.comp e.inv h' = h := huniq (C.comp e.inv h')
      (by simpa [C.assoc] using hh1) (by simpa [C.assoc] using hh2)
    calc
      h' = C.comp (C.id Q) h' := (C.id_comp h').symm
      _ = C.comp (C.comp e.hom e.inv) h' := by rw [e.inv_hom]
      _ = C.comp e.hom (C.comp e.inv h') := C.assoc _ _ _
      _ = C.comp e.hom h := by rw [hEq]

theorem isProduct_unique_iso {C : Category.{u, v}} {X Y P Q : C.Obj}
    {π₁ : C.Hom P X} {π₂ : C.Hom P Y} (hp : IsProduct π₁ π₂)
    {q₁ : C.Hom Q X} {q₂ : C.Hom Q Y} (hq : IsProduct q₁ q₂) :
    ∃ e : Iso (C := C) P Q,
      C.comp q₁ e.hom = π₁ ∧ C.comp q₂ e.hom = π₂ ∧
      ∀ e' : Iso (C := C) P Q,
        C.comp q₁ e'.hom = π₁ → C.comp q₂ e'.hom = π₂ → e' = e := by
  rcases hq π₁ π₂ with ⟨hom, ⟨h1, h2⟩, huniq⟩
  rcases hp q₁ q₂ with ⟨inv, ⟨k1, k2⟩, kuniq⟩
  have hInvHom : C.comp hom inv = C.id Q := by
    rcases hq q₁ q₂ with ⟨_, _, qUniq⟩
    have hh1 : C.comp q₁ (C.comp hom inv) = q₁ := by
      rw [← C.assoc, h1, k1]
    have hh2 : C.comp q₂ (C.comp hom inv) = q₂ := by
      rw [← C.assoc, h2, k2]
    exact (qUniq (C.comp hom inv) hh1 hh2).trans
      (qUniq (C.id Q) (C.comp_id q₁) (C.comp_id q₂)).symm
  have hHomInv : C.comp inv hom = C.id P := by
    rcases hp π₁ π₂ with ⟨_, _, pUniq⟩
    have hh1 : C.comp π₁ (C.comp inv hom) = π₁ := by
      rw [← C.assoc, k1, h1]
    have hh2 : C.comp π₂ (C.comp inv hom) = π₂ := by
      rw [← C.assoc, k2, h2]
    exact (pUniq (C.comp inv hom) hh1 hh2).trans
      (pUniq (C.id P) (C.comp_id π₁) (C.comp_id π₂)).symm
  let e : Iso (C := C) P Q := ⟨hom, inv, hHomInv, hInvHom⟩
  refine ⟨e, h1, h2, fun e' e1 e2 => Iso.eq_of_hom_eq (huniq e'.hom e1 e2)⟩

theorem isPullback_symm {C : Category.{u, v}} {X Y S P : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S} {π₁ : C.Hom P X} {π₂ : C.Hom P Y}
    (hpb : IsPullback f g π₁ π₂) : IsPullback g f π₂ π₁ := by
  refine ⟨hpb.1.symm, ?_⟩
  intro Z u v heq
  rcases hpb.2 v u heq.symm with ⟨h, ⟨h1, h2⟩, huniq⟩
  exact ⟨h, ⟨h2, h1⟩, fun h' a b => huniq h' b a⟩

theorem isPullback_of_iso {C : Category.{u, v}} {X Y S P Q : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S} {π₁ : C.Hom P X} {π₂ : C.Hom P Y}
    (hpb : IsPullback f g π₁ π₂) (e : Iso (C := C) P Q) :
    IsPullback f g (C.comp π₁ e.inv) (C.comp π₂ e.inv) := by
  refine ⟨?_, ?_⟩
  · calc
      C.comp f (C.comp π₁ e.inv) = C.comp (C.comp f π₁) e.inv := (C.assoc _ _ _).symm
      _ = C.comp (C.comp g π₂) e.inv := by rw [hpb.1]
      _ = C.comp g (C.comp π₂ e.inv) := C.assoc _ _ _
  · intro Z u v heq
    rcases hpb.2 u v heq with ⟨h, ⟨h1, h2⟩, huniq⟩
    refine ⟨C.comp e.hom h, ⟨?_, ?_⟩, ?_⟩
    · calc
        C.comp (C.comp π₁ e.inv) (C.comp e.hom h)
          = C.comp π₁ (C.comp (C.comp e.inv e.hom) h) := by simp only [C.assoc]
        _ = u := by rw [e.hom_inv, C.id_comp, h1]
    · calc
        C.comp (C.comp π₂ e.inv) (C.comp e.hom h)
          = C.comp π₂ (C.comp (C.comp e.inv e.hom) h) := by simp only [C.assoc]
        _ = v := by rw [e.hom_inv, C.id_comp, h2]
    · intro h' hh1 hh2
      have hEq : C.comp e.inv h' = h := huniq (C.comp e.inv h')
        (by simpa [C.assoc] using hh1) (by simpa [C.assoc] using hh2)
      calc
        h' = C.comp (C.id Q) h' := (C.id_comp h').symm
        _ = C.comp (C.comp e.hom e.inv) h' := by rw [e.inv_hom]
        _ = C.comp e.hom (C.comp e.inv h') := C.assoc _ _ _
        _ = C.comp e.hom h := by rw [hEq]

theorem isPullback_unique_iso {C : Category.{u, v}} {X Y S P Q : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S}
    {π₁ : C.Hom P X} {π₂ : C.Hom P Y} (hp : IsPullback f g π₁ π₂)
    {q₁ : C.Hom Q X} {q₂ : C.Hom Q Y} (hq : IsPullback f g q₁ q₂) :
    ∃ e : Iso (C := C) P Q,
      C.comp q₁ e.hom = π₁ ∧ C.comp q₂ e.hom = π₂ ∧
      ∀ e' : Iso (C := C) P Q,
        C.comp q₁ e'.hom = π₁ → C.comp q₂ e'.hom = π₂ → e' = e := by
  rcases hq.2 π₁ π₂ hp.1 with ⟨hom, ⟨h1, h2⟩, huniq⟩
  rcases hp.2 q₁ q₂ hq.1 with ⟨inv, ⟨k1, k2⟩, _⟩
  have hInvHom : C.comp hom inv = C.id Q := by
    rcases hq.2 q₁ q₂ hq.1 with ⟨_, _, qUniq⟩
    have hh1 : C.comp q₁ (C.comp hom inv) = q₁ := by rw [← C.assoc, h1, k1]
    have hh2 : C.comp q₂ (C.comp hom inv) = q₂ := by rw [← C.assoc, h2, k2]
    exact (qUniq (C.comp hom inv) hh1 hh2).trans
      (qUniq (C.id Q) (C.comp_id q₁) (C.comp_id q₂)).symm
  have hHomInv : C.comp inv hom = C.id P := by
    rcases hp.2 π₁ π₂ hp.1 with ⟨_, _, pUniq⟩
    have hh1 : C.comp π₁ (C.comp inv hom) = π₁ := by rw [← C.assoc, k1, h1]
    have hh2 : C.comp π₂ (C.comp inv hom) = π₂ := by rw [← C.assoc, k2, h2]
    exact (pUniq (C.comp inv hom) hh1 hh2).trans
      (pUniq (C.id P) (C.comp_id π₁) (C.comp_id π₂)).symm
  let e : Iso (C := C) P Q := ⟨hom, inv, hHomInv, hInvHom⟩
  refine ⟨e, h1, h2, fun e' e1 e2 => Iso.eq_of_hom_eq (huniq e'.hom e1 e2)⟩

theorem isPullback_mono_left {C : Category.{u, v}} {X Y S P : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S} {π₁ : C.Hom P X} {π₂ : C.Hom P Y}
    (hpb : IsPullback f g π₁ π₂) (hg : IsMono g) : IsMono π₁ := by
  intro Z u v hu
  have hfv : C.comp g (C.comp π₂ u) = C.comp g (C.comp π₂ v) := by
    calc
      C.comp g (C.comp π₂ u) = C.comp (C.comp g π₂) u := (C.assoc _ _ _).symm
      _ = C.comp (C.comp f π₁) u := by rw [hpb.1]
      _ = C.comp f (C.comp π₁ u) := C.assoc _ _ _
      _ = C.comp f (C.comp π₁ v) := by rw [hu]
      _ = C.comp (C.comp f π₁) v := (C.assoc _ _ _).symm
      _ = C.comp (C.comp g π₂) v := by rw [hpb.1]
      _ = C.comp g (C.comp π₂ v) := C.assoc _ _ _
  have hv : C.comp π₂ u = C.comp π₂ v := hg hfv
  have hEq : C.comp f (C.comp π₁ u) = C.comp g (C.comp π₂ u) := by
    rw [← C.assoc, hpb.1, C.assoc]
  rcases hpb.2 (C.comp π₁ u) (C.comp π₂ u) hEq with ⟨_, _, huniq⟩
  exact (huniq u rfl rfl).trans (huniq v hu.symm hv.symm).symm

theorem isPullback_mono_right {C : Category.{u, v}} {X Y S P : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S} {π₁ : C.Hom P X} {π₂ : C.Hom P Y}
    (hpb : IsPullback f g π₁ π₂) (hf : IsMono f) : IsMono π₂ :=
  isPullback_mono_left (isPullback_symm hpb) hf

theorem isPullback_pasting_comp {C : Category.{u, v}} {P Q X A B S : C.Obj}
    {p₁ : C.Hom P Q} {p₂ : C.Hom P A}
    {q₁ : C.Hom Q X} {q₂ : C.Hom Q B}
    {h₁ : C.Hom A B} {h₂ : C.Hom B S} {f : C.Hom X S}
    (hLeft : IsPullback q₂ h₁ p₁ p₂) (hRight : IsPullback f h₂ q₁ q₂) :
    IsPullback f (C.comp h₂ h₁) (C.comp q₁ p₁) p₂ := by
  refine ⟨?_, ?_⟩
  · calc
      C.comp f (C.comp q₁ p₁) = C.comp (C.comp f q₁) p₁ := (C.assoc _ _ _).symm
      _ = C.comp (C.comp h₂ q₂) p₁ := by rw [hRight.1]
      _ = C.comp h₂ (C.comp q₂ p₁) := C.assoc _ _ _
      _ = C.comp h₂ (C.comp h₁ p₂) := by rw [hLeft.1]
      _ = C.comp (C.comp h₂ h₁) p₂ := (C.assoc _ _ _).symm
  · intro Z u v heq
    have heqR : C.comp f u = C.comp h₂ (C.comp h₁ v) := by
      simpa [C.assoc] using heq
    rcases hRight.2 u (C.comp h₁ v) heqR with ⟨k, ⟨hk1, hk2⟩, hkUniq⟩
    rcases hLeft.2 k v hk2 with ⟨w, ⟨hw1, hw2⟩, hwUniq⟩
    refine ⟨w, ⟨?_, hw2⟩, ?_⟩
    · rw [C.assoc, hw1, hk1]
    · intro w' hw'1 hw'2
      have hq2w' : C.comp q₂ (C.comp p₁ w') = C.comp h₁ v := by
        rw [← C.assoc, hLeft.1, C.assoc, hw'2]
      have hp1w' : C.comp p₁ w' = k :=
        hkUniq (C.comp p₁ w') (by simpa [C.assoc] using hw'1) hq2w'
      exact hwUniq w' hp1w' hw'2

theorem isPullback_pasting_cancel {C : Category.{u, v}} {P Q X A B S : C.Obj}
    {p₁ : C.Hom P Q} {p₂ : C.Hom P A}
    {q₁ : C.Hom Q X} {q₂ : C.Hom Q B}
    {h₁ : C.Hom A B} {h₂ : C.Hom B S} {f : C.Hom X S}
    (hLeftComm : C.comp q₂ p₁ = C.comp h₁ p₂)
    (hRight : IsPullback f h₂ q₁ q₂)
    (hOuter : IsPullback f (C.comp h₂ h₁) (C.comp q₁ p₁) p₂) :
    IsPullback q₂ h₁ p₁ p₂ := by
  refine ⟨hLeftComm, ?_⟩
  intro Z u v heq
  have heqOuter : C.comp f (C.comp q₁ u) = C.comp (C.comp h₂ h₁) v := by
    calc
      C.comp f (C.comp q₁ u) = C.comp (C.comp f q₁) u := (C.assoc _ _ _).symm
      _ = C.comp (C.comp h₂ q₂) u := by rw [hRight.1]
      _ = C.comp h₂ (C.comp q₂ u) := C.assoc _ _ _
      _ = C.comp h₂ (C.comp h₁ v) := by rw [heq]
      _ = C.comp (C.comp h₂ h₁) v := (C.assoc _ _ _).symm
  rcases hOuter.2 (C.comp q₁ u) v heqOuter with ⟨w, ⟨hw1, hw2⟩, hwUniq⟩
  have hwq2 : C.comp q₂ (C.comp p₁ w) = C.comp h₁ v := by
    rw [← C.assoc, hLeftComm, C.assoc, hw2]
  have hp1w : C.comp p₁ w = u := by
    rcases hRight.2 (C.comp q₁ u) (C.comp h₁ v) (by simpa [C.assoc] using heqOuter) with
      ⟨_, _, rUniq⟩
    have hA : C.comp p₁ w = _ := rUniq (C.comp p₁ w) (by simpa [C.assoc] using hw1) hwq2
    have hB : u = _ := rUniq u rfl heq
    exact hA.trans hB.symm
  refine ⟨w, ⟨hp1w, hw2⟩, ?_⟩
  intro w' hw'1 hw'2
  exact hwUniq w' (by rw [C.assoc, hw'1]) hw'2

theorem isPullback_of_terminal_prod {C : Category.{u, v}} {X Y T P : C.Obj}
    (hT : IsTerminal C T) (bX : C.Hom X T) (bY : C.Hom Y T)
    (π₁ : C.Hom P X) (π₂ : C.Hom P Y) :
    IsProduct π₁ π₂ ↔ IsPullback bX bY π₁ π₂ := by
  constructor
  · intro hp
    rcases hT P with ⟨_, htP⟩
    refine ⟨(htP (C.comp bX π₁)).trans (htP (C.comp bY π₂)).symm, ?_⟩
    intro Z u v _
    exact hp u v
  · intro hpb Z u v
    rcases hT Z with ⟨_, htZ⟩
    exact hpb.2 u v ((htZ (C.comp bX u)).trans (htZ (C.comp bY v)).symm)

theorem isExponential_transport_prod {C : Category.{u, v}} {X Y E P Q : C.Obj}
    {π₁ : C.Hom P E} {π₂ : C.Hom P X} {ev : C.Hom P Y}
    (he : IsExponential π₁ π₂ ev)
    {q₁ : C.Hom Q E} {q₂ : C.Hom Q X} (hq : IsProduct q₁ q₂) :
    ∃ e : Iso (C := C) Q P,
      C.comp π₁ e.hom = q₁ ∧ C.comp π₂ e.hom = q₂ ∧
      IsExponential q₁ q₂ (C.comp ev e.hom) := by
  rcases isProduct_unique_iso hq he.1 with ⟨e, he1, he2, _⟩
  refine ⟨e, he1, he2, hq, ?_⟩
  intro Z PX r₁ r₂ hr h
  rcases he.2 r₁ r₂ hr h with ⟨g, ⟨gId, hg1, hg2, hgev⟩, hgUniq⟩
  refine ⟨g, ⟨C.comp e.inv gId, ?_, ?_, ?_⟩, ?_⟩
  · calc
      C.comp q₁ (C.comp e.inv gId)
        = C.comp (C.comp (C.comp π₁ e.hom) e.inv) gId := by rw [he1, C.assoc]
      _ = C.comp π₁ (C.comp (C.comp e.hom e.inv) gId) := by simp only [C.assoc]
      _ = C.comp g r₁ := by rw [e.inv_hom, C.id_comp, hg1]
  · calc
      C.comp q₂ (C.comp e.inv gId)
        = C.comp (C.comp (C.comp π₂ e.hom) e.inv) gId := by rw [he2, C.assoc]
      _ = C.comp π₂ (C.comp (C.comp e.hom e.inv) gId) := by simp only [C.assoc]
      _ = r₂ := by rw [e.inv_hom, C.id_comp, hg2]
  · calc
      C.comp (C.comp ev e.hom) (C.comp e.inv gId)
        = C.comp ev (C.comp (C.comp e.hom e.inv) gId) := by simp only [C.assoc]
      _ = h := by rw [e.inv_hom, C.id_comp, hgev]
  · intro g' gId' h1' h2' hEv'
    refine hgUniq g' (C.comp e.hom gId') ?_ ?_ ?_
    · rw [← C.assoc, he1, h1']
    · rw [← C.assoc, he2, h2']
    · rw [← C.assoc, hEv']

theorem isExponential_unique_iso {C : Category.{u, v}} {X Y E₁ P₁ E₂ P₂ : C.Obj}
    {π₁ : C.Hom P₁ E₁} {π₂ : C.Hom P₁ X} {ev₁ : C.Hom P₁ Y}
    (h₁ : IsExponential π₁ π₂ ev₁)
    {q₁ : C.Hom P₂ E₂} {q₂ : C.Hom P₂ X} {ev₂ : C.Hom P₂ Y}
    (h₂ : IsExponential q₁ q₂ ev₂) :
    ∃ e : Iso (C := C) E₁ E₂,
      (∃ eP : C.Hom P₁ P₂,
        C.comp q₁ eP = C.comp e.hom π₁ ∧ C.comp q₂ eP = π₂ ∧ C.comp ev₂ eP = ev₁) ∧
      ∀ (e' : Iso (C := C) E₁ E₂) (eP' : C.Hom P₁ P₂),
        C.comp q₁ eP' = C.comp e'.hom π₁ → C.comp q₂ eP' = π₂ → C.comp ev₂ eP' = ev₁ →
        e' = e := by
  rcases h₂.2 π₁ π₂ h₁.1 ev₁ with ⟨g, ⟨gId1, hg1, hg2, hgev⟩, hgUniq⟩
  rcases h₁.2 q₁ q₂ h₂.1 ev₂ with ⟨k, ⟨gId2, hk1, hk2, hkev⟩, hkUniq⟩
  have hkg : C.comp k g = C.id E₁ := by
    rcases h₁.2 π₁ π₂ h₁.1 ev₁ with ⟨_, _, h1Uniq⟩
    have hA := h1Uniq (C.comp k g) (C.comp gId2 gId1)
      (by rw [← C.assoc, hk1, C.assoc, hg1, ← C.assoc])
      (by rw [← C.assoc, hk2, hg2])
      (by rw [← C.assoc, hkev, hgev])
    have hB := h1Uniq (C.id E₁) (C.id P₁)
      (by rw [C.comp_id, C.id_comp]) (C.comp_id π₂) (C.comp_id ev₁)
    exact hA.trans hB.symm
  have hgk : C.comp g k = C.id E₂ := by
    rcases h₂.2 q₁ q₂ h₂.1 ev₂ with ⟨_, _, h2Uniq⟩
    have hA := h2Uniq (C.comp g k) (C.comp gId1 gId2)
      (by rw [← C.assoc, hg1, C.assoc, hk1, ← C.assoc])
      (by rw [← C.assoc, hg2, hk2])
      (by rw [← C.assoc, hgev, hkev])
    have hB := h2Uniq (C.id E₂) (C.id P₂)
      (by rw [C.comp_id, C.id_comp]) (C.comp_id q₂) (C.comp_id ev₂)
    exact hA.trans hB.symm
  let e : Iso (C := C) E₁ E₂ := ⟨g, k, hkg, hgk⟩
  refine ⟨e, ⟨gId1, hg1, hg2, hgev⟩, ?_⟩
  intro e' eP' h1' h2' hEv'
  exact Iso.eq_of_hom_eq (hgUniq e'.hom eP' h1' h2' hEv')

theorem isNNO_unique_iso {C : Category.{u, v}} {T₁ N₁ T₂ N₂ : C.Obj}
    {z₁ : C.Hom T₁ N₁} {s₁ : C.Hom N₁ N₁} (h₁ : IsNNO z₁ s₁)
    {z₂ : C.Hom T₂ N₂} {s₂ : C.Hom N₂ N₂} (h₂ : IsNNO z₂ s₂) :
    ∃ (tIso : Iso (C := C) T₁ T₂) (e : Iso (C := C) N₁ N₂),
      C.comp e.hom z₁ = C.comp z₂ tIso.hom ∧ C.comp e.hom s₁ = C.comp s₂ e.hom ∧
      ∀ e' : Iso (C := C) N₁ N₂,
        C.comp e'.hom z₁ = C.comp z₂ tIso.hom →
        C.comp e'.hom s₁ = C.comp s₂ e'.hom → e' = e := by
  rcases isTerminal_unique_iso h₁.1 h₂.1 with ⟨tIso, _⟩
  rcases h₁.2 (C.comp z₂ tIso.hom) s₂ with ⟨u, ⟨hu1, hu2⟩, huUniq⟩
  rcases h₂.2 (C.comp z₁ tIso.inv) s₁ with ⟨v, ⟨hv1, hv2⟩, hvUniq⟩
  have hvu : C.comp v u = C.id N₁ := by
    rcases h₁.2 z₁ s₁ with ⟨_, _, h1Uniq⟩
    have hA := h1Uniq (C.comp v u)
      (by rw [C.assoc, hu1, ← C.assoc, hv1, C.assoc, tIso.hom_inv, C.comp_id])
      (by rw [C.assoc, hu2, ← C.assoc, hv2, C.assoc])
    have hB := h1Uniq (C.id N₁) (C.id_comp z₁) (by rw [C.id_comp, C.comp_id])
    exact hA.trans hB.symm
  have huv : C.comp u v = C.id N₂ := by
    rcases h₂.2 z₂ s₂ with ⟨_, _, h2Uniq⟩
    have hA := h2Uniq (C.comp u v)
      (by rw [C.assoc, hv1, ← C.assoc, hu1, C.assoc, tIso.inv_hom, C.comp_id])
      (by rw [C.assoc, hv2, ← C.assoc, hu2, C.assoc])
    have hB := h2Uniq (C.id N₂) (C.id_comp z₂) (by rw [C.id_comp, C.comp_id])
    exact hA.trans hB.symm
  let e : Iso (C := C) N₁ N₂ := ⟨u, v, hvu, huv⟩
  refine ⟨tIso, e, hu1, hu2, fun e' e1 e2 => Iso.eq_of_hom_eq (huUniq e'.hom e1 e2)⟩

theorem isClassifier_iso_unique {C : Category.{u, v}} {T₁ Ω₁ T₂ Ω₂ : C.Obj}
    {t₁ : C.Hom T₁ Ω₁} (h₁ : IsSubobjectClassifier t₁)
    {t₂ : C.Hom T₂ Ω₂} (h₂ : IsSubobjectClassifier t₂) :
    ∃ (tIso : Iso (C := C) T₁ T₂) (ωIso : Iso (C := C) Ω₁ Ω₂),
      IsPullback ωIso.hom t₂ t₁ tIso.hom ∧
      ∀ ω' : Iso (C := C) Ω₁ Ω₂,
        IsPullback ω'.hom t₂ t₁ tIso.hom → ω' = ωIso := by
  rcases isTerminal_unique_iso h₁.1 h₂.1 with ⟨tIso, htUniq⟩
  have hm₁ : IsMono t₁ := isMono_of_terminal_dom h₁.1 t₁
  have hm₂ : IsMono t₂ := isMono_of_terminal_dom h₂.1 t₂
  rcases h₂.2 t₁ hm₁ with ⟨χ₁₂, ⟨b₁₂, hpb₁₂⟩, hχ₁₂Uniq⟩
  rcases h₁.2 t₂ hm₂ with ⟨χ₂₁, ⟨b₂₁, hpb₂₁⟩, hχ₂₁Uniq⟩
  rcases h₂.1 T₁ with ⟨_, hb₁₂Uniq⟩
  rcases h₁.1 T₂ with ⟨_, hb₂₁Uniq⟩
  have hb₁₂Eq : b₁₂ = tIso.hom := (hb₁₂Uniq b₁₂).trans (hb₁₂Uniq tIso.hom).symm
  have hb₂₁Eq : b₂₁ = tIso.inv := (hb₂₁Uniq b₂₁).trans (hb₂₁Uniq tIso.inv).symm
  rw [hb₁₂Eq] at hpb₁₂
  rw [hb₂₁Eq] at hpb₂₁
  have hPbId₁ : IsPullback (C.id Ω₁) t₁ t₁ (C.id T₁) := by
    refine ⟨by simp, ?_⟩
    intro Z u v heq
    refine ⟨v, ⟨?_, C.id_comp v⟩, fun h' _ hh2 => by simpa using hh2⟩
    simpa using heq.symm
  have hPbId₂ : IsPullback (C.id Ω₂) t₂ t₂ (C.id T₂) := by
    refine ⟨by simp, ?_⟩
    intro Z u v heq
    refine ⟨v, ⟨?_, C.id_comp v⟩, fun h' _ hh2 => by simpa using hh2⟩
    simpa using heq.symm
  have hOuter₁ : IsPullback (C.comp χ₂₁ χ₁₂) t₁ t₁ (C.comp tIso.inv tIso.hom) :=
    isPullback_symm (isPullback_pasting_comp (isPullback_symm hpb₁₂) (isPullback_symm hpb₂₁))
  rw [tIso.hom_inv] at hOuter₁
  have hOuter₂ : IsPullback (C.comp χ₁₂ χ₂₁) t₂ t₂ (C.comp tIso.hom tIso.inv) :=
    isPullback_symm (isPullback_pasting_comp (isPullback_symm hpb₂₁) (isPullback_symm hpb₁₂))
  rw [tIso.inv_hom] at hOuter₂
  rcases h₁.2 t₁ hm₁ with ⟨χ₁, _, hχ₁Uniq⟩
  rcases h₂.2 t₂ hm₂ with ⟨χ₂, _, hχ₂Uniq⟩
  have h2112 : C.comp χ₂₁ χ₁₂ = C.id Ω₁ :=
    (hχ₁Uniq (C.comp χ₂₁ χ₁₂) (C.id T₁) hOuter₁).trans
      (hχ₁Uniq (C.id Ω₁) (C.id T₁) hPbId₁).symm
  have h1221 : C.comp χ₁₂ χ₂₁ = C.id Ω₂ :=
    (hχ₂Uniq (C.comp χ₁₂ χ₂₁) (C.id T₂) hOuter₂).trans
      (hχ₂Uniq (C.id Ω₂) (C.id T₂) hPbId₂).symm
  let ωIso : Iso (C := C) Ω₁ Ω₂ := ⟨χ₁₂, χ₂₁, h2112, h1221⟩
  refine ⟨tIso, ωIso, hpb₁₂, fun ω' hpb' => Iso.eq_of_hom_eq (hχ₁₂Uniq ω'.hom tIso.hom hpb')⟩

-- ============================================================
-- 3. Chosen structure extracted on demand (noncomputable)
-- ============================================================

/-- Chosen categorical limits/exponentials/classifier/NNO over `C`, constructible
from any `ToposWithNNO C` via `Classical.choice`. -/
structure ChosenToposWithNNO (C : Category.{u, v}) : Type (max u v) where
  top : C.Obj
  top_isTerminal : IsTerminal C top
  bang : (X : C.Obj) → C.Hom X top
  bang_unique : {X : C.Obj} → (f : C.Hom X top) → f = bang X
  prod : C.Obj → C.Obj → C.Obj
  fst : {X Y : C.Obj} → C.Hom (prod X Y) X
  snd : {X Y : C.Obj} → C.Hom (prod X Y) Y
  prod_isProduct : {X Y : C.Obj} → IsProduct (fst (X := X) (Y := Y)) (snd (X := X) (Y := Y))
  pb : {X Y S : C.Obj} → C.Hom X S → C.Hom Y S → C.Obj
  pbFst : {X Y S : C.Obj} → (f : C.Hom X S) → (g : C.Hom Y S) → C.Hom (pb f g) X
  pbSnd : {X Y S : C.Obj} → (f : C.Hom X S) → (g : C.Hom Y S) → C.Hom (pb f g) Y
  pb_isPullback : {X Y S : C.Obj} → (f : C.Hom X S) → (g : C.Hom Y S) →
    IsPullback f g (pbFst f g) (pbSnd f g)
  exp : C.Obj → C.Obj → C.Obj
  eval : {X Y : C.Obj} → C.Hom (prod (exp Y X) X) Y
  exp_isExponential : {X Y : C.Obj} →
    IsExponential (fst (X := exp Y X) (Y := X)) (snd (X := exp Y X) (Y := X))
      (eval (X := X) (Y := Y))
  omega : C.Obj
  trueMor : C.Hom top omega
  classifier_isClassifier : IsSubobjectClassifier trueMor
  nat : C.Obj
  zero : C.Hom top nat
  suc : C.Hom nat nat
  nno_isNNO : IsNNO zero suc

noncomputable def ChosenToposWithNNO.ofToposWithNNO {C : Category.{u, v}}
    (h : ToposWithNNO C) : ChosenToposWithNNO C := by
  let top := Classical.choose h.has_terminal
  have hTop : IsTerminal C top := Classical.choose_spec h.has_terminal
  let bang : (X : C.Obj) → C.Hom X top := fun X => Classical.choose (hTop X)
  have hBang : ∀ {X : C.Obj} (f : C.Hom X top), f = bang X :=
    fun {X} => Classical.choose_spec (hTop X)
  let prodData : (X Y : C.Obj) → Σ' (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y), IsProduct π₁ π₂ :=
    fun X Y =>
      let hP := h.has_products X Y
      let P := Classical.choose hP
      let h1 := Classical.choose_spec hP
      let π₁ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let π₂ := Classical.choose h2
      have hp : IsProduct π₁ π₂ := Classical.choose_spec h2
      ⟨P, π₁, π₂, hp⟩
  let pbData : {X Y S : C.Obj} → (f : C.Hom X S) → (g : C.Hom Y S) →
      Σ' (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y), IsPullback f g π₁ π₂ :=
    fun f g =>
      let hPb := h.has_pullbacks f g
      let P := Classical.choose hPb
      let h1 := Classical.choose_spec hPb
      let π₁ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let π₂ := Classical.choose h2
      have hpb : IsPullback f g π₁ π₂ := Classical.choose_spec h2
      ⟨P, π₁, π₂, hpb⟩
  let expObj : C.Obj → C.Obj → C.Obj := fun Y X => Classical.choose (h.has_exponentials X Y)
  let expWit : (X Y : C.Obj) →
      Σ' (ev : C.Hom (prodData (expObj Y X) X).1 Y),
        IsExponential (prodData (expObj Y X) X).2.1 (prodData (expObj Y X) X).2.2.1 ev :=
    fun X Y =>
      let h1 := Classical.choose_spec (h.has_exponentials X Y)
      let P := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let π₁ := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let π₂ := Classical.choose h3
      let h4 := Classical.choose_spec h3
      let ev := Classical.choose h4
      let hev : IsExponential π₁ π₂ ev := Classical.choose_spec h4
      let hT := isExponential_transport_prod hev (prodData (expObj Y X) X).2.2.2
      let e := Classical.choose hT
      let he := Classical.choose_spec hT
      ⟨C.comp ev e.hom, he.2.2⟩
  let hCls := h.has_classifier
  let tCls := Classical.choose hCls
  let hCls1 := Classical.choose_spec hCls
  let ω := Classical.choose hCls1
  let hCls2 := Classical.choose_spec hCls1
  let tMor := Classical.choose hCls2
  let htMor : IsSubobjectClassifier tMor := Classical.choose_spec hCls2
  let tIsoCls := Classical.choose (isTerminal_unique_iso hTop htMor.1)
  have htMorAligned : IsSubobjectClassifier (C.comp tMor tIsoCls.hom) := by
    refine ⟨hTop, ?_⟩
    intro X Y m hm
    rcases htMor.2 m hm with ⟨χ, ⟨b, hpb⟩, huniq⟩
    refine ⟨χ, ⟨C.comp tIsoCls.inv b, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · calc
          C.comp χ m = C.comp tMor b := hpb.1
          _ = C.comp tMor (C.comp (C.comp tIsoCls.hom tIsoCls.inv) b) := by
            rw [tIsoCls.inv_hom, C.id_comp]
          _ = C.comp (C.comp tMor tIsoCls.hom) (C.comp tIsoCls.inv b) := by
            simp only [C.assoc]
      · intro Z u v heq
        have heq' : C.comp χ u = C.comp tMor (C.comp tIsoCls.hom v) := by
          simpa [C.assoc] using heq
        rcases hpb.2 u (C.comp tIsoCls.hom v) heq' with ⟨h', ⟨hh1, hh2⟩, h'uniq⟩
        refine ⟨h', ⟨hh1, ?_⟩, ?_⟩
        · calc
            C.comp (C.comp tIsoCls.inv b) h'
              = C.comp tIsoCls.inv (C.comp b h') := C.assoc _ _ _
            _ = C.comp tIsoCls.inv (C.comp tIsoCls.hom v) := by rw [hh2]
            _ = v := by rw [← C.assoc, tIsoCls.hom_inv, C.id_comp]
        · intro h'' hh1' hh2'
          have hb'' : C.comp b h'' = C.comp tIsoCls.hom v := by
            calc
              C.comp b h'' = C.comp (C.id tCls) (C.comp b h'') := (C.id_comp _).symm
              _ = C.comp (C.comp tIsoCls.hom tIsoCls.inv) (C.comp b h'') := by rw [tIsoCls.inv_hom]
              _ = C.comp tIsoCls.hom (C.comp (C.comp tIsoCls.inv b) h'') := by simp only [C.assoc]
              _ = C.comp tIsoCls.hom v := by rw [hh2']
          exact h'uniq h'' hh1' hb''
    · intro χ' b' hpb'
      apply huniq χ' (C.comp tIsoCls.hom b')
      refine ⟨by simpa [C.assoc] using hpb'.1, ?_⟩
      intro Z u v heq
      have heq' : C.comp χ' u = C.comp (C.comp tMor tIsoCls.hom) (C.comp tIsoCls.inv v) := by
        calc
          C.comp χ' u = C.comp tMor v := heq
          _ = C.comp tMor (C.comp (C.comp tIsoCls.hom tIsoCls.inv) v) := by
            rw [tIsoCls.inv_hom, C.id_comp]
          _ = C.comp (C.comp tMor tIsoCls.hom) (C.comp tIsoCls.inv v) := by
            simp only [C.assoc]
      rcases hpb'.2 u (C.comp tIsoCls.inv v) heq' with ⟨h', ⟨hh1, hh2⟩, h'uniq⟩
      refine ⟨h', ⟨hh1, ?_⟩, ?_⟩
      · calc
          C.comp (C.comp tIsoCls.hom b') h'
            = C.comp tIsoCls.hom (C.comp b' h') := C.assoc _ _ _
          _ = C.comp tIsoCls.hom (C.comp tIsoCls.inv v) := by rw [hh2]
          _ = v := by rw [← C.assoc, tIsoCls.inv_hom, C.id_comp]
      · intro h'' hh1' hh2'
        have hb'' : C.comp b' h'' = C.comp tIsoCls.inv v := by
          calc
            C.comp b' h'' = C.comp (C.id top) (C.comp b' h'') := (C.id_comp _).symm
            _ = C.comp (C.comp tIsoCls.inv tIsoCls.hom) (C.comp b' h'') := by rw [tIsoCls.hom_inv]
            _ = C.comp tIsoCls.inv (C.comp (C.comp tIsoCls.hom b') h'') := by simp only [C.assoc]
            _ = C.comp tIsoCls.inv v := by rw [hh2']
        exact h'uniq h'' hh1' hb''
  let hNno := h.has_nno
  let tNno := Classical.choose hNno
  let hNno1 := Classical.choose_spec hNno
  let natObj := Classical.choose hNno1
  let hNno2 := Classical.choose_spec hNno1
  let zMor := Classical.choose hNno2
  let hNno3 := Classical.choose_spec hNno2
  let sMor := Classical.choose hNno3
  let hsMor : IsNNO zMor sMor := Classical.choose_spec hNno3
  let tIsoNno := Classical.choose (isTerminal_unique_iso hTop hsMor.1)
  have hNnoAligned : IsNNO (C.comp zMor tIsoNno.hom) sMor := by
    refine ⟨hTop, ?_⟩
    intro X q f
    rcases hsMor.2 (C.comp q tIsoNno.inv) f with ⟨u, ⟨hu1, hu2⟩, huniq⟩
    refine ⟨u, ⟨?_, hu2⟩, ?_⟩
    · calc
        C.comp u (C.comp zMor tIsoNno.hom)
          = C.comp (C.comp u zMor) tIsoNno.hom := (C.assoc _ _ _).symm
        _ = C.comp (C.comp q tIsoNno.inv) tIsoNno.hom := by rw [hu1]
        _ = q := by rw [C.assoc, tIsoNno.hom_inv, C.comp_id]
    · intro u' hu1' hu2'
      apply huniq u' _ hu2'
      calc
        C.comp u' zMor = C.comp (C.comp u' zMor) (C.id tNno) := (C.comp_id _).symm
        _ = C.comp (C.comp u' zMor) (C.comp tIsoNno.hom tIsoNno.inv) := by rw [tIsoNno.inv_hom]
        _ = C.comp (C.comp u' (C.comp zMor tIsoNno.hom)) tIsoNno.inv := by simp only [C.assoc]
        _ = C.comp q tIsoNno.inv := by rw [hu1']
  exact
    { top := top
      top_isTerminal := hTop
      bang := bang
      bang_unique := hBang
      prod := fun X Y => (prodData X Y).1
      fst := fun {X Y} => (prodData X Y).2.1
      snd := fun {X Y} => (prodData X Y).2.2.1
      prod_isProduct := fun {X Y} => (prodData X Y).2.2.2
      pb := fun f g => (pbData f g).1
      pbFst := fun f g => (pbData f g).2.1
      pbSnd := fun f g => (pbData f g).2.2.1
      pb_isPullback := fun f g => (pbData f g).2.2.2
      exp := expObj
      eval := fun {X Y} => (expWit X Y).1
      exp_isExponential := fun {X Y} => (expWit X Y).2
      omega := ω
      trueMor := C.comp tMor tIsoCls.hom
      classifier_isClassifier := htMorAligned
      nat := natObj
      zero := C.comp zMor tIsoNno.hom
      suc := sMor
      nno_isNNO := hNnoAligned }

-- ============================================================
-- 4. Functors, natural isomorphisms, logical functors, bi-initiality
-- ============================================================

structure Functor (C : Category.{u₁, v₁}) (D : Category.{u₂, v₂}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (f : C.Hom Y Z) → (g : C.Hom X Y) →
    map (C.comp f g) = D.comp (map f) (map g)

attribute [simp] Functor.map_id Functor.map_comp

namespace Functor

def id (C : Category.{u, v}) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def comp {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} {E : Category.{u₃, v₃}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

def mapIso {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}}
    (F : Functor C D) {X Y : C.Obj} (e : Iso (C := C) X Y) :
    Iso (C := D) (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

end Functor

/-- A natural isomorphism between two functors `F G : Functor C D`. -/
structure NatIso {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}}
    (F G : Functor C D) : Type (max u₁ v₂) where
  hom : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  inv : (X : C.Obj) → D.Hom (G.obj X) (F.obj X)
  hom_inv : (X : C.Obj) → D.comp (inv X) (hom X) = D.id (F.obj X)
  inv_hom : (X : C.Obj) → D.comp (hom X) (inv X) = D.id (G.obj X)
  naturality : {X Y : C.Obj} → (f : C.Hom X Y) →
    D.comp (hom Y) (F.map f) = D.comp (G.map f) (hom X)

namespace NatIso

def refl {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} (F : Functor C D) : NatIso F F where
  hom := fun X => D.id (F.obj X)
  inv := fun X => D.id (F.obj X)
  hom_inv := fun X => D.id_comp (D.id (F.obj X))
  inv_hom := fun X => D.id_comp (D.id (F.obj X))
  naturality := fun f => by rw [D.id_comp, D.comp_id]

def symm {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} {F G : Functor C D}
    (α : NatIso F G) : NatIso G F where
  hom := α.inv
  inv := α.hom
  hom_inv := α.inv_hom
  inv_hom := α.hom_inv
  naturality := fun {X Y} f => by
    calc
      D.comp (α.inv Y) (G.map f)
        = D.comp (α.inv Y) (D.comp (G.map f) (D.id (G.obj X))) := by rw [D.comp_id]
      _ = D.comp (α.inv Y) (D.comp (G.map f) (D.comp (α.hom X) (α.inv X))) := by
        rw [α.inv_hom]
      _ = D.comp (α.inv Y) (D.comp (D.comp (G.map f) (α.hom X)) (α.inv X)) := by
        rw [D.assoc]
      _ = D.comp (α.inv Y) (D.comp (D.comp (α.hom Y) (F.map f)) (α.inv X)) := by
        rw [α.naturality]
      _ = D.comp (D.comp (α.inv Y) (α.hom Y)) (D.comp (F.map f) (α.inv X)) := by
        simp only [D.assoc]
      _ = D.comp (F.map f) (α.inv X) := by rw [α.hom_inv, D.id_comp]

def trans {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} {F G H : Functor C D}
    (α : NatIso F G) (β : NatIso G H) : NatIso F H where
  hom := fun X => D.comp (β.hom X) (α.hom X)
  inv := fun X => D.comp (α.inv X) (β.inv X)
  hom_inv := fun X => by
    calc
      D.comp (D.comp (α.inv X) (β.inv X)) (D.comp (β.hom X) (α.hom X))
        = D.comp (α.inv X) (D.comp (D.comp (β.inv X) (β.hom X)) (α.hom X)) := by simp only [D.assoc]
      _ = D.comp (α.inv X) (D.comp (D.id (G.obj X)) (α.hom X)) := by rw [β.hom_inv]
      _ = D.comp (α.inv X) (α.hom X) := by rw [D.id_comp]
      _ = D.id (F.obj X) := α.hom_inv X
  inv_hom := fun X => by
    calc
      D.comp (D.comp (β.hom X) (α.hom X)) (D.comp (α.inv X) (β.inv X))
        = D.comp (β.hom X) (D.comp (D.comp (α.hom X) (α.inv X)) (β.inv X)) := by simp only [D.assoc]
      _ = D.comp (β.hom X) (D.comp (D.id (G.obj X)) (β.inv X)) := by rw [α.inv_hom]
      _ = D.comp (β.hom X) (β.inv X) := by rw [D.id_comp]
      _ = D.id (H.obj X) := β.inv_hom X
  naturality := fun {X Y} f => by
    calc
      D.comp (D.comp (β.hom Y) (α.hom Y)) (F.map f)
        = D.comp (β.hom Y) (D.comp (α.hom Y) (F.map f)) := D.assoc _ _ _
      _ = D.comp (β.hom Y) (D.comp (G.map f) (α.hom X)) := by rw [α.naturality]
      _ = D.comp (D.comp (β.hom Y) (G.map f)) (α.hom X) := (D.assoc _ _ _).symm
      _ = D.comp (D.comp (H.map f) (β.hom X)) (α.hom X) := by rw [β.naturality]
      _ = D.comp (H.map f) (D.comp (β.hom X) (α.hom X)) := D.assoc _ _ _

def componentIso {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} {F G : Functor C D}
    (α : NatIso F G) (X : C.Obj) : Iso (C := D) (F.obj X) (G.obj X) where
  hom := α.hom X
  inv := α.inv X
  hom_inv := α.hom_inv X
  inv_hom := α.inv_hom X

theorem eq_of_hom_eq {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} {F G : Functor C D}
    {α β : NatIso F G} (h : ∀ X : C.Obj, α.hom X = β.hom X) : α = β := by
  have hFun : α.hom = β.hom := funext h
  have hInv : α.inv = β.inv := funext fun X =>
    congrArg Iso.inv (Iso.eq_of_hom_eq (e₁ := α.componentIso X) (e₂ := β.componentIso X) (h X))
  cases α
  cases β
  simp only at hFun hInv
  subst hFun
  subst hInv
  rfl

end NatIso

/-- A functor preserving all elementary topos structure and NNO (representation-independently). -/
structure LogicalFunctor (C : Category.{u₁, v₁}) (D : Category.{u₂, v₂})
    extends Functor C D where
  preserves_terminal : ∀ {T : C.Obj}, IsTerminal C T → IsTerminal D (obj T)
  preserves_pullback : ∀ {X Y S P : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S} {π₁ : C.Hom P X} {π₂ : C.Hom P Y},
    IsPullback f g π₁ π₂ → IsPullback (map f) (map g) (map π₁) (map π₂)
  preserves_exponential : ∀ {X Y E P : C.Obj}
    {π₁ : C.Hom P E} {π₂ : C.Hom P X} {ev : C.Hom P Y},
    IsExponential π₁ π₂ ev → IsExponential (map π₁) (map π₂) (map ev)
  preserves_classifier : ∀ {T Ω : C.Obj} {trueMor : C.Hom T Ω},
    IsSubobjectClassifier trueMor → IsSubobjectClassifier (map trueMor)
  preserves_nno : ∀ {T N : C.Obj} {z : C.Hom T N} {s : C.Hom N N},
    IsNNO z s → IsNNO (map z) (map s)

namespace LogicalFunctor

def id (C : Category.{u, v}) : LogicalFunctor C C where
  toFunctor := Functor.id C
  preserves_terminal := fun h => h
  preserves_pullback := fun h => h
  preserves_exponential := fun h => h
  preserves_classifier := fun h => h
  preserves_nno := fun h => h

def comp {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}} {E : Category.{u₃, v₃}}
    (G : LogicalFunctor D E) (F : LogicalFunctor C D) : LogicalFunctor C E where
  toFunctor := Functor.comp G.toFunctor F.toFunctor
  preserves_terminal := fun h => G.preserves_terminal (F.preserves_terminal h)
  preserves_pullback := fun h => G.preserves_pullback (F.preserves_pullback h)
  preserves_exponential := fun h => G.preserves_exponential (F.preserves_exponential h)
  preserves_classifier := fun h => G.preserves_classifier (F.preserves_classifier h)
  preserves_nno := fun h => G.preserves_nno (F.preserves_nno h)

theorem preserves_mono {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}}
    (F : LogicalFunctor C D) {X Y : C.Obj} {f : C.Hom X Y} (hf : IsMono f) :
    IsMono (F.map f) := by
  have hpbC : IsPullback f f (C.id X) (C.id X) := (isMono_iff_kernelPair_self f).mp hf
  have hpbD : IsPullback (F.map f) (F.map f) (D.id (F.obj X)) (D.id (F.obj X)) := by
    simpa [F.map_id] using F.preserves_pullback hpbC
  intro Z u v h
  exact (isMono_iff_kernelPair_self (F.map f)).mpr hpbD (Z := Z) h

theorem preserves_product {C : Category.{u₁, v₁}} {D : Category.{u₂, v₂}}
    (F : LogicalFunctor C D) {T X Y P : C.Obj} (hT : IsTerminal C T)
    {π₁ : C.Hom P X} {π₂ : C.Hom P Y} (hp : IsProduct π₁ π₂) :
    IsProduct (F.map π₁) (F.map π₂) := by
  rcases hT X with ⟨bX, _⟩
  rcases hT Y with ⟨bY, _⟩
  have hpbC : IsPullback bX bY π₁ π₂ := (isPullback_of_terminal_prod hT bX bY π₁ π₂).mp hp
  have hpbD : IsPullback (F.map bX) (F.map bY) (F.map π₁) (F.map π₂) :=
    F.preserves_pullback hpbC
  have hTD : IsTerminal D (F.obj T) := F.preserves_terminal hT
  intro Z u v
  exact (isPullback_of_terminal_prod hTD (F.map bX) (F.map bY) (F.map π₁) (F.map π₂)).mpr hpbD
    (Z := Z) u v

end LogicalFunctor

/-- Bi-initiality of `P` among elementary toposes with NNO `(E, hE)` at arbitrary universe
levels `u, v`: there exists a logical functor `P → E`, and between any two logical functors
there exists a unique natural isomorphism (`Log(P, E) ≃ 1`). -/
def IsBiInitial.{u, v, uP, vP} (P : Category.{uP, vP}) : Prop :=
  ∀ (E : Category.{u, v}) (_ : ToposWithNNO E),
    Nonempty (LogicalFunctor P E) ∧
    ∀ F G : LogicalFunctor P E,
      ∃ α : NatIso F.toFunctor G.toFunctor,
        ∀ β : NatIso F.toFunctor G.toFunctor, β = α

end Protop.FreeTopos
