import Protop.FreeTopos.Category

set_option relaxedAutoImplicit false

/-!
Internal higher-order logic, impredicative image factorization, and parameterized
effective quotient descent inside any elementary topos with NNO `(E, hE)`.

All constructions are strictly categorical over `Category.{u, v}` without importing
Protop syntax, `Eff`, `Freyd`, or `AC`. Using pullbacks over `top` as canonical
products (`prod X Y := pb (bang X) (bang Y)`) ensures definitional alignment with
Protop's syntactic product encoding `rawProd`.
-/

namespace Protop.FreeTopos

-- ============================================================
-- 1. Standardized chosen topos with pullback-based products
-- ============================================================

/-- Chosen categorical witnesses over `E`, with binary products defined directly
as pullbacks over the chosen terminal object `top`. -/
structure StdTopos (E : Category.{u, v}) : Type (max u v) where
  top : E.Obj
  top_isTerminal : IsTerminal E top
  bang : (X : E.Obj) → E.Hom X top
  bang_unique : ∀ {X : E.Obj} (f : E.Hom X top), f = bang X
  pb : {X Y S : E.Obj} → E.Hom X S → E.Hom Y S → E.Obj
  pbFst : {X Y S : E.Obj} → (f : E.Hom X S) → (g : E.Hom Y S) → E.Hom (pb f g) X
  pbSnd : {X Y S : E.Obj} → (f : E.Hom X S) → (g : E.Hom Y S) → E.Hom (pb f g) Y
  pb_isPullback : {X Y S : E.Obj} → (f : E.Hom X S) → (g : E.Hom Y S) →
    IsPullback f g (pbFst f g) (pbSnd f g)
  exp : E.Obj → E.Obj → E.Obj
  eval : {X Y : E.Obj} → E.Hom (pb (bang (exp Y X)) (bang X)) Y
  exp_isExponential : {X Y : E.Obj} →
    IsExponential (pbFst (bang (exp Y X)) (bang X)) (pbSnd (bang (exp Y X)) (bang X))
      (eval (X := X) (Y := Y))
  omega : E.Obj
  trueMor : E.Hom top omega
  classifier_isClassifier : IsSubobjectClassifier trueMor
  nat : E.Obj
  zero : E.Hom top nat
  suc : E.Hom nat nat
  nno_isNNO : IsNNO zero suc

noncomputable def StdTopos.ofToposWithNNO {E : Category.{u, v}}
    (h : ToposWithNNO E) : StdTopos E :=
  let C := ChosenToposWithNNO.ofToposWithNNO h
  let pbProdIsProd : ∀ {X Y : E.Obj},
      IsProduct (C.pbFst (C.bang X) (C.bang Y)) (C.pbSnd (C.bang X) (C.bang Y)) :=
    fun {X Y} =>
      (isPullback_of_terminal_prod C.top_isTerminal (C.bang X) (C.bang Y)
        (C.pbFst (C.bang X) (C.bang Y)) (C.pbSnd (C.bang X) (C.bang Y))).mpr
        (C.pb_isPullback (C.bang X) (C.bang Y))
  let expData : ∀ {X Y : E.Obj},
      Σ' (ev : E.Hom (C.pb (C.bang (C.exp Y X)) (C.bang X)) Y),
        IsExponential
          (C.pbFst (C.bang (C.exp Y X)) (C.bang X))
          (C.pbSnd (C.bang (C.exp Y X)) (C.bang X))
          ev :=
    fun {X Y} =>
      let hT := isExponential_transport_prod (C.exp_isExponential (X := X) (Y := Y))
        (pbProdIsProd (X := C.exp Y X) (Y := X))
      let e := Classical.choose hT
      have he := Classical.choose_spec hT
      ⟨E.comp C.eval e.hom, he.2.2⟩
  { top := C.top
    top_isTerminal := C.top_isTerminal
    bang := C.bang
    bang_unique := fun {X} f => C.bang_unique (X := X) f
    pb := C.pb
    pbFst := C.pbFst
    pbSnd := C.pbSnd
    pb_isPullback := C.pb_isPullback
    exp := C.exp
    eval := fun {X Y} => (expData (X := X) (Y := Y)).1
    exp_isExponential := fun {X Y} => (expData (X := X) (Y := Y)).2
    omega := C.omega
    trueMor := C.trueMor
    classifier_isClassifier := C.classifier_isClassifier
    nat := C.nat
    zero := C.zero
    suc := C.suc
    nno_isNNO := C.nno_isNNO }

namespace StdTopos

variable {E : Category.{u, v}} (T : StdTopos E)

-- ============================================================
-- 2. Pullbacks, products, exponentials, NNO, classifier
-- ============================================================

theorem bang_comp {X Y : E.Obj} (f : E.Hom X Y) :
    E.comp (T.bang Y) f = T.bang X :=
  T.bang_unique _

theorem bang_self : T.bang T.top = E.id T.top :=
  (T.bang_unique (E.id T.top)).symm

theorem pb_comm {X Y S : E.Obj} (f : E.Hom X S) (g : E.Hom Y S) :
    E.comp f (T.pbFst f g) = E.comp g (T.pbSnd f g) :=
  (T.pb_isPullback f g).1

noncomputable def pbLift {X Y S Z : E.Obj} (f : E.Hom X S) (g : E.Hom Y S)
    (u : E.Hom Z X) (v : E.Hom Z Y) (hEq : E.comp f u = E.comp g v) :
    E.Hom Z (T.pb f g) :=
  Classical.choose ((T.pb_isPullback f g).2 u v hEq)

theorem pbLift_fst {X Y S Z : E.Obj} (f : E.Hom X S) (g : E.Hom Y S)
    (u : E.Hom Z X) (v : E.Hom Z Y) (hEq : E.comp f u = E.comp g v) :
    E.comp (T.pbFst f g) (T.pbLift f g u v hEq) = u :=
  (Classical.choose_spec ((T.pb_isPullback f g).2 u v hEq)).1.1

theorem pbLift_snd {X Y S Z : E.Obj} (f : E.Hom X S) (g : E.Hom Y S)
    (u : E.Hom Z X) (v : E.Hom Z Y) (hEq : E.comp f u = E.comp g v) :
    E.comp (T.pbSnd f g) (T.pbLift f g u v hEq) = v :=
  (Classical.choose_spec ((T.pb_isPullback f g).2 u v hEq)).1.2

theorem pbLift_unique {X Y S Z : E.Obj} (f : E.Hom X S) (g : E.Hom Y S)
    {a b : E.Hom Z (T.pb f g)}
    (h1 : E.comp (T.pbFst f g) a = E.comp (T.pbFst f g) b)
    (h2 : E.comp (T.pbSnd f g) a = E.comp (T.pbSnd f g) b) :
    a = b := by
  have hEq : E.comp f (E.comp (T.pbFst f g) b) = E.comp g (E.comp (T.pbSnd f g) b) := by
    rw [← E.assoc, T.pb_comm, E.assoc]
  rcases (T.pb_isPullback f g).2 (E.comp (T.pbFst f g) b) (E.comp (T.pbSnd f g) b) hEq with
    ⟨_, _, huniq⟩
  exact (huniq a h1 h2).trans (huniq b rfl rfl).symm

@[reducible] def prod (X Y : E.Obj) : E.Obj :=
  T.pb (T.bang X) (T.bang Y)

@[reducible] def fst {X Y : E.Obj} : E.Hom (T.prod X Y) X :=
  T.pbFst (T.bang X) (T.bang Y)

@[reducible] def snd {X Y : E.Obj} : E.Hom (T.prod X Y) Y :=
  T.pbSnd (T.bang X) (T.bang Y)

theorem prod_isProduct (X Y : E.Obj) :
    IsProduct (T.fst (X := X) (Y := Y)) (T.snd (X := X) (Y := Y)) := by
  intro Z u v
  exact (isPullback_of_terminal_prod T.top_isTerminal (T.bang X) (T.bang Y)
    (T.fst (X := X) (Y := Y)) (T.snd (X := X) (Y := Y))).mpr
    (T.pb_isPullback (T.bang X) (T.bang Y)) (Z := Z) u v

noncomputable def pair {Z X Y : E.Obj} (u : E.Hom Z X) (v : E.Hom Z Y) :
    E.Hom Z (T.prod X Y) :=
  T.pbLift (T.bang X) (T.bang Y) u v
    ((T.bang_unique (E.comp (T.bang X) u)).trans (T.bang_unique (E.comp (T.bang Y) v)).symm)

@[simp] theorem pair_fst {Z X Y : E.Obj} (u : E.Hom Z X) (v : E.Hom Z Y) :
    E.comp T.fst (T.pair u v) = u :=
  T.pbLift_fst _ _ u v _

@[simp] theorem pair_snd {Z X Y : E.Obj} (u : E.Hom Z X) (v : E.Hom Z Y) :
    E.comp T.snd (T.pair u v) = v :=
  T.pbLift_snd _ _ u v _

theorem pair_unique {Z X Y : E.Obj} {a b : E.Hom Z (T.prod X Y)}
    (h1 : E.comp T.fst a = E.comp T.fst b)
    (h2 : E.comp T.snd a = E.comp T.snd b) : a = b :=
  T.pbLift_unique (T.bang X) (T.bang Y) h1 h2

theorem pair_eta {X Y : E.Obj} : T.pair (T.fst (X := X) (Y := Y)) T.snd = E.id (T.prod X Y) :=
  T.pair_unique (by simp) (by simp)

theorem pair_comp {W Z X Y : E.Obj} (u : E.Hom Z X) (v : E.Hom Z Y) (h : E.Hom W Z) :
    E.comp (T.pair u v) h = T.pair (E.comp u h) (E.comp v h) :=
  T.pair_unique
    (by rw [← E.assoc, T.pair_fst, T.pair_fst])
    (by rw [← E.assoc, T.pair_snd, T.pair_snd])

noncomputable def prodMap {X₁ X₂ Y₁ Y₂ : E.Obj} (u : E.Hom X₁ Y₁) (v : E.Hom X₂ Y₂) :
    E.Hom (T.prod X₁ X₂) (T.prod Y₁ Y₂) :=
  T.pair (E.comp u T.fst) (E.comp v T.snd)

@[simp] theorem prodMap_fst {X₁ X₂ Y₁ Y₂ : E.Obj} (u : E.Hom X₁ Y₁) (v : E.Hom X₂ Y₂) :
    E.comp T.fst (T.prodMap u v) = E.comp u T.fst :=
  T.pair_fst _ _

@[simp] theorem prodMap_snd {X₁ X₂ Y₁ Y₂ : E.Obj} (u : E.Hom X₁ Y₁) (v : E.Hom X₂ Y₂) :
    E.comp T.snd (T.prodMap u v) = E.comp v T.snd :=
  T.pair_snd _ _

theorem prodMap_pair {Z X₁ X₂ Y₁ Y₂ : E.Obj}
    (u : E.Hom X₁ Y₁) (v : E.Hom X₂ Y₂) (a : E.Hom Z X₁) (b : E.Hom Z X₂) :
    E.comp (T.prodMap u v) (T.pair a b) = T.pair (E.comp u a) (E.comp v b) := by
  rw [prodMap, T.pair_comp, E.assoc, T.pair_fst, E.assoc, T.pair_snd]

theorem prodMap_id {X Y : E.Obj} :
    T.prodMap (E.id X) (E.id Y) = E.id (T.prod X Y) :=
  T.pair_unique (by simp) (by simp)

theorem prodMap_comp {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : E.Obj}
    (u₁ : E.Hom Y₁ Z₁) (u₂ : E.Hom X₁ Y₁) (v₁ : E.Hom Y₂ Z₂) (v₂ : E.Hom X₂ Y₂) :
    T.prodMap (E.comp u₁ u₂) (E.comp v₁ v₂) =
      E.comp (T.prodMap u₁ v₁) (T.prodMap u₂ v₂) := by
  apply T.pair_unique
  · calc
      E.comp T.fst (T.prodMap (E.comp u₁ u₂) (E.comp v₁ v₂))
        = E.comp (E.comp u₁ u₂) T.fst := T.prodMap_fst _ _
      _ = E.comp u₁ (E.comp u₂ T.fst) := E.assoc _ _ _
      _ = E.comp u₁ (E.comp T.fst (T.prodMap u₂ v₂)) := by rw [T.prodMap_fst]
      _ = E.comp (E.comp u₁ T.fst) (T.prodMap u₂ v₂) := (E.assoc _ _ _).symm
      _ = E.comp (E.comp T.fst (T.prodMap u₁ v₁)) (T.prodMap u₂ v₂) := by rw [T.prodMap_fst]
      _ = E.comp T.fst (E.comp (T.prodMap u₁ v₁) (T.prodMap u₂ v₂)) := E.assoc _ _ _
  · calc
      E.comp T.snd (T.prodMap (E.comp u₁ u₂) (E.comp v₁ v₂))
        = E.comp (E.comp v₁ v₂) T.snd := T.prodMap_snd _ _
      _ = E.comp v₁ (E.comp v₂ T.snd) := E.assoc _ _ _
      _ = E.comp v₁ (E.comp T.snd (T.prodMap u₂ v₂)) := by rw [T.prodMap_snd]
      _ = E.comp (E.comp v₁ T.snd) (T.prodMap u₂ v₂) := (E.assoc _ _ _).symm
      _ = E.comp (E.comp T.snd (T.prodMap u₁ v₁)) (T.prodMap u₂ v₂) := by rw [T.prodMap_snd]
      _ = E.comp T.snd (E.comp (T.prodMap u₁ v₁) (T.prodMap u₂ v₂)) := E.assoc _ _ _

noncomputable def diag (X : E.Obj) : E.Hom X (T.prod X X) :=
  T.pair (E.id X) (E.id X)

theorem diag_comp {Z X : E.Obj} (f : E.Hom Z X) :
    E.comp (T.diag X) f = T.pair f f := by
  rw [diag, T.pair_comp, E.id_comp]

theorem diag_isMono (X : E.Obj) : IsMono (T.diag X) := by
  apply isMono_of_comp (g := T.fst)
  rw [diag, T.pair_fst]
  exact isMono_id X

noncomputable def curry {Z X Y : E.Obj} (f : E.Hom (T.prod Z X) Y) :
    E.Hom Z (T.exp Y X) :=
  Classical.choose
    ((T.exp_isExponential (X := X) (Y := Y)).2 T.fst T.snd (T.prod_isProduct Z X) f)

theorem curry_eval {Z X Y : E.Obj} (f : E.Hom (T.prod Z X) Y) :
    E.comp (T.eval (X := X) (Y := Y)) (T.prodMap (T.curry f) (E.id X)) = f := by
  have hSpec := Classical.choose_spec
    ((T.exp_isExponential (X := X) (Y := Y)).2 T.fst T.snd (T.prod_isProduct Z X) f)
  rcases hSpec.1 with ⟨gId, h1, h2, hEv⟩
  have hEq : gId = T.prodMap (T.curry f) (E.id X) :=
    T.pair_unique
      (by rw [h1, T.prodMap_fst]; rfl)
      (by rw [h2, T.prodMap_snd, E.id_comp])
  rw [← hEq]
  exact hEv

theorem curry_unique {Z X Y : E.Obj} {f : E.Hom (T.prod Z X) Y} {g : E.Hom Z (T.exp Y X)}
    (h : E.comp (T.eval (X := X) (Y := Y)) (T.prodMap g (E.id X)) = f) :
    g = T.curry f := by
  have hSpec := Classical.choose_spec
    ((T.exp_isExponential (X := X) (Y := Y)).2 T.fst T.snd (T.prod_isProduct Z X) f)
  exact hSpec.2 g (T.prodMap g (E.id X)) (by simp) (by simp) h

theorem curry_inj {Z X Y : E.Obj} {f g : E.Hom (T.prod Z X) Y}
    (h : T.curry f = T.curry g) : f = g := by
  rw [← T.curry_eval f, ← T.curry_eval g, h]

theorem curry_comp {W Z X Y : E.Obj} (f : E.Hom (T.prod Z X) Y) (σ : E.Hom W Z) :
    E.comp (T.curry f) σ = T.curry (E.comp f (T.prodMap σ (E.id X))) := by
  apply T.curry_unique
  calc
    E.comp T.eval (T.prodMap (E.comp (T.curry f) σ) (E.id X))
      = E.comp T.eval (T.prodMap (E.comp (T.curry f) σ) (E.comp (E.id X) (E.id X))) := by
        rw [E.id_comp]
    _ = E.comp (E.comp T.eval (T.prodMap (T.curry f) (E.id X))) (T.prodMap σ (E.id X)) := by
        rw [T.prodMap_comp, E.assoc]
    _ = E.comp f (T.prodMap σ (E.id X)) := by rw [T.curry_eval]

noncomputable def natRec {X : E.Obj} (z : E.Hom T.top X) (s : E.Hom X X) :
    E.Hom T.nat X :=
  Classical.choose (T.nno_isNNO.2 z s)

theorem natRec_zero {X : E.Obj} (z : E.Hom T.top X) (s : E.Hom X X) :
    E.comp (T.natRec z s) T.zero = z :=
  (Classical.choose_spec (T.nno_isNNO.2 z s)).1.1

theorem natRec_suc {X : E.Obj} (z : E.Hom T.top X) (s : E.Hom X X) :
    E.comp (T.natRec z s) T.suc = E.comp s (T.natRec z s) :=
  (Classical.choose_spec (T.nno_isNNO.2 z s)).1.2

theorem natRec_unique {X : E.Obj} (z : E.Hom T.top X) (s : E.Hom X X) (f : E.Hom T.nat X)
    (hz : E.comp f T.zero = z) (hs : E.comp f T.suc = E.comp s f) :
    f = T.natRec z s :=
  (Classical.choose_spec (T.nno_isNNO.2 z s)).2 f hz hs

noncomputable def chi {X Y : E.Obj} (m : E.Hom X Y) (hm : IsMono m) :
    E.Hom Y T.omega :=
  Classical.choose (T.classifier_isClassifier.2 m hm)

theorem chi_isPullback {X Y : E.Obj} (m : E.Hom X Y) (hm : IsMono m) :
    IsPullback (T.chi m hm) T.trueMor m (T.bang X) := by
  have hSpec := Classical.choose_spec (T.classifier_isClassifier.2 m hm)
  rcases hSpec.1 with ⟨b, hpb⟩
  have hb : b = T.bang X := T.bang_unique b
  rwa [← hb]

theorem chi_comm {X Y : E.Obj} (m : E.Hom X Y) (hm : IsMono m) :
    E.comp (T.chi m hm) m = E.comp T.trueMor (T.bang X) :=
  (T.chi_isPullback m hm).1

theorem chi_unique {X Y : E.Obj} (m : E.Hom X Y) (hm : IsMono m)
    (χ' : E.Hom Y T.omega) (b' : E.Hom X T.top)
    (hpb : IsPullback χ' T.trueMor m b') :
    χ' = T.chi m hm :=
  (Classical.choose_spec (T.classifier_isClassifier.2 m hm)).2 χ' b' hpb

noncomputable def omegaLift {X Y : E.Obj} (m : E.Hom X Y) (hm : IsMono m) :
    E.Hom (T.pb (T.chi m hm) T.trueMor) X :=
  Classical.choose
    ((T.chi_isPullback m hm).2
      (T.pbFst (T.chi m hm) T.trueMor) (T.pbSnd (T.chi m hm) T.trueMor)
      (T.pb_comm (T.chi m hm) T.trueMor))

theorem omegaLift_factor {X Y : E.Obj} (m : E.Hom X Y) (hm : IsMono m) :
    E.comp m (T.omegaLift m hm) = T.pbFst (T.chi m hm) T.trueMor :=
  (Classical.choose_spec
    ((T.chi_isPullback m hm).2
      (T.pbFst (T.chi m hm) T.trueMor) (T.pbSnd (T.chi m hm) T.trueMor)
      (T.pb_comm (T.chi m hm) T.trueMor))).1.1

theorem pbFst_true_isMono {Y : E.Obj} (f : E.Hom Y T.omega) :
    IsMono (T.pbFst f T.trueMor) :=
  isPullback_mono_left (T.pb_isPullback f T.trueMor)
    (isMono_of_terminal_dom T.top_isTerminal T.trueMor)

theorem chi_eq_of_mutual_factor {Y : E.Obj} {f g : E.Hom Y T.omega}
    (u : E.Hom (T.pb f T.trueMor) (T.pb g T.trueMor))
    (v : E.Hom (T.pb g T.trueMor) (T.pb f T.trueMor))
    (hu : E.comp (T.pbFst g T.trueMor) u = T.pbFst f T.trueMor)
    (hv : E.comp (T.pbFst f T.trueMor) v = T.pbFst g T.trueMor) :
    f = g := by
  have hmF : IsMono (T.pbFst f T.trueMor) := T.pbFst_true_isMono f
  have hmG : IsMono (T.pbFst g T.trueMor) := T.pbFst_true_isMono g
  have hvu : E.comp v u = E.id (T.pb f T.trueMor) := by
    apply hmF
    rw [← E.assoc, hv, hu, E.comp_id]
  have huv : E.comp u v = E.id (T.pb g T.trueMor) := by
    apply hmG
    rw [← E.assoc, hu, hv, E.comp_id]
  let e : Iso (C := E) (T.pb f T.trueMor) (T.pb g T.trueMor) := ⟨u, v, hvu, huv⟩
  have hPbRaw : IsPullback f T.trueMor
      (E.comp (T.pbFst f T.trueMor) e.inv) (E.comp (T.pbSnd f T.trueMor) e.inv) :=
    isPullback_of_iso (T.pb_isPullback f T.trueMor) e
  have hSnd : E.comp (T.pbSnd f T.trueMor) e.inv = T.pbSnd g T.trueMor :=
    (T.bang_unique _).trans (T.bang_unique _).symm
  have hPbF : IsPullback f T.trueMor (T.pbFst g T.trueMor) (T.pbSnd g T.trueMor) := by
    simpa [e, hv, hSnd] using hPbRaw
  have hfChi : f = T.chi (T.pbFst g T.trueMor) hmG :=
    T.chi_unique (T.pbFst g T.trueMor) hmG f (T.pbSnd g T.trueMor) hPbF
  have hgChi : g = T.chi (T.pbFst g T.trueMor) hmG :=
    T.chi_unique (T.pbFst g T.trueMor) hmG g (T.pbSnd g T.trueMor) (T.pb_isPullback g T.trueMor)
  exact hfChi.trans hgChi.symm

-- ============================================================
-- 3. Internal logic in `StdTopos E`
-- ============================================================

def Holds {Γ : E.Obj} (φ : E.Hom Γ T.omega) : Prop :=
  φ = E.comp T.trueMor (T.bang Γ)

theorem holds_comp {Δ Γ : E.Obj} {φ : E.Hom Γ T.omega} (σ : E.Hom Δ Γ)
    (h : T.Holds φ) : T.Holds (E.comp φ σ) := by
  unfold Holds at h ⊢
  rw [h, E.assoc, T.bang_comp]

def Entails {Γ : E.Obj} (φ ψ : E.Hom Γ T.omega) : Prop :=
  ∀ {Δ : E.Obj} (σ : E.Hom Δ Γ), T.Holds (E.comp φ σ) → T.Holds (E.comp ψ σ)

theorem entails_antisym {Γ : E.Obj} {φ ψ : E.Hom Γ T.omega}
    (h1 : T.Entails φ ψ) (h2 : T.Entails ψ φ) : φ = ψ := by
  have hφ : T.Holds (E.comp φ (T.pbFst φ T.trueMor)) := by
    change E.comp φ (T.pbFst φ T.trueMor) = E.comp T.trueMor (T.bang (T.pb φ T.trueMor))
    rw [T.pb_comm, (T.bang_unique (T.pbSnd φ T.trueMor)).symm]
  have hψ : T.Holds (E.comp ψ (T.pbFst ψ T.trueMor)) := by
    change E.comp ψ (T.pbFst ψ T.trueMor) = E.comp T.trueMor (T.bang (T.pb ψ T.trueMor))
    rw [T.pb_comm, (T.bang_unique (T.pbSnd ψ T.trueMor)).symm]
  have h1' : E.comp ψ (T.pbFst φ T.trueMor) = E.comp T.trueMor (T.bang (T.pb φ T.trueMor)) :=
    h1 (T.pbFst φ T.trueMor) hφ
  have h2' : E.comp φ (T.pbFst ψ T.trueMor) = E.comp T.trueMor (T.bang (T.pb ψ T.trueMor)) :=
    h2 (T.pbFst ψ T.trueMor) hψ
  let u := T.pbLift ψ T.trueMor (T.pbFst φ T.trueMor) (T.bang _) h1'
  let v := T.pbLift φ T.trueMor (T.pbFst ψ T.trueMor) (T.bang _) h2'
  exact T.chi_eq_of_mutual_factor u v
    (T.pbLift_fst ψ T.trueMor _ _ h1') (T.pbLift_fst φ T.trueMor _ _ h2')

noncomputable def eqOp (X : E.Obj) : E.Hom (T.prod X X) T.omega :=
  T.chi (T.diag X) (T.diag_isMono X)

theorem eq_holds_iff {Γ X : E.Obj} (t u : E.Hom Γ X) :
    T.Holds (E.comp (T.eqOp X) (T.pair t u)) ↔ t = u := by
  constructor
  · intro h
    unfold Holds at h
    rcases (T.chi_isPullback (T.diag X) (T.diag_isMono X)).2
        (T.pair t u) (T.bang Γ) h with ⟨w, ⟨hw1, _⟩, _⟩
    have ht : E.comp (E.id X) w = t := by
      calc
        E.comp (E.id X) w = E.comp (E.comp T.fst (T.diag X)) w := by
          rw [diag, T.pair_fst]
        _ = E.comp T.fst (E.comp (T.diag X) w) := E.assoc _ _ _
        _ = t := by rw [hw1, T.pair_fst]
    have hu : E.comp (E.id X) w = u := by
      calc
        E.comp (E.id X) w = E.comp (E.comp T.snd (T.diag X)) w := by
          rw [diag, T.pair_snd]
        _ = E.comp T.snd (E.comp (T.diag X) w) := E.assoc _ _ _
        _ = u := by rw [hw1, T.pair_snd]
    exact (E.id_comp w ▸ ht).symm.trans (E.id_comp w ▸ hu)
  · intro h
    subst h
    unfold Holds
    rw [← T.diag_comp t, ← E.assoc, eqOp, T.chi_comm, E.assoc, T.bang_comp]

theorem diag_elim {Γ X : E.Obj} (t u : E.Hom Γ X)
    (h : T.Holds (E.comp (T.eqOp X) (T.pair t u))) : t = u :=
  (T.eq_holds_iff t u).mp h

noncomputable def truePair : E.Hom T.top (T.prod T.omega T.omega) :=
  T.pair T.trueMor T.trueMor

theorem truePair_isMono : IsMono T.truePair :=
  isMono_of_terminal_dom T.top_isTerminal T.truePair

noncomputable def andOp : E.Hom (T.prod T.omega T.omega) T.omega :=
  T.chi T.truePair T.truePair_isMono

theorem and_holds_iff {Γ : E.Obj} (φ ψ : E.Hom Γ T.omega) :
    T.Holds (E.comp T.andOp (T.pair φ ψ)) ↔ T.Holds φ ∧ T.Holds ψ := by
  constructor
  · intro h
    unfold Holds at h
    rcases (T.chi_isPullback T.truePair T.truePair_isMono).2
        (T.pair φ ψ) (T.bang Γ) h with ⟨w, ⟨hw1, _⟩, _⟩
    have hw : w = T.bang Γ := T.bang_unique w
    subst hw
    constructor
    · unfold Holds
      calc
        φ = E.comp T.fst (T.pair φ ψ) := (T.pair_fst _ _).symm
        _ = E.comp T.fst (E.comp T.truePair (T.bang Γ)) := by rw [hw1]
        _ = E.comp (E.comp T.fst T.truePair) (T.bang Γ) := (E.assoc _ _ _).symm
        _ = E.comp T.trueMor (T.bang Γ) := by rw [truePair, T.pair_fst]
    · unfold Holds
      calc
        ψ = E.comp T.snd (T.pair φ ψ) := (T.pair_snd _ _).symm
        _ = E.comp T.snd (E.comp T.truePair (T.bang Γ)) := by rw [hw1]
        _ = E.comp (E.comp T.snd T.truePair) (T.bang Γ) := (E.assoc _ _ _).symm
        _ = E.comp T.trueMor (T.bang Γ) := by rw [truePair, T.pair_snd]
  · rintro ⟨hφ, hψ⟩
    unfold Holds at hφ hψ ⊢
    have hEq : T.pair φ ψ = E.comp T.truePair (T.bang Γ) := by
      calc
        T.pair φ ψ = T.pair (E.comp T.trueMor (T.bang Γ)) (E.comp T.trueMor (T.bang Γ)) := by
          rw [hφ, hψ]
        _ = E.comp T.truePair (T.bang Γ) := by
          rw [truePair, T.pair_comp]
    rw [hEq, ← E.assoc, andOp, T.chi_comm, E.assoc, T.bang_comp]

noncomputable def impOp : E.Hom (T.prod T.omega T.omega) T.omega :=
  E.comp (T.eqOp T.omega) (T.pair T.andOp T.fst)

theorem imp_holds_iff {Γ : E.Obj} (φ ψ : E.Hom Γ T.omega) :
    T.Holds (E.comp T.impOp (T.pair φ ψ)) ↔ T.Entails φ ψ := by
  have hPair : E.comp T.impOp (T.pair φ ψ) =
      E.comp (T.eqOp T.omega) (T.pair (E.comp T.andOp (T.pair φ ψ)) φ) := by
    rw [impOp, E.assoc, T.pair_comp, T.pair_fst]
  rw [hPair, T.eq_holds_iff]
  constructor
  · intro hAnd Δ σ hφσ
    have hEq : E.comp (E.comp T.andOp (T.pair φ ψ)) σ = E.comp φ σ := by rw [hAnd]
    rw [E.assoc, T.pair_comp] at hEq
    have hH : T.Holds (E.comp T.andOp (T.pair (E.comp φ σ) (E.comp ψ σ))) := by
      rw [hEq]
      exact hφσ
    exact ((T.and_holds_iff (E.comp φ σ) (E.comp ψ σ)).mp hH).2
  · intro hEnt
    apply T.entails_antisym
    · intro Δ σ hH
      rw [E.assoc, T.pair_comp] at hH
      exact ((T.and_holds_iff (E.comp φ σ) (E.comp ψ σ)).mp hH).1
    · intro Δ σ hφσ
      rw [E.assoc, T.pair_comp]
      exact (T.and_holds_iff (E.comp φ σ) (E.comp ψ σ)).mpr ⟨hφσ, hEnt σ hφσ⟩

noncomputable def allTrue (X : E.Obj) : E.Hom T.top (T.exp T.omega X) :=
  T.curry (E.comp T.trueMor (T.bang (T.prod T.top X)))

noncomputable def allOp (X : E.Obj) : E.Hom (T.exp T.omega X) T.omega :=
  E.comp (T.eqOp (T.exp T.omega X))
    (T.pair (E.id (T.exp T.omega X))
      (E.comp (T.allTrue X) (T.bang (T.exp T.omega X))))

theorem all_comp_holds_iff {Δ Γ X : E.Obj}
    (φ : E.Hom (T.prod Γ X) T.omega) (σ : E.Hom Δ Γ) :
    T.Holds (E.comp (E.comp (T.allOp X) (T.curry φ)) σ) ↔
      ∀ {Δ' : E.Obj} (τ : E.Hom Δ' Δ) (x : E.Hom Δ' X),
        T.Holds (E.comp φ (T.pair (E.comp σ τ) x)) := by
  have hEqExpr : E.comp (E.comp (T.allOp X) (T.curry φ)) σ =
      E.comp (T.eqOp (T.exp T.omega X))
        (T.pair (E.comp (T.curry φ) σ) (E.comp (T.allTrue X) (T.bang Δ))) := by
    calc
      E.comp (E.comp (T.allOp X) (T.curry φ)) σ
        = E.comp (T.allOp X) (E.comp (T.curry φ) σ) := E.assoc _ _ _
      _ = E.comp (T.eqOp (T.exp T.omega X))
            (E.comp
              (T.pair (E.id (T.exp T.omega X)) (E.comp (T.allTrue X) (T.bang (T.exp T.omega X))))
              (E.comp (T.curry φ) σ)) := by
          rw [allOp, E.assoc (T.eqOp _)]
      _ = E.comp (T.eqOp (T.exp T.omega X))
            (T.pair (E.comp (T.curry φ) σ) (E.comp (T.allTrue X) (T.bang Δ))) := by
          rw [T.pair_comp, E.id_comp, E.assoc, T.bang_comp]
  rw [hEqExpr, T.eq_holds_iff]
  have hAllBang : E.comp (T.allTrue X) (T.bang Δ) =
      T.curry (E.comp T.trueMor (T.bang (T.prod Δ X))) := by
    rw [allTrue, T.curry_comp, E.assoc, T.bang_comp]
  rw [T.curry_comp, hAllBang]
  constructor
  · intro hEq Δ' τ x
    have hBody : E.comp φ (T.prodMap σ (E.id X)) =
        E.comp T.trueMor (T.bang (T.prod Δ X)) := T.curry_inj hEq
    have hPairEq : T.pair (E.comp σ τ) x = E.comp (T.prodMap σ (E.id X)) (T.pair τ x) := by
      rw [T.prodMap_pair, E.id_comp]
    rw [hPairEq, ← E.assoc, hBody, E.assoc, T.bang_comp]
    rfl
  · intro hAll
    apply congrArg T.curry
    have hBase := hAll (T.fst (X := Δ) (Y := X)) (T.snd (X := Δ) (Y := X))
    have hProdEq : T.pair (E.comp σ (T.fst (X := Δ) (Y := X))) T.snd =
        T.prodMap σ (E.id X) :=
      T.pair_unique (by simp) (by simp)
    rw [hProdEq] at hBase
    exact hBase

-- ============================================================
-- 4. Impredicative image factorization in `StdTopos E`
-- ============================================================

noncomputable def imInner {A B : E.Obj} (p : E.Hom A B) :
    E.Hom (T.prod (T.prod B T.omega) A) T.omega :=
  E.comp T.impOp
    (T.pair
      (E.comp (T.eqOp B) (T.pair (E.comp p T.snd) (E.comp T.fst T.fst)))
      (E.comp T.snd T.fst))

noncomputable def imOuter {A B : E.Obj} (p : E.Hom A B) :
    E.Hom (T.prod B T.omega) T.omega :=
  E.comp T.impOp (T.pair (E.comp (T.allOp A) (T.curry (T.imInner p))) T.snd)

/-- Impredicative image predicate `im p : B → Ω`:
`∀ (r : Ω), (∀ (a : A), p(a) = b ⇒ r) ⇒ r`. -/
noncomputable def im {A B : E.Obj} (p : E.Hom A B) : E.Hom B T.omega :=
  E.comp (T.allOp T.omega) (T.curry (T.imOuter p))

private theorem imInner_pair_holds_iff {Γ A B : E.Obj} (p : E.Hom A B)
    (b : E.Hom Γ B) (r : E.Hom Γ T.omega) (a : E.Hom Γ A) :
    T.Holds (E.comp (T.imInner p) (T.pair (T.pair b r) a)) ↔
      ∀ {Δ : E.Obj} (ρ : E.Hom Δ Γ),
        E.comp p (E.comp a ρ) = E.comp b ρ → T.Holds (E.comp r ρ) := by
  have hArg1 : E.comp (E.comp (T.eqOp B) (T.pair (E.comp p T.snd) (E.comp T.fst T.fst)))
      (T.pair (T.pair b r) a) = E.comp (T.eqOp B) (T.pair (E.comp p a) b) := by
    rw [E.assoc, T.pair_comp, E.assoc, T.pair_snd, E.assoc, T.pair_fst, T.pair_fst]
  have hArg2 : E.comp (E.comp (T.snd (X := B) (Y := T.omega)) T.fst)
      (T.pair (T.pair b r) a) = r := by
    rw [E.assoc, T.pair_fst, T.pair_snd]
  have hPair : E.comp (T.imInner p) (T.pair (T.pair b r) a) =
      E.comp T.impOp (T.pair (E.comp (T.eqOp B) (T.pair (E.comp p a) b)) r) := by
    rw [imInner, E.assoc, T.pair_comp, hArg1, hArg2]
  rw [hPair, T.imp_holds_iff]
  constructor
  · intro hEnt Δ ρ hEq
    apply hEnt ρ
    rw [E.assoc, T.pair_comp, T.eq_holds_iff, E.assoc p a ρ]
    exact hEq
  · intro hImp Δ ρ hEqHolds
    rw [E.assoc, T.pair_comp, T.eq_holds_iff, E.assoc p a ρ] at hEqHolds
    exact hImp ρ hEqHolds

private theorem imOuter_pair_holds_iff {Γ A B : E.Obj} (p : E.Hom A B)
    (b : E.Hom Γ B) (r : E.Hom Γ T.omega) :
    T.Holds (E.comp (T.imOuter p) (T.pair b r)) ↔
      ∀ {Δ : E.Obj} (σ : E.Hom Δ Γ),
        (∀ {Δ' : E.Obj} (ρ : E.Hom Δ' Δ) (a : E.Hom Δ' A),
          E.comp p a = E.comp (E.comp b σ) ρ → T.Holds (E.comp r (E.comp σ ρ))) →
        T.Holds (E.comp r σ) := by
  have hPair : E.comp (T.imOuter p) (T.pair b r) =
      E.comp T.impOp (T.pair (E.comp (E.comp (T.allOp A) (T.curry (T.imInner p))) (T.pair b r)) r) := by
    rw [imOuter, E.assoc, T.pair_comp, T.pair_snd]
  rw [hPair, T.imp_holds_iff]
  constructor
  · intro hEnt Δ σ hHyp
    apply hEnt σ
    rw [E.assoc, T.pair_comp]
    refine (T.all_comp_holds_iff (T.imInner p) (T.pair (E.comp b σ) (E.comp r σ))).mpr ?_
    intro Δ' ρ a
    rw [T.pair_comp]
    refine (T.imInner_pair_holds_iff p (E.comp (E.comp b σ) ρ) (E.comp (E.comp r σ) ρ) a).mpr ?_
    intro Δ'' δ hEq
    have hEq' : E.comp p (E.comp a δ) = E.comp (E.comp b σ) (E.comp ρ δ) := by
      rw [hEq, E.assoc]
    rw [E.assoc, E.assoc]
    exact hHyp (E.comp ρ δ) (E.comp a δ) hEq'
  · intro hUniv Δ σ hAll
    apply hUniv σ
    intro Δ' ρ a hEq
    rw [E.assoc, T.pair_comp] at hAll
    have hInst :=
      (T.all_comp_holds_iff (T.imInner p) (T.pair (E.comp b σ) (E.comp r σ))).mp hAll ρ a
    rw [T.pair_comp] at hInst
    have hImp :=
      (T.imInner_pair_holds_iff p (E.comp (E.comp b σ) ρ) (E.comp (E.comp r σ) ρ) a).mp hInst
        (E.id Δ')
    rw [E.comp_id, E.comp_id, E.comp_id] at hImp
    simpa [E.assoc] using hImp (by simpa [E.assoc] using hEq)

theorem im_holds_iff {Γ A B : E.Obj} (p : E.Hom A B) (b : E.Hom Γ B) :
    T.Holds (E.comp (T.im p) b) ↔
      ∀ {Δ : E.Obj} (τ : E.Hom Δ Γ) (r : E.Hom Δ T.omega),
        (∀ {Δ' : E.Obj} (σ : E.Hom Δ' Δ) (a : E.Hom Δ' A),
          E.comp p a = E.comp (E.comp b τ) σ → T.Holds (E.comp r σ)) →
        T.Holds r := by
  change T.Holds (E.comp (E.comp (T.allOp T.omega) (T.curry (T.imOuter p))) b) ↔ _
  rw [T.all_comp_holds_iff]
  constructor
  · intro h Δ τ r hHyp
    have hRes := (T.imOuter_pair_holds_iff p (E.comp b τ) r).mp (h τ r) (E.id Δ)
      fun ρ a hEq => by
        rw [E.id_comp]
        apply hHyp ρ a
        simpa [E.comp_id] using hEq
    simpa [E.comp_id] using hRes
  · intro h Δ τ r
    refine (T.imOuter_pair_holds_iff p (E.comp b τ) r).mpr ?_
    intro Δ' σ hHyp
    apply h (E.comp τ σ) (E.comp r σ)
    intro Δ'' ρ a hEq
    rw [E.assoc]
    apply hHyp ρ a
    simpa [E.assoc] using hEq

theorem im_intro {A B : E.Obj} (p : E.Hom A B) :
    T.Holds (E.comp (T.im p) p) := by
  refine (T.im_holds_iff p p).mpr ?_
  intro Δ τ r hHyp
  have h := hHyp (E.id Δ) (E.comp (E.id A) τ) (by rw [E.id_comp, E.comp_id])
  simpa [E.comp_id] using h

@[reducible] noncomputable def imComp {A B : E.Obj} (p : E.Hom A B) : E.Obj :=
  T.pb (T.im p) T.trueMor

@[reducible] noncomputable def imInc {A B : E.Obj} (p : E.Hom A B) :
    E.Hom (T.imComp p) B :=
  T.pbFst (T.im p) T.trueMor

theorem imInc_isMono {A B : E.Obj} (p : E.Hom A B) : IsMono (T.imInc p) :=
  T.pbFst_true_isMono (T.im p)

theorem imInc_holds {A B : E.Obj} (p : E.Hom A B) :
    T.Holds (E.comp (T.im p) (T.imInc p)) := by
  unfold Holds
  rw [T.pb_comm (T.im p) T.trueMor, T.bang_unique (T.pbSnd (T.im p) T.trueMor)]

noncomputable def imLift {A B : E.Obj} (p : E.Hom A B) :
    E.Hom A (T.imComp p) :=
  T.pbLift (T.im p) T.trueMor p (T.bang A) (T.im_intro p)

theorem imLift_comm {A B : E.Obj} (p : E.Hom A B) :
    E.comp (T.imInc p) (T.imLift p) = p :=
  T.pbLift_fst (T.im p) T.trueMor p (T.bang A) (T.im_intro p)

noncomputable def imParamMap (P : E.Obj) {A B : E.Obj} (p : E.Hom A B) :
    E.Hom (T.prod P A) (T.prod P (T.imComp p)) :=
  T.prodMap (E.id P) (T.imLift p)

theorem im_elim {A B : E.Obj} (p : E.Hom A B) (ψ : E.Hom B T.omega)
    (hψ : T.Holds (E.comp ψ p)) :
    T.Holds (E.comp ψ (T.imInc p)) := by
  refine (T.im_holds_iff p (T.imInc p)).mp (T.imInc_holds p)
    (E.id (T.imComp p)) (E.comp ψ (T.imInc p)) ?_
  intro Δ σ a hEq
  rw [E.comp_id] at hEq
  calc
    E.comp (E.comp ψ (T.imInc p)) σ = E.comp ψ (E.comp (T.imInc p) σ) := E.assoc _ _ _
    _ = E.comp ψ (E.comp p a) := by rw [← hEq]
    _ = E.comp (E.comp ψ p) a := (E.assoc _ _ _).symm
    _ = E.comp (E.comp T.trueMor (T.bang A)) a := by rw [hψ]
    _ = E.comp T.trueMor (T.bang Δ) := by rw [E.assoc, T.bang_comp]

theorem im_elim_param (P : E.Obj) {A B : E.Obj} (p : E.Hom A B)
    (ρ : E.Hom (T.prod P (T.imComp p)) T.omega)
    (hρ : T.Holds (E.comp ρ (T.imParamMap P p))) :
    T.Holds ρ := by
  have hImBase : T.Holds (E.comp (T.im p) (E.comp (T.imInc p) (T.snd (X := P) (Y := T.imComp p)))) := by
    rw [← E.assoc]
    exact T.holds_comp T.snd (T.imInc_holds p)
  refine (T.im_holds_iff p (E.comp (T.imInc p) T.snd)).mp hImBase
    (E.id (T.prod P (T.imComp p))) ρ ?_
  intro Δ σ a hEq
  rw [E.comp_id] at hEq
  have hIncEq : E.comp (T.imInc p) (E.comp (T.imLift p) a) =
      E.comp (T.imInc p) (E.comp T.snd σ) := by
    calc
      E.comp (T.imInc p) (E.comp (T.imLift p) a)
        = E.comp (E.comp (T.imInc p) (T.imLift p)) a := (E.assoc _ _ _).symm
      _ = E.comp p a := by rw [T.imLift_comm]
      _ = E.comp (E.comp (T.imInc p) T.snd) σ := hEq
      _ = E.comp (T.imInc p) (E.comp T.snd σ) := E.assoc _ _ _
  have hLiftEq : E.comp (T.imLift p) a = E.comp T.snd σ :=
    (T.imInc_isMono p) hIncEq
  have hMapEq : E.comp (T.imParamMap P p) (T.pair (E.comp T.fst σ) a) = σ := by
    rw [imParamMap, T.prodMap_pair, E.id_comp, hLiftEq]
    apply T.pair_unique
    · rw [T.pair_fst]
    · rw [T.pair_snd]
  calc
    E.comp ρ σ = E.comp ρ (E.comp (T.imParamMap P p) (T.pair (E.comp T.fst σ) a)) := by
      rw [hMapEq]
    _ = E.comp (E.comp ρ (T.imParamMap P p)) (T.pair (E.comp T.fst σ) a) := (E.assoc _ _ _).symm
    _ = E.comp (E.comp T.trueMor (T.bang (T.prod P A))) (T.pair (E.comp T.fst σ) a) := by
      rw [hρ]
    _ = E.comp T.trueMor (T.bang Δ) := by rw [E.assoc, T.bang_comp]

theorem im_iso_nat {A₁ A₂ B₁ B₂ : E.Obj}
    (eA : Iso (C := E) A₁ A₂) (eB : Iso (C := E) B₁ B₂)
    (p₁ : E.Hom A₁ B₁) (p₂ : E.Hom A₂ B₂)
    (hSq : E.comp eB.hom p₁ = E.comp p₂ eA.hom) :
    T.im p₁ = E.comp (T.im p₂) eB.hom := by
  apply T.entails_antisym
  · intro Γ b h1
    rw [E.assoc]
    refine (T.im_holds_iff p₂ (E.comp eB.hom b)).mpr ?_
    intro Δ τ r hHyp
    refine (T.im_holds_iff p₁ b).mp h1 τ r ?_
    intro Δ' σ a₁ hEq
    apply hHyp σ (E.comp eA.hom a₁)
    calc
      E.comp p₂ (E.comp eA.hom a₁) = E.comp (E.comp p₂ eA.hom) a₁ := (E.assoc _ _ _).symm
      _ = E.comp (E.comp eB.hom p₁) a₁ := by rw [hSq]
      _ = E.comp eB.hom (E.comp p₁ a₁) := E.assoc _ _ _
      _ = E.comp eB.hom (E.comp (E.comp b τ) σ) := by rw [hEq]
      _ = E.comp (E.comp (E.comp eB.hom b) τ) σ := by simp only [E.assoc]
  · intro Γ b h2
    rw [E.assoc] at h2
    refine (T.im_holds_iff p₁ b).mpr ?_
    intro Δ τ r hHyp
    refine (T.im_holds_iff p₂ (E.comp eB.hom b)).mp h2 τ r ?_
    intro Δ' σ a₂ hEq
    apply hHyp σ (E.comp eA.inv a₂)
    calc
      E.comp p₁ (E.comp eA.inv a₂)
        = E.comp (E.id B₁) (E.comp p₁ (E.comp eA.inv a₂)) := (E.id_comp _).symm
      _ = E.comp (E.comp eB.inv eB.hom) (E.comp p₁ (E.comp eA.inv a₂)) := by rw [eB.hom_inv]
      _ = E.comp eB.inv (E.comp (E.comp eB.hom p₁) (E.comp eA.inv a₂)) := by
        rw [E.assoc, E.assoc]
      _ = E.comp eB.inv (E.comp (E.comp p₂ eA.hom) (E.comp eA.inv a₂)) := by rw [hSq]
      _ = E.comp eB.inv (E.comp p₂ (E.comp (E.comp eA.hom eA.inv) a₂)) := by
        rw [E.assoc, ← E.assoc eA.hom eA.inv a₂]
      _ = E.comp eB.inv (E.comp p₂ a₂) := by rw [eA.inv_hom, E.id_comp]
      _ = E.comp eB.inv (E.comp (E.comp (E.comp eB.hom b) τ) σ) := by rw [hEq]
      _ = E.comp (E.comp eB.inv eB.hom) (E.comp (E.comp b τ) σ) := by
        simp only [E.assoc]
      _ = E.comp (E.comp b τ) σ := by rw [eB.hom_inv, E.id_comp]

theorem isEpi_of_im_eq_true {A B : E.Obj} (e : E.Hom A B)
    (he : T.Holds (T.im e)) : IsEpi e := by
  let sec : E.Hom B (T.imComp e) := T.pbLift (T.im e) T.trueMor (E.id B) (T.bang B)
    (by rw [E.comp_id]; exact he)
  have hSec : E.comp (T.imInc e) sec = E.id B :=
    T.pbLift_fst (T.im e) T.trueMor (E.id B) (T.bang B) _
  intro Z u v huv
  have hEqH : T.Holds (E.comp (E.comp (T.eqOp Z) (T.pair u v)) e) := by
    rw [E.assoc, T.pair_comp, T.eq_holds_iff]
    exact huv
  have hInc := T.im_elim e (E.comp (T.eqOp Z) (T.pair u v)) hEqH
  have hSecH := T.holds_comp sec hInc
  rw [E.assoc, hSec, E.comp_id, T.eq_holds_iff] at hSecH
  exact hSecH

-- ============================================================
-- 5. Singleton map and effective quotient descent `imDescParam`
-- ============================================================

noncomputable def sing (Z : E.Obj) : E.Hom Z (T.exp T.omega Z) :=
  T.curry (T.eqOp Z)

theorem sing_isMono (Z : E.Obj) : IsMono (T.sing Z) := by
  intro Γ u v huv
  have hEvalU : E.comp (T.eqOp Z) (T.pair u v) =
      E.comp T.eval (T.pair (E.comp (T.sing Z) u) v) := by
    calc
      E.comp (T.eqOp Z) (T.pair u v)
        = E.comp (E.comp T.eval (T.prodMap (T.sing Z) (E.id Z))) (T.pair u v) := by
          rw [sing, T.curry_eval]
      _ = E.comp T.eval (T.pair (E.comp (T.sing Z) u) v) := by
          rw [E.assoc, T.prodMap_pair, E.id_comp]
  have hEvalV : E.comp (T.eqOp Z) (T.pair v v) =
      E.comp T.eval (T.pair (E.comp (T.sing Z) v) v) := by
    calc
      E.comp (T.eqOp Z) (T.pair v v)
        = E.comp (E.comp T.eval (T.prodMap (T.sing Z) (E.id Z))) (T.pair v v) := by
          rw [sing, T.curry_eval]
      _ = E.comp T.eval (T.pair (E.comp (T.sing Z) v) v) := by
          rw [E.assoc, T.prodMap_pair, E.id_comp]
  have hEq : E.comp (T.eqOp Z) (T.pair u v) = E.comp (T.eqOp Z) (T.pair v v) := by
    rw [hEvalU, huv, ← hEvalV]
  apply (T.eq_holds_iff u v).mp
  rw [hEq]
  exact (T.eq_holds_iff v v).mpr rfl

private theorem imDesc_graph_eq {P A B Z : E.Obj} (p : E.Hom A B)
    (f : E.Hom (T.prod P A) Z)
    (hResp : E.comp f (T.prodMap (E.id P) (T.pbFst p p)) =
      E.comp f (T.prodMap (E.id P) (T.pbSnd p p))) :
    E.comp (T.curry (T.im (T.pair (T.imParamMap P p) f))) (T.imParamMap P p) =
      E.comp (T.sing Z) f := by
  let q := T.pair (T.imParamMap P p) f
  rw [sing, T.curry_comp, T.curry_comp]
  apply congrArg T.curry
  apply T.entails_antisym
  · intro Γ σ hLhs
    let u := E.comp T.fst σ
    let z := E.comp T.snd σ
    have hσ : σ = T.pair u z := T.pair_unique (by simp [u]) (by simp [z])
    have hLhs' : T.Holds (E.comp (T.im q) (T.pair (E.comp (T.imParamMap P p) u) z)) := by
      have hh : E.comp (T.prodMap (T.imParamMap P p) (E.id Z)) σ =
          T.pair (E.comp (T.imParamMap P p) u) z := by
        calc
          E.comp (T.prodMap (T.imParamMap P p) (E.id Z)) σ
            = E.comp (T.prodMap (T.imParamMap P p) (E.id Z)) (T.pair u z) := by rw [← hσ]
          _ = T.pair (E.comp (T.imParamMap P p) u) z := by rw [T.prodMap_pair, E.id_comp]
      simpa [E.assoc, hh] using hLhs
    have hRhsEq : T.Holds (E.comp (T.eqOp Z) (T.pair (E.comp f u) z)) := by
      refine (T.im_holds_iff q (T.pair (E.comp (T.imParamMap P p) u) z)).mp hLhs'
        (E.id Γ) (E.comp (T.eqOp Z) (T.pair (E.comp f u) z)) ?_
      intro Δ' σ' a hEq
      rw [E.comp_id] at hEq
      have hParamEq : E.comp (T.imParamMap P p) a =
          E.comp (T.imParamMap P p) (E.comp u σ') := by
        calc
          E.comp (T.imParamMap P p) a = E.comp (E.comp T.fst q) a := by
            rw [← T.pair_fst (T.imParamMap P p) f]
          _ = E.comp T.fst (E.comp q a) := E.assoc _ _ _
          _ = E.comp T.fst (E.comp (T.pair (E.comp (T.imParamMap P p) u) z) σ') := by rw [hEq]
          _ = E.comp (E.comp T.fst (T.pair (E.comp (T.imParamMap P p) u) z)) σ' :=
            (E.assoc _ _ _).symm
          _ = E.comp (T.imParamMap P p) (E.comp u σ') := by rw [T.pair_fst, E.assoc]
      have hfEq : E.comp f a = E.comp z σ' := by
        calc
          E.comp f a = E.comp (E.comp T.snd q) a := by
            rw [← T.pair_snd (T.imParamMap P p) f]
          _ = E.comp T.snd (E.comp q a) := E.assoc _ _ _
          _ = E.comp T.snd (E.comp (T.pair (E.comp (T.imParamMap P p) u) z) σ') := by rw [hEq]
          _ = E.comp (E.comp T.snd (T.pair (E.comp (T.imParamMap P p) u) z)) σ' :=
            (E.assoc _ _ _).symm
          _ = E.comp z σ' := by rw [T.pair_snd]
      have hP : E.comp T.fst a = E.comp T.fst (E.comp u σ') := by
        have hh := congrArg (E.comp T.fst) hParamEq
        rw [← E.assoc, ← E.assoc, imParamMap, T.prodMap_fst, E.id_comp] at hh
        exact hh
      have hLift : E.comp (T.imLift p) (E.comp T.snd a) =
          E.comp (T.imLift p) (E.comp T.snd (E.comp u σ')) := by
        have hh := congrArg (E.comp T.snd) hParamEq
        rw [← E.assoc, ← E.assoc, imParamMap, T.prodMap_snd, E.assoc, E.assoc] at hh
        exact hh
      have hPEq : E.comp p (E.comp T.snd a) = E.comp p (E.comp T.snd (E.comp u σ')) := by
        calc
          E.comp p (E.comp T.snd a)
            = E.comp (E.comp (T.imInc p) (T.imLift p)) (E.comp T.snd a) := by rw [T.imLift_comm]
          _ = E.comp (T.imInc p) (E.comp (T.imLift p) (E.comp T.snd a)) := E.assoc _ _ _
          _ = E.comp (T.imInc p) (E.comp (T.imLift p) (E.comp T.snd (E.comp u σ'))) := by rw [hLift]
          _ = E.comp (E.comp (T.imInc p) (T.imLift p)) (E.comp T.snd (E.comp u σ')) := (E.assoc _ _ _).symm
          _ = E.comp p (E.comp T.snd (E.comp u σ')) := by rw [T.imLift_comm]
      let k := T.pbLift p p (E.comp T.snd a) (E.comp T.snd (E.comp u σ')) hPEq
      let w := T.pair (E.comp T.fst a) k
      have hw1 : E.comp (T.prodMap (E.id P) (T.pbFst p p)) w = a := by
        apply T.pair_unique
        · rw [← E.assoc, T.prodMap_fst, E.id_comp, T.pair_fst]
        · rw [← E.assoc, T.prodMap_snd, E.assoc, T.pair_snd, T.pbLift_fst]
      have hw2 : E.comp (T.prodMap (E.id P) (T.pbSnd p p)) w = E.comp u σ' := by
        apply T.pair_unique
        · rw [← E.assoc, T.prodMap_fst, E.id_comp, T.pair_fst, hP]
        · rw [← E.assoc, T.prodMap_snd, E.assoc, T.pair_snd, T.pbLift_snd]
      have hfuEq : E.comp f a = E.comp f (E.comp u σ') := by
        calc
          E.comp f a = E.comp f (E.comp (T.prodMap (E.id P) (T.pbFst p p)) w) := by rw [hw1]
          _ = E.comp (E.comp f (T.prodMap (E.id P) (T.pbFst p p))) w := (E.assoc _ _ _).symm
          _ = E.comp (E.comp f (T.prodMap (E.id P) (T.pbSnd p p))) w := by rw [hResp]
          _ = E.comp f (E.comp (T.prodMap (E.id P) (T.pbSnd p p)) w) := E.assoc _ _ _
          _ = E.comp f (E.comp u σ') := by rw [hw2]
      rw [E.assoc, T.pair_comp, T.eq_holds_iff, E.assoc]
      exact hfuEq.symm.trans hfEq
    have hProdEq : E.comp (T.prodMap f (E.id Z)) σ = T.pair (E.comp f u) z := by
      calc
        E.comp (T.prodMap f (E.id Z)) σ = E.comp (T.prodMap f (E.id Z)) (T.pair u z) := by
          rw [← hσ]
        _ = T.pair (E.comp f u) z := by rw [T.prodMap_pair, E.id_comp]
    rw [E.assoc, hProdEq]
    exact hRhsEq
  · intro Γ σ hRhs
    let u := E.comp T.fst σ
    let z := E.comp T.snd σ
    have hσ : σ = T.pair u z := T.pair_unique (by simp [u]) (by simp [z])
    have hProdR : E.comp (T.prodMap f (E.id Z)) σ = T.pair (E.comp f u) z := by
      calc
        E.comp (T.prodMap f (E.id Z)) σ = E.comp (T.prodMap f (E.id Z)) (T.pair u z) := by
          rw [← hσ]
        _ = T.pair (E.comp f u) z := by rw [T.prodMap_pair, E.id_comp]
    rw [E.assoc, hProdR, T.eq_holds_iff] at hRhs
    have hEqQ : E.comp q u = E.comp (T.prodMap (T.imParamMap P p) (E.id Z)) σ := by
      calc
        E.comp q u = T.pair (E.comp (T.imParamMap P p) u) (E.comp f u) := by
          simp [q, T.pair_comp]
        _ = T.pair (E.comp (T.imParamMap P p) u) z := by rw [hRhs]
        _ = E.comp (T.prodMap (T.imParamMap P p) (E.id Z)) (T.pair u z) := by
          rw [T.prodMap_pair, E.id_comp]
        _ = E.comp (T.prodMap (T.imParamMap P p) (E.id Z)) σ := by rw [← hσ]
    rw [E.assoc, ← hEqQ, ← E.assoc]
    exact T.holds_comp u (T.im_intro q)

noncomputable def imDescParam {P A B Z : E.Obj} (p : E.Hom A B)
    (f : E.Hom (T.prod P A) Z)
    (hResp : E.comp f (T.prodMap (E.id P) (T.pbFst p p)) =
      E.comp f (T.prodMap (E.id P) (T.pbSnd p p))) :
    E.Hom (T.prod P (T.imComp p)) Z :=
  let g := T.curry (T.im (T.pair (T.imParamMap P p) f))
  let hChi : T.Holds (E.comp (T.chi (T.sing Z) (T.sing_isMono Z)) g) := by
    apply T.im_elim_param P p
    rw [E.assoc, imDesc_graph_eq T p f hResp, ← E.assoc, T.chi_comm (T.sing Z) (T.sing_isMono Z),
      E.assoc, T.bang_comp]
    rfl
  Classical.choose
    ((T.chi_isPullback (T.sing Z) (T.sing_isMono Z)).2 g (T.bang _) hChi)

theorem imDescParam_beta {P A B Z : E.Obj} (p : E.Hom A B)
    (f : E.Hom (T.prod P A) Z)
    (hResp : E.comp f (T.prodMap (E.id P) (T.pbFst p p)) =
      E.comp f (T.prodMap (E.id P) (T.pbSnd p p))) :
    E.comp (T.imDescParam p f hResp) (T.imParamMap P p) = f := by
  let g := T.curry (T.im (T.pair (T.imParamMap P p) f))
  have hChi : T.Holds (E.comp (T.chi (T.sing Z) (T.sing_isMono Z)) g) := by
    apply T.im_elim_param P p
    rw [E.assoc, imDesc_graph_eq T p f hResp, ← E.assoc, T.chi_comm (T.sing Z) (T.sing_isMono Z),
      E.assoc, T.bang_comp]
    rfl
  have hSpec := (Classical.choose_spec
    ((T.chi_isPullback (T.sing Z) (T.sing_isMono Z)).2 g (T.bang _) hChi)).1.1
  change E.comp (T.sing Z) (T.imDescParam p f hResp) = g at hSpec
  apply T.sing_isMono Z
  calc
    E.comp (T.sing Z) (E.comp (T.imDescParam p f hResp) (T.imParamMap P p))
      = E.comp (E.comp (T.sing Z) (T.imDescParam p f hResp)) (T.imParamMap P p) :=
        (E.assoc _ _ _).symm
    _ = E.comp g (T.imParamMap P p) := by rw [hSpec]
    _ = E.comp (T.sing Z) f := imDesc_graph_eq T p f hResp

end StdTopos

end Protop.FreeTopos
