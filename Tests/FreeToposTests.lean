import Protop

set_option relaxedAutoImplicit false

/-!
Smoke checks and axiom audit for Track C (`Protop.FreeTopos`):
- `Category`, `ToposWithNNO`, `ChosenToposWithNNO`, `StdTopos`, `LogicalFunctor`, `IsBiInitial`
- `pureCat`, `classifier_isSubobjectClassifier`, `pureToposWithNNO`
- Zero-axiom syntactic coherence derivations (`PrimitiveCoherence` Sections 1–2)
- Quotient-level `imageParamMap_isEpi`, `im_eq_impredicative_hom`
- Arbitrary-topos interpretation (`interpretFunctorOfTopos`), canonical natural isomorphism
  (`canonicalNatIso`, `canonicalNatIso_unique`), and bi-initiality (`pureCat_isBiInitial.{u, v}`)
-/

namespace Protop.FreeTopos.Tests

open Protop.FreeTopos

-- Structural type checks
example : Category.{0, 0} := pureCat
example : ToposWithNNO pureCat := pureToposWithNNO
noncomputable example : ChosenToposWithNNO pureCat :=
  ChosenToposWithNNO.ofToposWithNNO pureToposWithNNO
noncomputable example {E : Category.{u, v}} (hE : ToposWithNNO E) : StdTopos E :=
  StdTopos.ofToposWithNNO hE
noncomputable example {E : Category.{u, v}} (hE : ToposWithNNO E) : LogicalFunctor pureCat E :=
  interpretFunctorOfTopos hE
noncomputable example {E : Category.{u, v}} (hE : ToposWithNNO E)
    (F G : LogicalFunctor pureCat E) : NatIso F.toFunctor G.toFunctor :=
  canonicalNatIso (StdTopos.ofToposWithNNO hE) F G
example {E : Category.{u, v}} (hE : ToposWithNNO E)
    (F G : LogicalFunctor pureCat E) (β : NatIso F.toFunctor G.toFunctor) :
    β = canonicalNatIso (StdTopos.ofToposWithNNO hE) F G :=
  canonicalNatIso_unique (StdTopos.ofToposWithNNO hE) F G β

example : IsBiInitial.{0, 0, 0, 0} pureCat := pureCat_isBiInitial.{0, 0}
example : IsBiInitial.{1, 1, 0, 0} pureCat := pureCat_isBiInitial.{1, 1}
theorem pureCat_isBiInitial_poly.{u, v} : IsBiInitial.{u, v, 0, 0} pureCat :=
  pureCat_isBiInitial.{u, v}

#check @pureCat
#check @pureToposWithNNO
#check @classifier_isSubobjectClassifier
#check @IsBiInitial
#check @StdTopos.ofToposWithNNO
#check @imageParamMap_isEpi
#check @im_eq_impredicative_hom
#check @interpretFunctorOfTopos
#check @canonicalNatIso
#check @canonicalNatIso_unique
#check @pureCat_isBiInitial

-- Section 1 & 2 of `PrimitiveCoherence` must be strictly zero-axiom
#print axioms imageLift
#print axioms imageLift_isPure
#print axioms imageParamMap
#print axioms imageParamMap_isPure
#print axioms imageParamMap_cancel
#print axioms imageParamMap_cancel_isPure
#print axioms imDescParam_unique
#print axioms imDescParam_unique_isPure
#print axioms imDescParam_witnessIndependent
#print axioms imDescParam_witnessIndependent_isPure
#print axioms fib_witnessIndependent
#print axioms fib_witnessIndependent_isPure
#print axioms chi_witnessIndependent
#print axioms chi_witnessIndependent_isPure
#print axioms omegaOf_witnessIndependent
#print axioms omegaOf_witnessIndependent_isPure
#print axioms imImpred
#print axioms imImpred_isPure
#print axioms im_entails_imImpred
#print axioms im_entails_imImpred_isPure
#print axioms imImpred_entails_im
#print axioms imImpred_entails_im_isPure
#print axioms im_eq_impredicative
#print axioms im_eq_impredicative_isPure

-- Quotient / categorical / freeness layer may depend only on standard Lean axioms
#print axioms pureCat
#print axioms classifier_isSubobjectClassifier
#print axioms pureToposWithNNO
#print axioms imageParamMap_isEpi
#print axioms im_eq_impredicative_hom
#print axioms StdTopos.ofToposWithNNO
#print axioms interpretFunctorOfTopos
#print axioms canonicalNatIso
#print axioms canonicalNatIso_unique
#print axioms pureCat_isBiInitial

end Protop.FreeTopos.Tests

-- ============================================================
-- Independent non-degenerate `Category.{1, 0}` Set-model universal-property probe
-- ============================================================

namespace Protop.FreeTopos.Tests.SetModelProbe

open Protop.FreeTopos

def types : Category.{1, 0} where
  Obj := Type
  Hom X Y := X → Y
  id _ := fun x => x
  comp f g := fun x => f (g x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem unit_terminal : IsTerminal types Unit := by
  intro X
  refine ⟨fun _ => (), ?_⟩
  intro f
  funext x
  cases f x
  rfl

theorem pair_product (X Y : Type) :
    IsProduct (C := types) (Prod.fst : X × Y → X) Prod.snd := by
  intro Z u v
  refine ⟨fun z => (u z, v z), ⟨rfl, rfl⟩, ?_⟩
  intro h h1 h2
  funext z
  exact Prod.ext (congrFun h1 z) (congrFun h2 z)

def Pullback {X Y S : Type} (f : X → S) (g : Y → S) :=
  { xy : X × Y // f xy.1 = g xy.2 }

theorem subtype_pullback {X Y S : Type} (f : X → S) (g : Y → S) :
    IsPullback (C := types) f g
      (fun p : Pullback f g => p.1.1) (fun p : Pullback f g => p.1.2) := by
  refine ⟨?_, ?_⟩
  · funext p
    exact p.2
  · intro Z u v heq
    refine ⟨fun z => ⟨(u z, v z), congrFun heq z⟩, ⟨rfl, rfl⟩, ?_⟩
    intro h h1 h2
    funext z
    apply Subtype.ext
    exact Prod.ext (congrFun h1 z) (congrFun h2 z)

noncomputable def pack {X Y P : Type} (q1 : P → X) (q2 : P → Y)
    (hp : IsProduct (C := types) q1 q2) (x : X) (y : Y) : P :=
  (Classical.choose (hp (fun _ : Unit => x) (fun _ : Unit => y))) ()

theorem pack_fst {X Y P : Type} (q1 : P → X) (q2 : P → Y)
    (hp : IsProduct (C := types) q1 q2) (x : X) (y : Y) :
    q1 (pack q1 q2 hp x y) = x :=
  congrFun (Classical.choose_spec (hp (fun _ : Unit => x) (fun _ : Unit => y))).1.1 ()

theorem pack_snd {X Y P : Type} (q1 : P → X) (q2 : P → Y)
    (hp : IsProduct (C := types) q1 q2) (x : X) (y : Y) :
    q2 (pack q1 q2 hp x y) = y :=
  congrFun (Classical.choose_spec (hp (fun _ : Unit => x) (fun _ : Unit => y))).1.2 ()

theorem pack_eta {X Y P : Type} (q1 : P → X) (q2 : P → Y)
    (hp : IsProduct (C := types) q1 q2) (p : P) :
    pack q1 q2 hp (q1 p) (q2 p) = p := by
  have h := (Classical.choose_spec
    (hp (fun _ : Unit => q1 p) (fun _ : Unit => q2 p))).2 (fun _ => p) rfl rfl
  exact (congrFun h ()).symm

theorem function_exponential (X Y : Type) :
    IsExponential (C := types)
      (Prod.fst : (X → Y) × X → (X → Y)) Prod.snd
      (fun p : (X → Y) × X => p.1 p.2) := by
  classical
  refine ⟨pair_product (X → Y) X, ?_⟩
  intro Z PX q1 q2 hp h
  let g : Z → X → Y := fun z x => h (pack q1 q2 hp z x)
  refine ⟨g, ⟨fun p => (g (q1 p), q2 p), rfl, rfl, ?_⟩, ?_⟩
  · funext p
    change h (pack q1 q2 hp (q1 p) (q2 p)) = h p
    rw [pack_eta]
  · intro g' gId h1 h2 heval
    funext z x
    let p := pack q1 q2 hp z x
    have hp1 : q1 p = z := pack_fst q1 q2 hp z x
    have hp2 : q2 p = x := pack_snd q1 q2 hp z x
    have hg1 : (gId p).1 = g' z := by
      have hh := congrFun h1 p
      change (gId p).1 = g' (q1 p) at hh
      simpa only [hp1] using hh
    have hg2 : (gId p).2 = x := by
      have hh := congrFun h2 p
      change (gId p).2 = q2 p at hh
      exact hh.trans hp2
    have hev : (gId p).1 (gId p).2 = h p := congrFun heval p
    rw [hg1, hg2] at hev
    exact hev

theorem truth_classifier :
    IsSubobjectClassifier (C := types) (fun _ : Unit => True) := by
  classical
  refine ⟨unit_terminal, ?_⟩
  intro X Y m hm
  let chi : Y → Prop := fun y => ∃ x, m x = y
  have hm_inj : ∀ x x', m x = m x' → x = x' := by
    intro x x' h
    have he := hm (Z := Unit) (u := fun _ => x) (v := fun _ => x')
      (by funext u; exact h)
    exact congrFun he ()
  have hp : IsPullback (C := types) chi (fun _ : Unit => True) m (fun _ : X => ()) := by
    refine ⟨?_, ?_⟩
    · funext x
      apply propext
      exact ⟨fun _ => True.intro, fun _ => ⟨x, rfl⟩⟩
    · intro Z u v heq
      have hex : ∀ z, ∃ x, m x = u z := by
        intro z
        have h : chi (u z) = True := congrFun heq z
        exact h.mpr True.intro
      let a : Z → X := fun z => Classical.choose (hex z)
      have ha : types.comp m a = u := by
        funext z
        exact Classical.choose_spec (hex z)
      refine ⟨a, ⟨ha, ?_⟩, ?_⟩
      · funext z
        cases v z
        rfl
      · intro a' h1 _
        exact hm (h1.trans ha.symm)
  refine ⟨chi, ⟨fun _ => (), hp⟩, ?_⟩
  intro chi' bang' hp'
  funext y
  apply propext
  constructor
  · intro hy
    have he : types.comp chi' (fun _ : Unit => y) =
        types.comp (fun _ : Unit => True) (fun _ : Unit => ()) := by
      funext u
      apply propext
      exact ⟨fun _ => True.intro, fun _ => hy⟩
    rcases hp'.2 (fun _ : Unit => y) (fun _ : Unit => ()) he with ⟨a, ha, _⟩
    exact ⟨a (), congrFun ha.1 ()⟩
  · rintro ⟨x, hx⟩
    have h : chi' (m x) = True := congrFun hp'.1 x
    rw [hx] at h
    exact h.mpr True.intro

theorem nat_nno :
    IsNNO (C := types) (fun _ : Unit => (0 : Nat)) Nat.succ := by
  refine ⟨unit_terminal, ?_⟩
  intro X q f
  let iter : Nat → X := Nat.rec (q ()) (fun _ x => f x)
  refine ⟨iter, ⟨?_, rfl⟩, ?_⟩
  · funext u
    cases u
    rfl
  · intro u h0 hs
    funext n
    induction n with
    | zero => exact congrFun h0 ()
    | succ n ih =>
      have h := congrFun hs n
      change u (Nat.succ n) = f (u n) at h
      change u (Nat.succ n) = f (iter n)
      exact h.trans (congrArg f ih)

theorem types_topos : ToposWithNNO types where
  has_terminal := ⟨Unit, unit_terminal⟩
  has_products X Y := ⟨X × Y, Prod.fst, Prod.snd, pair_product X Y⟩
  has_pullbacks f g :=
    ⟨Pullback f g, (fun p => p.1.1), (fun p => p.1.2), subtype_pullback f g⟩
  has_exponentials X Y :=
    ⟨X → Y, (X → Y) × X, Prod.fst, Prod.snd, (fun p => p.1 p.2), function_exponential X Y⟩
  has_classifier := ⟨Unit, Prop, (fun _ => True), truth_classifier⟩
  has_nno := ⟨Unit, Nat, (fun _ => 0), Nat.succ, nat_nno⟩

theorem interpretation_into_types : Nonempty (LogicalFunctor pureCat types) :=
  (pureCat_isBiInitial.{1, 0} types types_topos).1

theorem interpretations_into_types_unique (F G : LogicalFunctor pureCat types) :
    ∃ alpha : NatIso F.toFunctor G.toFunctor,
      ∀ beta : NatIso F.toFunctor G.toFunctor, beta = alpha :=
  (pureCat_isBiInitial.{1, 0} types types_topos).2 F G

/-- Non-collapse of `0 ≠ 1` in `pureCat` derived directly from `pureCat_isBiInitial.{1, 0}`
into `types`, without importing or using `Protop.Eff` or `Protop.Canonicity.Freyd`. -/
theorem pure_zero_ne_one_from_universal_property :
    zeroPure ≠ pureCat.comp sucPure zeroPure := by
  intro h
  obtain ⟨F⟩ := interpretation_into_types
  have hN := F.preserves_nno nno_isNNO
  obtain ⟨tIso, nIso, hz, hs, _⟩ := isNNO_unique_iso hN nat_nno
  let t := tIso.inv ()
  have hz0 : nIso.hom (F.map zeroPure t) = 0 := congrFun hz t
  have h01 : (0 : Nat) = Nat.succ 0 := by
    calc
      0 = nIso.hom (F.map zeroPure t) := hz0.symm
      _ = nIso.hom (F.map (pureCat.comp sucPure zeroPure) t) :=
        congrArg (fun f => nIso.hom (F.map f t)) h
      _ = nIso.hom (F.map sucPure (F.map zeroPure t)) := by rw [F.map_comp]; rfl
      _ = Nat.succ (nIso.hom (F.map zeroPure t)) := congrFun hs (F.map zeroPure t)
      _ = Nat.succ 0 := congrArg Nat.succ hz0
  exact Nat.noConfusion h01

example : zeroPure ≠ pureCat.comp sucPure zeroPure :=
  pure_zero_ne_one_from_universal_property

#print axioms types_topos
#print axioms pure_zero_ne_one_from_universal_property

end Protop.FreeTopos.Tests.SetModelProbe
