import Protop.Syntax

set_option relaxedAutoImplicit false

namespace Protop

namespace Ob

def prod (X Y : Ob) : Ob :=
  Ob.fib (Mor.bang X) (Mor.bang Y)

end Ob

scoped infixr:70 " ×ₜ " => Ob.prod

namespace Mor

def fst {X Y : Ob} : (X ×ₜ Y) ⟶ X :=
  Mor.pi1 (Mor.bang X) (Mor.bang Y)

def snd {X Y : Ob} : (X ×ₜ Y) ⟶ Y :=
  Mor.pi2 (Mor.bang X) (Mor.bang Y)

def pair {Z X Y : Ob} (u : Z ⟶ X) (v : Z ⟶ Y) : Z ⟶ (X ×ₜ Y) :=
  Mor.fib (Mor.bang X) (Mor.bang Y) u v (Proof.term _ _)

def uncurry {X Y Z : Ob} (g : Z ⟶ (Y ^ₜ X)) : (Z ×ₜ X) ⟶ Y :=
  Mor.eval ∘ Mor.pair (g ∘ Mor.fst) Mor.snd

def numeral : Nat → (Ob.top ⟶ Ob.nat)
  | 0 => Mor.zero
  | n + 1 => Mor.suc ∘ numeral n

def omegaOf {X Y Z : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f)
    (g : Z ⟶ Y) (p : (Mor.chi mono ∘ g) ≅ (Mor.true ∘ Mor.bang Z)) : Z ⟶ X :=
  Mor.omega mono ∘ Mor.fib (Mor.chi mono) Mor.true g (Mor.bang Z) p

end Mor

namespace Proof

def pair1 {Z X Y : Ob} (u : Z ⟶ X) (v : Z ⟶ Y) :
    (Mor.fst ∘ Mor.pair u v) ≅ u :=
  Proof.fib1 (Mor.bang X) (Mor.bang Y) u v (Proof.term _ _)

def pair2 {Z X Y : Ob} (u : Z ⟶ X) (v : Z ⟶ Y) :
    (Mor.snd ∘ Mor.pair u v) ≅ v :=
  Proof.fib2 (Mor.bang X) (Mor.bang Y) u v (Proof.term _ _)

def pairUnique {Z X Y : Ob} {a b : Z ⟶ (X ×ₜ Y)}
    (p₁ : (Mor.fst ∘ a) ≅ (Mor.fst ∘ b))
    (p₂ : (Mor.snd ∘ a) ≅ (Mor.snd ∘ b)) : a ≅ b :=
  Proof.fibUnique p₁ p₂

def pairComp {W Z X Y : Ob} (u : Z ⟶ X) (v : Z ⟶ Y) (h : W ⟶ Z) :
    (Mor.pair u v ∘ h) ≅ Mor.pair (u ∘ h) (v ∘ h) :=
  let p₁ :=
    Proof.sym (Proof.ass Mor.fst (Mor.pair u v) h) ⟫
    Proof.cong (pair1 u v) (Proof.refl h) ⟫
    Proof.sym (pair1 (u ∘ h) (v ∘ h))
  let p₂ :=
    Proof.sym (Proof.ass Mor.snd (Mor.pair u v) h) ⟫
    Proof.cong (pair2 u v) (Proof.refl h) ⟫
    Proof.sym (pair2 (u ∘ h) (v ∘ h))
  pairUnique p₁ p₂

def pairCong {Z X Y : Ob} {u₁ u₂ : Z ⟶ X} {v₁ v₂ : Z ⟶ Y}
    (pu : u₁ ≅ u₂) (pv : v₁ ≅ v₂) : Mor.pair u₁ v₁ ≅ Mor.pair u₂ v₂ :=
  let p₁ := pair1 u₁ v₁ ⟫ pu ⟫ Proof.sym (pair1 u₂ v₂)
  let p₂ := pair2 u₁ v₁ ⟫ pv ⟫ Proof.sym (pair2 u₂ v₂)
  pairUnique p₁ p₂

def betaExp {W X Y Z : Ob} (f : (Z ×ₜ X) ⟶ Y) (u : W ⟶ Z) (v : W ⟶ X) :
    (Mor.eval ∘ Mor.pair (Mor.curry f ∘ u) v) ≅ (f ∘ Mor.pair u v) :=
  let h := Mor.pair u v
  let step1 :
      Mor.pair (Mor.curry f ∘ u) v ≅
        (Mor.pair (Mor.curry f ∘ Mor.fst) Mor.snd ∘ h) :=
    let p₁ :=
      Proof.cong (Proof.refl (Mor.curry f)) (Proof.sym (pair1 u v)) ⟫
      Proof.sym (Proof.ass (Mor.curry f) Mor.fst h)
    let p₂ := Proof.sym (pair2 u v)
    pairCong p₁ p₂ ⟫ Proof.sym (pairComp (Mor.curry f ∘ Mor.fst) Mor.snd h)
  Proof.cong (Proof.refl Mor.eval) step1 ⟫
  Proof.sym (Proof.ass Mor.eval (Mor.pair (Mor.curry f ∘ Mor.fst) Mor.snd) h) ⟫
  Proof.cong (Proof.curryEval f) (Proof.refl h)

def toMonic {X Y T : Ob} {f : X ⟶ Y} (m : Mor.pi1 f f ≅ Mor.pi2 f f)
    {i j : T ⟶ X} (p : (f ∘ i) ≅ (f ∘ j)) : i ≅ j :=
  let u := Mor.fib f f i j p
  Proof.sym (Proof.fib1 f f i j p) ⟫
  Proof.cong m (Proof.refl u) ⟫
  Proof.fib2 f f i j p

def monoCong {X Y : Ob} {f₁ f₂ : X ⟶ Y} (eq : f₁ ≅ f₂)
    (m₁ : Mor.pi1 f₁ f₁ ≅ Mor.pi2 f₁ f₁) : Mor.pi1 f₂ f₂ ≅ Mor.pi2 f₂ f₂ :=
  let p : (f₁ ∘ Mor.pi1 f₂ f₂) ≅ (f₁ ∘ Mor.pi2 f₂ f₂) :=
    Proof.cong eq (Proof.refl (Mor.pi1 f₂ f₂)) ⟫
    Proof.pi1Pi2 f₂ f₂ ⟫
    Proof.cong (Proof.sym eq) (Proof.refl (Mor.pi2 f₂ f₂))
  toMonic m₁ p

def omegaOfComm {X Y Z : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f)
    (g : Z ⟶ Y) (p : (Mor.chi mono ∘ g) ≅ (Mor.true ∘ Mor.bang Z)) :
    (f ∘ Mor.omegaOf mono g p) ≅ g :=
  let pb := Mor.fib (Mor.chi mono) Mor.true g (Mor.bang Z) p
  Proof.sym (Proof.ass f (Mor.omega mono) pb) ⟫
  Proof.cong (Proof.omegaFactor mono) (Proof.refl pb) ⟫
  Proof.fib1 (Mor.chi mono) Mor.true g (Mor.bang Z) p

def chiInvariant {X Y : Ob} {f₁ f₂ : X ⟶ Y}
    (m₁ : Mor.pi1 f₁ f₁ ≅ Mor.pi2 f₁ f₁)
    (m₂ : Mor.pi1 f₂ f₂ ≅ Mor.pi2 f₂ f₂)
    (eq : f₁ ≅ f₂) : Mor.chi m₁ ≅ Mor.chi m₂ :=
  let F₁ := Ob.fib (Mor.chi m₁) Mor.true
  let F₂ := Ob.fib (Mor.chi m₂) Mor.true
  let sq₁ : (Mor.chi m₂ ∘ (f₂ ∘ Mor.omega m₁)) ≅ (Mor.true ∘ Mor.bang F₁) :=
    Proof.sym (Proof.ass (Mor.chi m₂) f₂ (Mor.omega m₁)) ⟫
    Proof.cong (Proof.chiComm m₂) (Proof.refl (Mor.omega m₁)) ⟫
    Proof.ass Mor.true (Mor.bang X) (Mor.omega m₁) ⟫
    Proof.cong (Proof.refl Mor.true) (Proof.term _ _)
  let u : F₁ ⟶ F₂ :=
    Mor.fib (Mor.chi m₂) Mor.true (f₂ ∘ Mor.omega m₁) (Mor.bang F₁) sq₁
  let p₁ : (Mor.pi1 (Mor.chi m₂) Mor.true ∘ u) ≅ Mor.pi1 (Mor.chi m₁) Mor.true :=
    Proof.fib1 (Mor.chi m₂) Mor.true (f₂ ∘ Mor.omega m₁) (Mor.bang F₁) sq₁ ⟫
    Proof.cong (Proof.sym eq) (Proof.refl (Mor.omega m₁)) ⟫
    Proof.omegaFactor m₁
  let sq₂ : (Mor.chi m₁ ∘ (f₁ ∘ Mor.omega m₂)) ≅ (Mor.true ∘ Mor.bang F₂) :=
    Proof.sym (Proof.ass (Mor.chi m₁) f₁ (Mor.omega m₂)) ⟫
    Proof.cong (Proof.chiComm m₁) (Proof.refl (Mor.omega m₂)) ⟫
    Proof.ass Mor.true (Mor.bang X) (Mor.omega m₂) ⟫
    Proof.cong (Proof.refl Mor.true) (Proof.term _ _)
  let v : F₂ ⟶ F₁ :=
    Mor.fib (Mor.chi m₁) Mor.true (f₁ ∘ Mor.omega m₂) (Mor.bang F₂) sq₂
  let p₂ : (Mor.pi1 (Mor.chi m₁) Mor.true ∘ v) ≅ Mor.pi1 (Mor.chi m₂) Mor.true :=
    Proof.fib1 (Mor.chi m₁) Mor.true (f₁ ∘ Mor.omega m₂) (Mor.bang F₂) sq₂ ⟫
    Proof.cong eq (Proof.refl (Mor.omega m₂)) ⟫
    Proof.omegaFactor m₂
  Proof.chiUnique u v p₁ p₂

end Proof

theorem Ob.prod_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (X ×ₜ Y).isPure = true :=
  Ob.fib_isPure (Mor.bang_isPure hx) (Mor.bang_isPure hy)

theorem Mor.fst_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (Mor.fst (X := X) (Y := Y)).isPure = Bool.true :=
  Mor.pi1_isPure (Mor.bang_isPure hx) (Mor.bang_isPure hy)

theorem Mor.snd_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (Mor.snd (X := X) (Y := Y)).isPure = Bool.true :=
  Mor.pi2_isPure (Mor.bang_isPure hx) (Mor.bang_isPure hy)

theorem Mor.pair_isPure {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) :
    (Mor.pair u v).isPure = Bool.true :=
  let hx := Ob.cod_isPure_of_mor hu
  let hy := Ob.cod_isPure_of_mor hv
  Mor.fib_isPure (Mor.bang_isPure hx) (Mor.bang_isPure hy) hu hv
    (Proof.term_isPure
      (Mor.comp_isPure (Mor.bang_isPure hx) hu)
      (Mor.comp_isPure (Mor.bang_isPure hy) hv))

private theorem bool_and_l_c : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_r_c : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem Ob.exp_cod_isPure {Y X : Ob} (h : (Y ^ₜ X).isPure = true) : Y.isPure = true :=
  bool_and_l_c h

theorem Ob.exp_dom_isPure {Y X : Ob} (h : (Y ^ₜ X).isPure = true) : X.isPure = true :=
  bool_and_r_c h

theorem Mor.uncurry_isPure {X Y Z : Ob} {g : Z ⟶ (Y ^ₜ X)}
    (hg : g.isPure = Bool.true) : (Mor.uncurry g).isPure = Bool.true :=
  let hz := Ob.dom_isPure_of_mor hg
  let hyx := Ob.cod_isPure_of_mor hg
  let hx := Ob.exp_dom_isPure hyx
  let hy := Ob.exp_cod_isPure hyx
  Mor.comp_isPure (Mor.eval_isPure hx hy)
    (Mor.pair_isPure (Mor.comp_isPure hg (Mor.fst_isPure hz hx)) (Mor.snd_isPure hz hx))

theorem Mor.numeral_isPure : ∀ n : Nat, (Mor.numeral n).isPure = Bool.true
  | 0 => Mor.zero_isPure
  | n + 1 => Mor.comp_isPure Mor.suc_isPure (Mor.numeral_isPure n)

theorem Mor.omegaOf_isPure {X Y Z : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    {g : Z ⟶ Y} {p : (Mor.chi mono ∘ g) ≅ (Mor.true ∘ Mor.bang Z)}
    (hf : f.isPure = Bool.true) (hm : mono.isPure = Bool.true)
    (hg : g.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (Mor.omegaOf mono g p).isPure = Bool.true :=
  let hz := Ob.dom_isPure_of_mor hg
  Mor.comp_isPure (Mor.omega_isPure hf hm)
    (Mor.fib_isPure (Mor.chi_isPure hf hm) Mor.true_isPure hg (Mor.bang_isPure hz) hp)

end Protop
