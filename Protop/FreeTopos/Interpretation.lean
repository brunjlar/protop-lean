import Protop.FreeTopos.SyntacticTopos
import Protop.FreeTopos.ToposLogic

set_option relaxedAutoImplicit false

/-!
Generic sound interpretation of Protop's pure syntactic category `pureCat`
into any elementary topos with NNO `(E : Category.{u, v}, hE : ToposWithNNO E)`.

- `DenOb`, `DenMor`: `Prop`-valued mutual inductive graph relations interpreting
  pure syntactic raw objects and raw morphisms in any `StdTopos E`.
- `denOb_unique`, `denMor_unique`: functionality of the graph interpretation.
- `wfOb_denotes`, `wfMor_denotes`, `wfProof_sound`: simultaneous well-definedness
  and categorical soundness for every pure `WfOb`/`WfMor`/`WfProof` derivation.
- `interpretFunctor` / `interpretFunctorOfTopos`: the induced `LogicalFunctor pureCat E`.
-/

namespace Protop.FreeTopos

open Protop
open Protop.Canonicity

section Semantics

variable {E : Category.{u, v}} (T : StdTopos E)

-- ============================================================
-- 1. Graph semantics `DenOb` / `DenMor`
-- ============================================================

mutual
  inductive DenOb : RawOb → E.Obj → Prop where
    | top : DenOb .top T.top
    | nat : DenOb .nat T.nat
    | omega : DenOb .omega T.omega
    | exp {Y X : RawOb} {Y' X' : E.Obj} :
        DenOb Y Y' → DenOb X X' → DenOb (.exp Y X) (T.exp Y' X')
    | fib {X Y S : RawOb} {f g : RawMor} {X' Y' S' : E.Obj}
        {f' : E.Hom X' S'} {g' : E.Hom Y' S'} :
        DenOb X X' → DenOb Y Y' → DenOb S S' →
        DenMor f X' S' f' → DenMor g Y' S' g' →
        DenOb (.fib X Y S f g) (T.pb f' g')

  inductive DenMor : RawMor → (X' Y' : E.Obj) → E.Hom X' Y' → Prop where
    | id {X : RawOb} {X' : E.Obj} :
        DenOb X X' → DenMor (.id X) X' X' (E.id X')
    | comp {X Y Z : RawOb} {f g : RawMor} {X' Y' Z' : E.Obj}
        {f' : E.Hom Y' Z'} {g' : E.Hom X' Y'} :
        DenOb X X' → DenOb Y Y' → DenOb Z Z' →
        DenMor f Y' Z' f' → DenMor g X' Y' g' →
        DenMor (.comp X Y Z f g) X' Z' (E.comp f' g')
    | bang {X : RawOb} {X' : E.Obj} :
        DenOb X X' → DenMor (.bang X) X' T.top (T.bang X')
    | pi1 {X Y S : RawOb} {f g : RawMor} {X' Y' S' : E.Obj}
        {f' : E.Hom X' S'} {g' : E.Hom Y' S'} :
        DenOb X X' → DenOb Y Y' → DenOb S S' →
        DenMor f X' S' f' → DenMor g Y' S' g' →
        DenMor (.pi1 X Y S f g) (T.pb f' g') X' (T.pbFst f' g')
    | pi2 {X Y S : RawOb} {f g : RawMor} {X' Y' S' : E.Obj}
        {f' : E.Hom X' S'} {g' : E.Hom Y' S'} :
        DenOb X X' → DenOb Y Y' → DenOb S S' →
        DenMor f X' S' f' → DenMor g Y' S' g' →
        DenMor (.pi2 X Y S f g) (T.pb f' g') Y' (T.pbSnd f' g')
    | fib {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
        {X' Y' S' Z' : E.Obj} {f' : E.Hom X' S'} {g' : E.Hom Y' S'}
        {u' : E.Hom Z' X'} {v' : E.Hom Z' Y'}
        (hEq : E.comp f' u' = E.comp g' v') :
        DenOb X X' → DenOb Y Y' → DenOb S S' → DenOb Z Z' →
        DenMor f X' S' f' → DenMor g Y' S' g' →
        DenMor u Z' X' u' → DenMor v Z' Y' v' →
        DenMor (.fib X Y S Z f g u v p) Z' (T.pb f' g') (T.pbLift f' g' u' v' hEq)
    | eval {X Y : RawOb} {X' Y' : E.Obj} :
        DenOb X X' → DenOb Y Y' →
        DenMor (.eval X Y) (T.prod (T.exp Y' X') X') Y' (T.eval (X := X') (Y := Y'))
    | curry {X Y Z : RawOb} {f : RawMor} {X' Y' Z' : E.Obj}
        {f' : E.Hom (T.prod Z' X') Y'} :
        DenOb X X' → DenOb Y Y' → DenOb Z Z' →
        DenMor f (T.prod Z' X') Y' f' →
        DenMor (.curry X Y Z f) Z' (T.exp Y' X') (T.curry f')
    | zero : DenMor .zero T.top T.nat T.zero
    | suc : DenMor .suc T.nat T.nat T.suc
    | natRec {X : RawOb} {z s : RawMor} {X' : E.Obj}
        {z' : E.Hom T.top X'} {s' : E.Hom X' X'} :
        DenOb X X' → DenMor z T.top X' z' → DenMor s X' X' s' →
        DenMor (.natRec X z s) T.nat X' (T.natRec z' s')
    | true : DenMor .true T.top T.omega T.trueMor
    | chi {X Y : RawOb} {f : RawMor} {mono : RawProof} {X' Y' : E.Obj}
        {f' : E.Hom X' Y'} (hMono : IsMono f') :
        DenOb X X' → DenOb Y Y' → DenMor f X' Y' f' →
        DenMor (.chi X Y f mono) Y' T.omega (T.chi f' hMono)
    | omega {X Y : RawOb} {f : RawMor} {mono : RawProof} {X' Y' : E.Obj}
        {f' : E.Hom X' Y'} (hMono : IsMono f') :
        DenOb X X' → DenOb Y Y' → DenMor f X' Y' f' →
        DenMor (.omega X Y f mono) (T.pb (T.chi f' hMono) T.trueMor) X' (T.omegaLift f' hMono)
    | im {A B : RawOb} {p : RawMor} {A' B' : E.Obj} {p' : E.Hom A' B'} :
        DenOb A A' → DenOb B B' → DenMor p A' B' p' →
        DenMor (.im A B p) B' T.omega (T.im p')
    | imDescParam {P A B Z : RawOb} {p f : RawMor} {hResp : RawProof}
        {P' A' B' Z' : E.Obj} {p' : E.Hom A' B'} {f' : E.Hom (T.prod P' A') Z'}
        (hResp' : E.comp f' (T.prodMap (E.id P') (T.pbFst p' p')) =
          E.comp f' (T.prodMap (E.id P') (T.pbSnd p' p'))) :
        DenOb P P' → DenOb A A' → DenOb B B' → DenOb Z Z' →
        DenMor p A' B' p' → DenMor f (T.prod P' A') Z' f' →
        DenMor (.imDescParam P A B Z p f hResp)
          (T.prod P' (T.imComp p')) Z' (T.imDescParam p' f' hResp')
end

-- ============================================================
-- 2. Functionality (uniqueness) of `DenOb` and `DenMor`
-- ============================================================

mutual
  theorem denOb_unique :
      {X : RawOb} → {A B : E.Obj} → DenOb T X A → DenOb T X B → A = B
    | _, _, _, .top, .top => rfl
    | _, _, _, .nat, .nat => rfl
    | _, _, _, .omega, .omega => rfl
    | _, _, _, .exp dy₁ dx₁, .exp dy₂ dx₂ => by
      have hy := denOb_unique dy₁ dy₂
      have hx := denOb_unique dx₁ dx₂
      subst hy; subst hx; rfl
    | _, _, _, .fib dx₁ dy₁ ds₁ df₁ dg₁, .fib dx₂ dy₂ ds₂ df₂ dg₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      have hs := denOb_unique ds₁ ds₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      rcases denMor_unique dg₁ dg₂ with ⟨_, _, hg⟩
      subst hx; subst hy; subst hs
      cases hf; cases hg
      rfl

  theorem denMor_unique :
      {m : RawMor} → {X₁ Y₁ X₂ Y₂ : E.Obj} → {m₁ : E.Hom X₁ Y₁} → {m₂ : E.Hom X₂ Y₂} →
        DenMor T m X₁ Y₁ m₁ → DenMor T m X₂ Y₂ m₂ → X₁ = X₂ ∧ Y₁ = Y₂ ∧ HEq m₁ m₂
    | _, _, _, _, _, _, _, .id dx₁, .id dx₂ => by
      have hx := denOb_unique dx₁ dx₂
      subst hx
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .comp dx₁ dy₁ dz₁ df₁ dg₁, .comp dx₂ dy₂ dz₂ df₂ dg₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      have hz := denOb_unique dz₁ dz₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      rcases denMor_unique dg₁ dg₂ with ⟨_, _, hg⟩
      subst hx; subst hy; subst hz
      cases hf; cases hg
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .bang dx₁, .bang dx₂ => by
      have hx := denOb_unique dx₁ dx₂
      subst hx
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .pi1 dx₁ dy₁ ds₁ df₁ dg₁, .pi1 dx₂ dy₂ ds₂ df₂ dg₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      have hs := denOb_unique ds₁ ds₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      rcases denMor_unique dg₁ dg₂ with ⟨_, _, hg⟩
      subst hx; subst hy; subst hs
      cases hf; cases hg
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .pi2 dx₁ dy₁ ds₁ df₁ dg₁, .pi2 dx₂ dy₂ ds₂ df₂ dg₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      have hs := denOb_unique ds₁ ds₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      rcases denMor_unique dg₁ dg₂ with ⟨_, _, hg⟩
      subst hx; subst hy; subst hs
      cases hf; cases hg
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .fib hEq₁ dx₁ dy₁ ds₁ dz₁ df₁ dg₁ du₁ dv₁,
        .fib hEq₂ dx₂ dy₂ ds₂ dz₂ df₂ dg₂ du₂ dv₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      have hs := denOb_unique ds₁ ds₂
      have hz := denOb_unique dz₁ dz₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      rcases denMor_unique dg₁ dg₂ with ⟨_, _, hg⟩
      rcases denMor_unique du₁ du₂ with ⟨_, _, hu⟩
      rcases denMor_unique dv₁ dv₂ with ⟨_, _, hv⟩
      subst hx; subst hy; subst hs; subst hz
      cases hf; cases hg; cases hu; cases hv
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .eval dx₁ dy₁, .eval dx₂ dy₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      subst hx; subst hy
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .curry dx₁ dy₁ dz₁ df₁, .curry dx₂ dy₂ dz₂ df₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      have hz := denOb_unique dz₁ dz₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      subst hx; subst hy; subst hz
      cases hf
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .zero, .zero => ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .suc, .suc => ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .natRec dx₁ dz₁ ds₁, .natRec dx₂ dz₂ ds₂ => by
      have hx := denOb_unique dx₁ dx₂
      rcases denMor_unique dz₁ dz₂ with ⟨_, _, hz⟩
      rcases denMor_unique ds₁ ds₂ with ⟨_, _, hs⟩
      subst hx
      cases hz; cases hs
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .true, .true => ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .chi hm₁ dx₁ dy₁ df₁, .chi hm₂ dx₂ dy₂ df₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      subst hx; subst hy
      cases hf
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .omega hm₁ dx₁ dy₁ df₁, .omega hm₂ dx₂ dy₂ df₂ => by
      have hx := denOb_unique dx₁ dx₂
      have hy := denOb_unique dy₁ dy₂
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      subst hx; subst hy
      cases hf
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .im da₁ db₁ dp₁, .im da₂ db₂ dp₂ => by
      have ha := denOb_unique da₁ da₂
      have hb := denOb_unique db₁ db₂
      rcases denMor_unique dp₁ dp₂ with ⟨_, _, hp⟩
      subst ha; subst hb
      cases hp
      exact ⟨rfl, rfl, HEq.rfl⟩
    | _, _, _, _, _, _, _, .imDescParam hR₁ dp₁ da₁ db₁ dz₁ dmp₁ df₁,
        .imDescParam hR₂ dp₂ da₂ db₂ dz₂ dmp₂ df₂ => by
      have hP := denOb_unique dp₁ dp₂
      have hA := denOb_unique da₁ da₂
      have hB := denOb_unique db₁ db₂
      have hZ := denOb_unique dz₁ dz₂
      rcases denMor_unique dmp₁ dmp₂ with ⟨_, _, hp⟩
      rcases denMor_unique df₁ df₂ with ⟨_, _, hf⟩
      subst hP; subst hA; subst hB; subst hZ
      cases hp; cases hf
      exact ⟨rfl, rfl, HEq.rfl⟩
end

theorem denMor_unique_eq {m : RawMor} {X' Y' : E.Obj} {m₁ m₂ : E.Hom X' Y'}
    (d₁ : DenMor T m X' Y' m₁) (d₂ : DenMor T m X' Y' m₂) : m₁ = m₂ :=
  eq_of_heq (denMor_unique T d₁ d₂).2.2

-- ============================================================
-- 3. Forward lemmas for compound syntactic macros
-- ============================================================

theorem denOb_rawProd {X Y : RawOb} {X' Y' : E.Obj}
    (dx : DenOb T X X') (dy : DenOb T Y Y') :
    DenOb T (rawProd X Y) (T.prod X' Y') :=
  DenOb.fib dx dy DenOb.top (DenMor.bang dx) (DenMor.bang dy)

theorem denMor_rawPi1Prod {X Y : RawOb} {X' Y' : E.Obj}
    (dx : DenOb T X X') (dy : DenOb T Y Y') :
    DenMor T (.pi1 X Y .top (.bang X) (.bang Y)) (T.prod X' Y') X' (T.fst (X := X') (Y := Y')) :=
  DenMor.pi1 dx dy DenOb.top (DenMor.bang dx) (DenMor.bang dy)

theorem denMor_rawPi2Prod {X Y : RawOb} {X' Y' : E.Obj}
    (dx : DenOb T X X') (dy : DenOb T Y Y') :
    DenMor T (.pi2 X Y .top (.bang X) (.bang Y)) (T.prod X' Y') Y' (T.snd (X := X') (Y := Y')) :=
  DenMor.pi2 dx dy DenOb.top (DenMor.bang dx) (DenMor.bang dy)

theorem denMor_rawPair {Z X Y : RawOb} {u v : RawMor} {Z' X' Y' : E.Obj}
    {u' : E.Hom Z' X'} {v' : E.Hom Z' Y'}
    (dz : DenOb T Z Z') (dx : DenOb T X X') (dy : DenOb T Y Y')
    (du : DenMor T u Z' X' u') (dv : DenMor T v Z' Y' v') :
    DenMor T (rawPair Z X Y u v) Z' (T.prod X' Y') (T.pair u' v') :=
  DenMor.fib _ dx dy DenOb.top dz (DenMor.bang dx) (DenMor.bang dy) du dv

theorem denMor_rawDiag {X : RawOb} {X' : E.Obj} (dx : DenOb T X X') :
    DenMor T (rawDiag X) X' (T.prod X' X') (T.diag X') :=
  denMor_rawPair T dx dx dx (DenMor.id dx) (DenMor.id dx)

theorem denMor_rawProdMap {P₁ Q₁ P₂ Q₂ : RawOb} {u v : RawMor}
    {P₁' Q₁' P₂' Q₂' : E.Obj} {u' : E.Hom P₁' P₂'} {v' : E.Hom Q₁' Q₂'}
    (dp₁ : DenOb T P₁ P₁') (dq₁ : DenOb T Q₁ Q₁')
    (dp₂ : DenOb T P₂ P₂') (dq₂ : DenOb T Q₂ Q₂')
    (du : DenMor T u P₁' P₂' u') (dv : DenMor T v Q₁' Q₂' v') :
    DenMor T (rawProdMap P₁ Q₁ P₂ Q₂ u v)
      (T.prod P₁' Q₁') (T.prod P₂' Q₂') (T.prodMap u' v') :=
  denMor_rawPair T (denOb_rawProd T dp₁ dq₁) dp₂ dq₂
    (DenMor.comp (denOb_rawProd T dp₁ dq₁) dp₁ dp₂ du (denMor_rawPi1Prod T dp₁ dq₁))
    (DenMor.comp (denOb_rawProd T dp₁ dq₁) dq₁ dq₂ dv (denMor_rawPi2Prod T dp₁ dq₁))

theorem denOb_rawImComp {A B : RawOb} {p : RawMor} {A' B' : E.Obj} {p' : E.Hom A' B'}
    (da : DenOb T A A') (db : DenOb T B B') (dp : DenMor T p A' B' p') :
    DenOb T (rawImComp A B p) (T.imComp p') :=
  DenOb.fib db DenOb.top DenOb.omega (DenMor.im da db dp) DenMor.true

theorem denMor_rawImLift {A B : RawOb} {p : RawMor} {A' B' : E.Obj} {p' : E.Hom A' B'}
    (da : DenOb T A A') (db : DenOb T B B') (dp : DenMor T p A' B' p') :
    DenMor T (rawImLift A B p) A' (T.imComp p') (T.imLift p') :=
  DenMor.fib _ db DenOb.top DenOb.omega da (DenMor.im da db dp) DenMor.true dp (DenMor.bang da)

theorem denMor_rawImParamMap {P A B : RawOb} {p : RawMor}
    {P' A' B' : E.Obj} {p' : E.Hom A' B'}
    (dP : DenOb T P P') (da : DenOb T A A') (db : DenOb T B B') (dp : DenMor T p A' B' p') :
    DenMor T (rawImParamMap P A B p)
      (T.prod P' A') (T.prod P' (T.imComp p')) (T.imParamMap P' p') :=
  denMor_rawProdMap T dP da dP (denOb_rawImComp T da db dp) (DenMor.id dP)
    (denMor_rawImLift T da db dp)

private theorem prodMap_curry_eq {Z' X' Y' : E.Obj} (g' : E.Hom Z' (T.exp Y' X')) :
    T.pbLift (T.bang (T.exp Y' X')) (T.bang X')
      (E.comp g' (T.fst (X := Z') (Y := X'))) (T.snd (X := Z') (Y := X'))
      ((T.bang_unique _).trans (T.bang_unique _).symm) =
      T.prodMap g' (E.id X') :=
  T.pair_unique
    (by rw [T.pbLift_fst, T.prodMap_fst])
    (by rw [T.pbLift_snd, T.prodMap_snd, E.id_comp])

-- ============================================================
-- 4. Simultaneous soundness theorem for all pure syntax
-- ============================================================

mutual
  theorem wfOb_denotes :
      {X : RawOb} → WfOb X → X.isPure = true → ∃ X' : E.Obj, DenOb T X X'
    | .top, .top, _ => ⟨T.top, DenOb.top⟩
    | .nat, .nat, _ => ⟨T.nat, DenOb.nat⟩
    | .omega, .omega, _ => ⟨T.omega, DenOb.omega⟩
    | .exp Y X, .exp hy hx, hp => by
      simp only [RawOb.isPure, Bool.and_eq_true] at hp
      rcases wfOb_denotes hy hp.1 with ⟨Y', dy⟩
      rcases wfOb_denotes hx hp.2 with ⟨X', dx⟩
      exact ⟨T.exp Y' X', DenOb.exp dy dx⟩
    | .fib X Y S f g, .fib hx hy hs hf hg, hp => by
      simp only [RawOb.isPure, Bool.and_eq_true] at hp
      rcases wfOb_denotes hx hp.1.1.1.1 with ⟨X', dx⟩
      rcases wfOb_denotes hy hp.1.1.1.2 with ⟨Y', dy⟩
      rcases wfOb_denotes hs hp.1.1.2 with ⟨S', ds⟩
      rcases wfMor_denotes hf hp.1.2 with ⟨_, _, f', df⟩
      rcases wfMor_denotes hg hp.2 with ⟨_, _, g', dg⟩
      have hXeq := denOb_unique T dx df.1
      have hYeq := denOb_unique T dy dg.1
      have hSeq₁ := denOb_unique T ds df.2.1
      have hSeq₂ := denOb_unique T ds dg.2.1
      subst hXeq; subst hYeq
      have df' : DenMor T f X' S' (hSeq₁ ▸ f') := by cases hSeq₁; exact df.2.2
      have dg' : DenMor T g Y' S' (hSeq₂ ▸ g') := by cases hSeq₂; exact dg.2.2
      exact ⟨T.pb (hSeq₁ ▸ f') (hSeq₂ ▸ g'), DenOb.fib dx dy ds df' dg'⟩

  theorem wfMor_denotes :
      {m : RawMor} → {X Y : RawOb} → WfMor m X Y → m.isPure = true →
        ∃ (X' Y' : E.Obj) (m' : E.Hom X' Y'), DenOb T X X' ∧ DenOb T Y Y' ∧ DenMor T m X' Y' m'
    | _, _, _, .id hx, hp => by
      simp only [RawMor.isPure] at hp
      rcases wfOb_denotes hx hp with ⟨X', dx⟩
      exact ⟨X', X', E.id X', dx, dx, DenMor.id dx⟩
    | _, _, _, .comp hf hg, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hf hp.1.2 with ⟨Y'₁, Z', f', dy₁, dz, df⟩
      rcases wfMor_denotes hg hp.2 with ⟨X', Y'₂, g', dx, dy₂, dg⟩
      have hy := denOb_unique T dy₂ dy₁
      subst hy
      exact ⟨X', Z', E.comp f' g', dx, dz, DenMor.comp dx dy₂ dz df dg⟩
    | _, _, _, .bang hx, hp => by
      simp only [RawMor.isPure] at hp
      rcases wfOb_denotes hx hp with ⟨X', dx⟩
      exact ⟨X', T.top, T.bang X', dx, DenOb.top, DenMor.bang dx⟩
    | _, _, _, .pi1 hf hg, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hf hp.1.2 with ⟨X', S'₁, f', dx, ds₁, df⟩
      rcases wfMor_denotes hg hp.2 with ⟨Y', S'₂, g', dy, ds₂, dg⟩
      have hs := denOb_unique T ds₂ ds₁
      subst hs
      exact ⟨T.pb f' g', X', T.pbFst f' g', DenOb.fib dx dy ds₂ df dg, dx,
        DenMor.pi1 dx dy ds₂ df dg⟩
    | _, _, _, .pi2 hf hg, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hf hp.1.2 with ⟨X', S'₁, f', dx, ds₁, df⟩
      rcases wfMor_denotes hg hp.2 with ⟨Y', S'₂, g', dy, ds₂, dg⟩
      have hs := denOb_unique T ds₂ ds₁
      subst hs
      exact ⟨T.pb f' g', Y', T.pbSnd f' g', DenOb.fib dx dy ds₂ df dg, dy,
        DenMor.pi2 dx dy ds₂ df dg⟩
    | _, _, _, .fib hf hg hu hv hpf, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hf hp.1.1.1.1.2 with ⟨X'₁, S'₁, f', dx₁, ds₁, df⟩
      rcases wfMor_denotes hg hp.1.1.1.2 with ⟨Y'₁, S'₂, g', dy₁, ds₂, dg⟩
      rcases wfMor_denotes hu hp.1.1.2 with ⟨Z'₁, X'₂, u', dz₁, dx₂, du⟩
      rcases wfMor_denotes hv hp.1.2 with ⟨Z'₂, Y'₂, v', dz₂, dy₂, dv⟩
      have hx := denOb_unique T dx₂ dx₁
      have hy := denOb_unique T dy₂ dy₁
      have hs := denOb_unique T ds₂ ds₁
      have hz := denOb_unique T dz₂ dz₁
      cases hx; cases hy; cases hs; cases hz
      have hEq : E.comp f' u' = E.comp g' v' := by
        rcases wfProof_sound hpf hp.2 with ⟨_, _, mEq, _, _, dL, dR⟩
        rcases denMor_unique T dL (DenMor.comp dz₁ dx₁ ds₁ df du) with ⟨hX', hS', hmL⟩
        rcases denMor_unique T dR (DenMor.comp dz₁ dy₁ ds₁ dg dv) with ⟨_, _, hmR⟩
        cases hX'; cases hS'
        exact (eq_of_heq hmL).symm.trans (eq_of_heq hmR)
      exact ⟨Z'₁, T.pb f' g', T.pbLift f' g' u' v' hEq,
        dz₁, DenOb.fib dx₁ dy₁ ds₁ df dg, DenMor.fib hEq dx₁ dy₁ ds₁ dz₁ df dg du dv⟩
    | _, _, _, .eval hx hy, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfOb_denotes hx hp.1 with ⟨X', dx⟩
      rcases wfOb_denotes hy hp.2 with ⟨Y', dy⟩
      exact ⟨T.prod (T.exp Y' X') X', Y', T.eval,
        denOb_rawProd T (DenOb.exp dy dx) dx, dy, DenMor.eval dx dy⟩
    | _, _, _, .curry hx hy hz hf, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfOb_denotes hx hp.1.1.1 with ⟨X', dx⟩
      rcases wfOb_denotes hy hp.1.1.2 with ⟨Y', dy⟩
      rcases wfOb_denotes hz hp.1.2 with ⟨Z', dz⟩
      rcases wfMor_denotes hf hp.2 with ⟨P', Y'₂, f', dp, dy₂, df⟩
      have hP : P' = T.prod Z' X' := denOb_unique T dp (denOb_rawProd T dz dx)
      have hY : Y'₂ = Y' := denOb_unique T dy₂ dy
      subst hP; cases hY
      exact ⟨Z', T.exp Y' X', T.curry f', dz, DenOb.exp dy dx, DenMor.curry dx dy dz df⟩
    | _, _, _, .zero, _ => ⟨T.top, T.nat, T.zero, DenOb.top, DenOb.nat, DenMor.zero⟩
    | _, _, _, .suc, _ => ⟨T.nat, T.nat, T.suc, DenOb.nat, DenOb.nat, DenMor.suc⟩
    | _, _, _, .natRec hz hs, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hz hp.1.2 with ⟨T', X'₁, z', dt, dx₁, dz⟩
      rcases wfMor_denotes hs hp.2 with ⟨X'₂, X'₃, s', dx₂, dx₃, ds⟩
      have ht : T' = T.top := denOb_unique T dt DenOb.top
      have hx2 : X'₂ = X'₁ := denOb_unique T dx₂ dx₁
      have hx3 : X'₃ = X'₁ := denOb_unique T dx₃ dx₁
      subst ht; cases hx2; cases hx3
      exact ⟨T.nat, X'₁, T.natRec z' s', DenOb.nat, dx₁, DenMor.natRec dx₁ dz ds⟩
    | _, _, _, .true, _ => ⟨T.top, T.omega, T.trueMor, DenOb.top, DenOb.omega, DenMor.true⟩
    | _, _, _, .chi hf hMonoPf, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hf hp.1.2 with ⟨X', Y', f', dx, dy, df⟩
      have hMonoEq : T.pbFst f' f' = T.pbSnd f' f' := by
        rcases wfProof_sound hMonoPf hp.2 with ⟨_, _, mEq, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.pi1 dx dx dy df df) with ⟨hA1, hB1, hm1⟩
        rcases denMor_unique T d2 (DenMor.pi2 dx dx dy df df) with ⟨_, _, hm2⟩
        cases hA1; cases hB1
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hMono : IsMono f' :=
        (isMono_iff_kernelPair_eq (T.pb_isPullback f' f')).mpr hMonoEq
      exact ⟨Y', T.omega, T.chi f' hMono, dy, DenOb.omega, DenMor.chi hMono dx dy df⟩
    | _, _, _, .omega hf hMonoPf, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hf hp.1.2 with ⟨X', Y', f', dx, dy, df⟩
      have hMonoEq : T.pbFst f' f' = T.pbSnd f' f' := by
        rcases wfProof_sound hMonoPf hp.2 with ⟨_, _, mEq, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.pi1 dx dx dy df df) with ⟨hA1, hB1, hm1⟩
        rcases denMor_unique T d2 (DenMor.pi2 dx dx dy df df) with ⟨_, _, hm2⟩
        cases hA1; cases hB1
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hMono : IsMono f' :=
        (isMono_iff_kernelPair_eq (T.pb_isPullback f' f')).mpr hMonoEq
      exact ⟨T.pb (T.chi f' hMono) T.trueMor, X', T.omegaLift f' hMono,
        DenOb.fib dy DenOb.top DenOb.omega (DenMor.chi hMono dx dy df) DenMor.true,
        dx, DenMor.omega hMono dx dy df⟩
    | _, _, _, .im hpMor, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfMor_denotes hpMor hp.2 with ⟨A', B', p', da, db, dp⟩
      exact ⟨B', T.omega, T.im p', db, DenOb.omega, DenMor.im da db dp⟩
    | _, _, _, .imDescParam hP hZ hpMor hf hResp, hp => by
      simp only [RawMor.isPure, Bool.and_eq_true] at hp
      rcases wfOb_denotes hP hp.1.1.1.1.1.1 with ⟨P', dP⟩
      rcases wfOb_denotes hZ hp.1.1.1.2 with ⟨Z', dZ⟩
      rcases wfMor_denotes hpMor hp.1.1.2 with ⟨A', B', p', da, db, dp⟩
      rcases wfMor_denotes hf hp.1.2 with ⟨PA', Z'₂, f', dpa, dz₂, df⟩
      have hPA : PA' = T.prod P' A' := denOb_unique T dpa (denOb_rawProd T dP da)
      have hZeq : Z'₂ = Z' := denOb_unique T dz₂ dZ
      subst hPA; cases hZeq
      let K' := T.pb p' p'
      have dK : DenOb T (.fib _ _ _ _ _) K' := DenOb.fib da da db dp dp
      have dPK : DenOb T (rawProd _ _) (T.prod P' K') := denOb_rawProd T dP dK
      have dL : DenMor T _ (T.prod P' K') Z'
          (E.comp f' (T.prodMap (E.id P') (T.pbFst p' p'))) :=
        DenMor.comp dPK (denOb_rawProd T dP da) dZ df
          (denMor_rawProdMap T dP dK dP da (DenMor.id dP) (DenMor.pi1 da da db dp dp))
      have dR : DenMor T _ (T.prod P' K') Z'
          (E.comp f' (T.prodMap (E.id P') (T.pbSnd p' p'))) :=
        DenMor.comp dPK (denOb_rawProd T dP da) dZ df
          (denMor_rawProdMap T dP dK dP da (DenMor.id dP) (DenMor.pi2 da da db dp dp))
      have hResp' : E.comp f' (T.prodMap (E.id P') (T.pbFst p' p')) =
          E.comp f' (T.prodMap (E.id P') (T.pbSnd p' p')) := by
        rcases wfProof_sound hResp hp.2 with ⟨_, _, mResp, _, _, dL0, dR0⟩
        rcases denMor_unique T dL0 dL with ⟨h1, h2, hL⟩
        rcases denMor_unique T dR0 dR with ⟨_, _, hR⟩
        cases h1; cases h2
        exact (eq_of_heq hL).symm.trans (eq_of_heq hR)
      exact ⟨T.prod P' (T.imComp p'), Z', T.imDescParam p' f' hResp',
        denOb_rawProd T dP (denOb_rawImComp T da db dp), dZ,
        DenMor.imDescParam hResp' dP da db dZ dp df⟩

  theorem wfProof_sound :
      {p : RawProof} → {X Y : RawOb} → {f g : RawMor} →
        WfProof p X Y f g → p.isPure = true →
        ∃ (X' Y' : E.Obj) (m' : E.Hom X' Y'),
          DenOb T X X' ∧ DenOb T Y Y' ∧ DenMor T f X' Y' m' ∧ DenMor T g X' Y' m'
    | _, _, _, _, _, .refl hf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.2 with ⟨X', Y', f', dx, dy, df⟩
      exact ⟨X', Y', f', dx, dy, df, df⟩
    | _, _, _, _, _, .sym hp, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfProof_sound hp hPure.2 with ⟨X', Y', m', dx, dy, df, dg⟩
      exact ⟨X', Y', m', dx, dy, dg, df⟩
    | _, _, _, _, _, .trans hp hq, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfProof_sound hp hPure.1.2 with ⟨X'₁, Y'₁, m₁, dx₁, dy₁, df₁, dg₁⟩
      rcases wfProof_sound hq hPure.2 with ⟨X'₂, Y'₂, m₂, dx₂, dy₂, dg₂, dh₂⟩
      rcases denMor_unique T dg₁ dg₂ with ⟨hX, hY, hm⟩
      subst hX; subst hY; cases hm
      exact ⟨X'₁, Y'₁, m₁, dx₁, dy₁, df₁, dh₂⟩
    | _, _, _, _, _, .cong hp hq, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfProof_sound hp hPure.1.2 with ⟨Y'₁, Z', mf, dy₁, dz, df₁, df₂⟩
      rcases wfProof_sound hq hPure.2 with ⟨X', Y'₂, mg, dx, dy₂, dg₁, dg₂⟩
      have hy := denOb_unique T dy₂ dy₁
      subst hy
      exact ⟨X', Z', E.comp mf mg, dx, dz,
        DenMor.comp dx dy₂ dz df₁ dg₁, DenMor.comp dx dy₂ dz df₂ dg₂⟩
    | _, _, _, _, _, .ass hf hg hh, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.1.2 with ⟨Z', U', f', dz, du, df⟩
      rcases wfMor_denotes hg hPure.1.2 with ⟨Y', Z'₂, g', dy, dz₂, dg⟩
      rcases wfMor_denotes hh hPure.2 with ⟨X', Y'₂, h', dx, dy₂, dh⟩
      have hz := denOb_unique T dz₂ dz
      have hy := denOb_unique T dy₂ dy
      subst hz; subst hy
      have dL : DenMor T _ X' U' (E.comp (E.comp f' g') h') :=
        DenMor.comp dx dy₂ du (DenMor.comp dy₂ dz₂ du df dg) dh
      have dR : DenMor T _ X' U' (E.comp f' (E.comp g' h')) :=
        DenMor.comp dx dz₂ du df (DenMor.comp dx dy₂ dz₂ dg dh)
      rw [E.assoc f' g' h'] at dL
      exact ⟨X', U', E.comp f' (E.comp g' h'), dx, du, dL, dR⟩
    | _, _, _, _, _, .leftId hf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.2 with ⟨X', Y', f', dx, dy, df⟩
      have dL : DenMor T _ X' Y' (E.comp (E.id Y') f') :=
        DenMor.comp dx dy dy (DenMor.id dy) df
      rw [E.id_comp f'] at dL
      exact ⟨X', Y', f', dx, dy, dL, df⟩
    | _, _, _, _, _, .rightId hf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.2 with ⟨X', Y', f', dx, dy, df⟩
      have dL : DenMor T _ X' Y' (E.comp f' (E.id X')) :=
        DenMor.comp dx dx dy df (DenMor.id dx)
      rw [E.comp_id f'] at dL
      exact ⟨X', Y', f', dx, dy, dL, df⟩
    | _, _, _, _, _, .term hf hg, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.2 with ⟨X'₁, T₁, f', dx₁, dt₁, df⟩
      rcases wfMor_denotes hg hPure.2 with ⟨X'₂, T₂, g', dx₂, dt₂, dg⟩
      have hx := denOb_unique T dx₂ dx₁
      have ht1 := denOb_unique T dt₁ DenOb.top
      have ht2 := denOb_unique T dt₂ DenOb.top
      cases hx; cases ht1; cases ht2
      have hEq : f' = g' := (T.bang_unique f').trans (T.bang_unique g').symm
      subst hEq
      exact ⟨X'₁, T.top, f', dx₁, DenOb.top, df, dg⟩
    | _, _, _, _, _, .pi1Pi2 hf hg, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.2 with ⟨X', S'₁, f', dx, ds₁, df⟩
      rcases wfMor_denotes hg hPure.2 with ⟨Y', S'₂, g', dy, ds₂, dg⟩
      have hs := denOb_unique T ds₂ ds₁
      subst hs
      let P' := T.pb f' g'
      have dP : DenOb T (.fib _ _ _ _ _) P' := DenOb.fib dx dy ds₂ df dg
      have dL : DenMor T _ P' S'₂ (E.comp f' (T.pbFst f' g')) :=
        DenMor.comp dP dx ds₂ df (DenMor.pi1 dx dy ds₂ df dg)
      have dR : DenMor T _ P' S'₂ (E.comp g' (T.pbSnd f' g')) :=
        DenMor.comp dP dy ds₂ dg (DenMor.pi2 dx dy ds₂ df dg)
      rw [T.pb_comm f' g'] at dL
      exact ⟨P', S'₂, E.comp g' (T.pbSnd f' g'), dP, ds₂, dL, dR⟩
    | _, _, _, _, _, .fib1 (p := p) hf hg hu hv hpf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.1.1.1.2 with ⟨X'₁, S'₁, f', dx₁, ds₁, df⟩
      rcases wfMor_denotes hg hPure.1.1.1.2 with ⟨Y'₁, S'₂, g', dy₁, ds₂, dg⟩
      rcases wfMor_denotes hu hPure.1.1.2 with ⟨Z'₁, X'₂, u', dz₁, dx₂, du⟩
      rcases wfMor_denotes hv hPure.1.2 with ⟨Z'₂, Y'₂, v', dz₂, dy₂, dv⟩
      have hx := denOb_unique T dx₂ dx₁
      have hy := denOb_unique T dy₂ dy₁
      have hs := denOb_unique T ds₂ ds₁
      have hz := denOb_unique T dz₂ dz₁
      cases hx; cases hy; cases hs; cases hz
      have hEq : E.comp f' u' = E.comp g' v' := by
        rcases wfProof_sound hpf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.comp dz₁ dx₁ ds₁ df du) with ⟨hA, hB, hm1⟩
        rcases denMor_unique T d2 (DenMor.comp dz₁ dy₁ ds₁ dg dv) with ⟨_, _, hm2⟩
        cases hA; cases hB
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have dL : DenMor T _ Z'₁ X'₁ (E.comp (T.pbFst f' g') (T.pbLift f' g' u' v' hEq)) :=
        DenMor.comp dz₁ (DenOb.fib dx₁ dy₁ ds₁ df dg) dx₁
          (DenMor.pi1 dx₁ dy₁ ds₁ df dg) (DenMor.fib (p := p) hEq dx₁ dy₁ ds₁ dz₁ df dg du dv)
      rw [T.pbLift_fst f' g' u' v' hEq] at dL
      exact ⟨Z'₁, X'₁, u', dz₁, dx₁, dL, du⟩
    | _, _, _, _, _, .fib2 (p := p) hf hg hu hv hpf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.1.1.1.2 with ⟨X'₁, S'₁, f', dx₁, ds₁, df⟩
      rcases wfMor_denotes hg hPure.1.1.1.2 with ⟨Y'₁, S'₂, g', dy₁, ds₂, dg⟩
      rcases wfMor_denotes hu hPure.1.1.2 with ⟨Z'₁, X'₂, u', dz₁, dx₂, du⟩
      rcases wfMor_denotes hv hPure.1.2 with ⟨Z'₂, Y'₂, v', dz₂, dy₂, dv⟩
      have hx := denOb_unique T dx₂ dx₁
      have hy := denOb_unique T dy₂ dy₁
      have hs := denOb_unique T ds₂ ds₁
      have hz := denOb_unique T dz₂ dz₁
      cases hx; cases hy; cases hs; cases hz
      have hEq : E.comp f' u' = E.comp g' v' := by
        rcases wfProof_sound hpf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.comp dz₁ dx₁ ds₁ df du) with ⟨hA, hB, hm1⟩
        rcases denMor_unique T d2 (DenMor.comp dz₁ dy₁ ds₁ dg dv) with ⟨_, _, hm2⟩
        cases hA; cases hB
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have dL : DenMor T _ Z'₁ Y'₁ (E.comp (T.pbSnd f' g') (T.pbLift f' g' u' v' hEq)) :=
        DenMor.comp dz₁ (DenOb.fib dx₁ dy₁ ds₁ df dg) dy₁
          (DenMor.pi2 dx₁ dy₁ ds₁ df dg) (DenMor.fib (p := p) hEq dx₁ dy₁ ds₁ dz₁ df dg du dv)
      rw [T.pbLift_snd f' g' u' v' hEq] at dL
      exact ⟨Z'₁, Y'₁, v', dz₁, dy₁, dL, dv⟩
    | _, _, _, _, _, .fibUnique hf hg ha hb hp₁ hp₂, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.1.1.1.1.2 with ⟨X'₁, S'₁, f', dx₁, ds₁, df⟩
      rcases wfMor_denotes hg hPure.1.1.1.1.2 with ⟨Y'₁, S'₂, g', dy₁, ds₂, dg⟩
      rcases wfMor_denotes ha hPure.1.1.1.2 with ⟨Z'₁, P₁, a', dz₁, dp₁, da⟩
      rcases wfMor_denotes hb hPure.1.1.2 with ⟨Z'₂, P₂, b', dz₂, dp₂, db⟩
      have hs := denOb_unique T ds₂ ds₁
      cases hs
      have dP : DenOb T (.fib _ _ _ _ _) (T.pb f' g') := DenOb.fib dx₁ dy₁ ds₁ df dg
      have hP1 := denOb_unique T dp₁ dP
      have hP2 := denOb_unique T dp₂ dP
      have hz := denOb_unique T dz₂ dz₁
      cases hP1; cases hP2; cases hz
      have h1Eq : E.comp (T.pbFst f' g') a' = E.comp (T.pbFst f' g') b' := by
        rcases wfProof_sound hp₁ hPure.1.2 with ⟨_, _, m₁, _, _, d1a, d1b⟩
        rcases denMor_unique T d1a (DenMor.comp dz₁ dP dx₁ (DenMor.pi1 dx₁ dy₁ ds₁ df dg) da) with
          ⟨hA1, hB1, hm1a⟩
        rcases denMor_unique T d1b (DenMor.comp dz₁ dP dx₁ (DenMor.pi1 dx₁ dy₁ ds₁ df dg) db) with
          ⟨_, _, hm1b⟩
        cases hA1; cases hB1
        exact (eq_of_heq hm1a).symm.trans (eq_of_heq hm1b)
      have h2Eq : E.comp (T.pbSnd f' g') a' = E.comp (T.pbSnd f' g') b' := by
        rcases wfProof_sound hp₂ hPure.2 with ⟨_, _, m₂, _, _, d2a, d2b⟩
        rcases denMor_unique T d2a (DenMor.comp dz₁ dP dy₁ (DenMor.pi2 dx₁ dy₁ ds₁ df dg) da) with
          ⟨hA2, hB2, hm2a⟩
        rcases denMor_unique T d2b (DenMor.comp dz₁ dP dy₁ (DenMor.pi2 dx₁ dy₁ ds₁ df dg) db) with
          ⟨_, _, hm2b⟩
        cases hA2; cases hB2
        exact (eq_of_heq hm2a).symm.trans (eq_of_heq hm2b)
      have hEq : a' = b' := T.pbLift_unique f' g' h1Eq h2Eq
      subst hEq
      exact ⟨Z'₁, T.pb f' g', a', dz₁, dP, da, db⟩
    | _, _, _, _, _, .curryEval (q := q) hx hy hz hf hq, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfOb_denotes hx hPure.1.1.1.1 with ⟨X', dx⟩
      rcases wfOb_denotes hy hPure.1.1.1.2 with ⟨Y', dy⟩
      rcases wfOb_denotes hz hPure.1.1.2 with ⟨Z', dz⟩
      rcases wfMor_denotes hf hPure.1.2 with ⟨P', Y'₂, f', dp, dy₂, df⟩
      have hP := denOb_unique T dp (denOb_rawProd T dz dx)
      have hY := denOb_unique T dy₂ dy
      subst hP; cases hY
      have dProdZX := denOb_rawProd T dz dx
      have dCurry := DenMor.curry dx dy dz df
      have dFst := denMor_rawPi1Prod T dz dx
      have dSnd := denMor_rawPi2Prod T dz dx
      have hEqQ : E.comp (T.bang (T.exp Y' X')) (E.comp (T.curry f') (T.fst (X := Z') (Y := X'))) =
          E.comp (T.bang X') (T.snd (X := Z') (Y := X')) :=
        (T.bang_unique _).trans (T.bang_unique _).symm
      have dFib : DenMor T _ (T.prod Z' X') (T.prod (T.exp Y' X') X')
          (T.pbLift (T.bang (T.exp Y' X')) (T.bang X')
            (E.comp (T.curry f') (T.fst (X := Z') (Y := X'))) (T.snd (X := Z') (Y := X')) hEqQ) :=
        DenMor.fib (p := q) hEqQ (DenOb.exp dy dx) dx DenOb.top dProdZX
          (DenMor.bang (DenOb.exp dy dx)) (DenMor.bang dx)
          (DenMor.comp dProdZX dz (DenOb.exp dy dx) dCurry dFst) dSnd
      rw [prodMap_curry_eq T (T.curry f')] at dFib
      have dL := DenMor.comp dProdZX (denOb_rawProd T (DenOb.exp dy dx) dx) dy
        (DenMor.eval dx dy) dFib
      rw [T.curry_eval f'] at dL
      exact ⟨T.prod Z' X', Y', f', dProdZX, dy, dL, df⟩
    | _, _, _, _, _, .curryUnique (q := q) hx hy hz hf hg hq hp, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfOb_denotes hx hPure.1.1.1.1.1.1 with ⟨X', dx⟩
      rcases wfOb_denotes hy hPure.1.1.1.1.1.2 with ⟨Y', dy⟩
      rcases wfOb_denotes hz hPure.1.1.1.1.2 with ⟨Z', dz⟩
      rcases wfMor_denotes hf hPure.1.1.1.2 with ⟨P', Y'₂, f', dp, dy₂, df⟩
      rcases wfMor_denotes hg hPure.1.1.2 with ⟨Z'₂, E', g', dz₂, de, dg⟩
      have dProdZX := denOb_rawProd T dz dx
      have hP := denOb_unique T dp dProdZX
      have hY := denOb_unique T dy₂ dy
      have hZ := denOb_unique T dz₂ dz
      have hE := denOb_unique T de (DenOb.exp dy dx)
      subst hP; cases hY; cases hZ; subst hE
      have hEqQ : E.comp (T.bang (T.exp Y' X')) (E.comp g' (T.fst (X := Z') (Y := X'))) =
          E.comp (T.bang X') (T.snd (X := Z') (Y := X')) :=
        (T.bang_unique _).trans (T.bang_unique _).symm
      have dFib : DenMor T _ (T.prod Z' X') (T.prod (T.exp Y' X') X')
          (T.pbLift (T.bang (T.exp Y' X')) (T.bang X')
            (E.comp g' (T.fst (X := Z') (Y := X'))) (T.snd (X := Z') (Y := X')) hEqQ) :=
        DenMor.fib (p := q) hEqQ (DenOb.exp dy dx) dx DenOb.top dProdZX
          (DenMor.bang (DenOb.exp dy dx)) (DenMor.bang dx)
          (DenMor.comp dProdZX dz (DenOb.exp dy dx) dg (denMor_rawPi1Prod T dz dx))
          (denMor_rawPi2Prod T dz dx)
      rw [prodMap_curry_eq T g'] at dFib
      have dEvalG := DenMor.comp dProdZX (denOb_rawProd T (DenOb.exp dy dx) dx) dy
        (DenMor.eval dx dy) dFib
      have hEvalEq : E.comp (T.eval (X := X') (Y := Y')) (T.prodMap g' (E.id X')) = f' := by
        rcases wfProof_sound hp hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 dEvalG with ⟨hA1, hB1, hm1⟩
        rcases denMor_unique T d2 df with ⟨_, _, hm2⟩
        cases hA1; cases hB1
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hG : g' = T.curry f' := T.curry_unique hEvalEq
      exact ⟨Z', T.exp Y' X', g', dz, DenOb.exp dy dx, dg,
        by rw [hG]; exact DenMor.curry dx dy dz df⟩
    | _, _, _, _, _, .recZ hz hs, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hz hPure.1.2 with ⟨T', X'₁, z', dt, dx₁, dz⟩
      rcases wfMor_denotes hs hPure.2 with ⟨X'₂, X'₃, s', dx₂, dx₃, ds⟩
      have ht := denOb_unique T dt DenOb.top
      have hx2 := denOb_unique T dx₂ dx₁
      have hx3 := denOb_unique T dx₃ dx₁
      subst ht; cases hx2; cases hx3
      have dL : DenMor T _ T.top X'₁ (E.comp (T.natRec z' s') T.zero) :=
        DenMor.comp DenOb.top DenOb.nat dx₁ (DenMor.natRec dx₁ dz ds) DenMor.zero
      rw [T.natRec_zero z' s'] at dL
      exact ⟨T.top, X'₁, z', DenOb.top, dx₁, dL, dz⟩
    | _, _, _, _, _, .recS hz hs, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hz hPure.1.2 with ⟨T', X'₁, z', dt, dx₁, dz⟩
      rcases wfMor_denotes hs hPure.2 with ⟨X'₂, X'₃, s', dx₂, dx₃, ds⟩
      have ht := denOb_unique T dt DenOb.top
      have hx2 := denOb_unique T dx₂ dx₁
      have hx3 := denOb_unique T dx₃ dx₁
      subst ht; cases hx2; cases hx3
      have dL : DenMor T _ T.nat X'₁ (E.comp (T.natRec z' s') T.suc) :=
        DenMor.comp DenOb.nat DenOb.nat dx₁ (DenMor.natRec dx₁ dz ds) DenMor.suc
      have dR : DenMor T _ T.nat X'₁ (E.comp s' (T.natRec z' s')) :=
        DenMor.comp DenOb.nat dx₁ dx₁ ds (DenMor.natRec dx₁ dz ds)
      rw [T.natRec_suc z' s'] at dL
      exact ⟨T.nat, X'₁, E.comp s' (T.natRec z' s'), DenOb.nat, dx₁, dL, dR⟩
    | _, _, _, _, _, .recUnique hz hs hf hpz hps, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hz hPure.1.1.1.1.2 with ⟨T', X'₁, z', dt, dx₁, dz⟩
      rcases wfMor_denotes hs hPure.1.1.1.2 with ⟨X'₂, X'₃, s', dx₂, dx₃, ds⟩
      rcases wfMor_denotes hf hPure.1.1.2 with ⟨N', X'₄, f', dn, dx₄, df⟩
      have ht := denOb_unique T dt DenOb.top
      have hn := denOb_unique T dn DenOb.nat
      have hx2 := denOb_unique T dx₂ dx₁
      have hx3 := denOb_unique T dx₃ dx₁
      have hx4 := denOb_unique T dx₄ dx₁
      subst ht; subst hn; cases hx2; cases hx3; cases hx4
      have hEqZ : E.comp f' T.zero = z' := by
        rcases wfProof_sound hpz hPure.1.2 with ⟨_, _, _, _, _, dz1, dz2⟩
        rcases denMor_unique T dz1 (DenMor.comp DenOb.top DenOb.nat dx₁ df DenMor.zero) with
          ⟨hAz, hBz, hmz1⟩
        rcases denMor_unique T dz2 dz with ⟨_, _, hmz2⟩
        cases hAz; cases hBz
        exact (eq_of_heq hmz1).symm.trans (eq_of_heq hmz2)
      have hEqS : E.comp f' T.suc = E.comp s' f' := by
        rcases wfProof_sound hps hPure.2 with ⟨_, _, _, _, _, ds1, ds2⟩
        rcases denMor_unique T ds1 (DenMor.comp DenOb.nat DenOb.nat dx₁ df DenMor.suc) with
          ⟨hAs, hBs, hms1⟩
        rcases denMor_unique T ds2 (DenMor.comp DenOb.nat dx₁ dx₁ ds df) with ⟨_, _, hms2⟩
        cases hAs; cases hBs
        exact (eq_of_heq hms1).symm.trans (eq_of_heq hms2)
      have hfEq : f' = T.natRec z' s' := T.natRec_unique z' s' f' hEqZ hEqS
      exact ⟨T.nat, X'₁, f', DenOb.nat, dx₁, df, by rw [hfEq]; exact DenMor.natRec dx₁ dz ds⟩
    | _, _, _, _, _, .chiComm (mono := mono) hf hMonoPf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.2 with ⟨X', Y', f', dx, dy, df⟩
      have hMonoEq : T.pbFst f' f' = T.pbSnd f' f' := by
        rcases wfProof_sound hMonoPf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.pi1 dx dx dy df df) with ⟨hA, hB, hm1⟩
        rcases denMor_unique T d2 (DenMor.pi2 dx dx dy df df) with ⟨_, _, hm2⟩
        cases hA; cases hB
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hMono : IsMono f' :=
        (isMono_iff_kernelPair_eq (T.pb_isPullback f' f')).mpr hMonoEq
      have dL : DenMor T _ X' T.omega (E.comp (T.chi f' hMono) f') :=
        DenMor.comp dx dy DenOb.omega (DenMor.chi (mono := mono) hMono dx dy df) df
      have dR : DenMor T _ X' T.omega (E.comp T.trueMor (T.bang X')) :=
        DenMor.comp dx DenOb.top DenOb.omega DenMor.true (DenMor.bang dx)
      rw [T.chi_comm f' hMono] at dL
      exact ⟨X', T.omega, E.comp T.trueMor (T.bang X'), dx, DenOb.omega, dL, dR⟩
    | _, _, _, _, _, .omegaFactor (mono := mono) hf hMonoPf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.2 with ⟨X', Y', f', dx, dy, df⟩
      have hMonoEq : T.pbFst f' f' = T.pbSnd f' f' := by
        rcases wfProof_sound hMonoPf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.pi1 dx dx dy df df) with ⟨hA, hB, hm1⟩
        rcases denMor_unique T d2 (DenMor.pi2 dx dx dy df df) with ⟨_, _, hm2⟩
        cases hA; cases hB
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hMono : IsMono f' :=
        (isMono_iff_kernelPair_eq (T.pb_isPullback f' f')).mpr hMonoEq
      let dChi := DenMor.chi (mono := mono) hMono dx dy df
      let dDom : DenOb T (.fib _ .top .omega (.chi _ _ _ mono) .true) (T.pb (T.chi f' hMono) T.trueMor) :=
        DenOb.fib dy DenOb.top DenOb.omega dChi DenMor.true
      have dL : DenMor T _ (T.pb (T.chi f' hMono) T.trueMor) Y'
          (E.comp f' (T.omegaLift f' hMono)) :=
        DenMor.comp dDom dx dy df (DenMor.omega (mono := mono) hMono dx dy df)
      have dR : DenMor T _ (T.pb (T.chi f' hMono) T.trueMor) Y'
          (T.pbFst (T.chi f' hMono) T.trueMor) :=
        DenMor.pi1 dy DenOb.top DenOb.omega dChi DenMor.true
      rw [T.omegaLift_factor f' hMono] at dL
      exact ⟨T.pb (T.chi f' hMono) T.trueMor, Y', T.pbFst (T.chi f' hMono) T.trueMor,
        dDom, dy, dL, dR⟩
    | _, _, _, _, _, .chiUnique hf hg hu hv hp₁ hp₂, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hf hPure.1.1.1.1.1.2 with ⟨Y'₁, Ω₁, f', dy₁, dω₁, df⟩
      rcases wfMor_denotes hg hPure.1.1.1.1.2 with ⟨Y'₂, Ω₂, g', dy₂, dω₂, dg⟩
      rcases wfMor_denotes hu hPure.1.1.1.2 with ⟨Ff, Fg, u', dfF, dfG, du⟩
      rcases wfMor_denotes hv hPure.1.1.2 with ⟨Fg', Ff', v', dgG, dgF, dv⟩
      have hY := denOb_unique T dy₂ dy₁
      have hω1 := denOb_unique T dω₁ DenOb.omega
      have hω2 := denOb_unique T dω₂ DenOb.omega
      cases hY; subst hω1; subst hω2
      have dFibF : DenOb T (.fib _ .top .omega _ .true) (T.pb f' T.trueMor) :=
        DenOb.fib dy₁ DenOb.top DenOb.omega df DenMor.true
      have dFibG : DenOb T (.fib _ .top .omega _ .true) (T.pb g' T.trueMor) :=
        DenOb.fib dy₁ DenOb.top DenOb.omega dg DenMor.true
      have hFf := denOb_unique T dfF dFibF
      have hFg := denOb_unique T dfG dFibG
      have hFg' := denOb_unique T dgG dFibG
      have hFf' := denOb_unique T dgF dFibF
      subst hFf; subst hFg; subst hFg'; subst hFf'
      have dPiF := DenMor.pi1 dy₁ DenOb.top DenOb.omega df DenMor.true
      have dPiG := DenMor.pi1 dy₁ DenOb.top DenOb.omega dg DenMor.true
      have huEq : E.comp (T.pbFst g' T.trueMor) u' = T.pbFst f' T.trueMor := by
        rcases wfProof_sound hp₁ hPure.1.2 with ⟨_, _, _, _, _, d1a, d1b⟩
        rcases denMor_unique T d1a (DenMor.comp dFibF dFibG dy₁ dPiG du) with ⟨hA1, hB1, hm1a⟩
        rcases denMor_unique T d1b dPiF with ⟨_, _, hm1b⟩
        cases hA1; cases hB1
        exact (eq_of_heq hm1a).symm.trans (eq_of_heq hm1b)
      have hvEq : E.comp (T.pbFst f' T.trueMor) v' = T.pbFst g' T.trueMor := by
        rcases wfProof_sound hp₂ hPure.2 with ⟨_, _, _, _, _, d2a, d2b⟩
        rcases denMor_unique T d2a (DenMor.comp dFibG dFibF dy₁ dPiF dv) with ⟨hA2, hB2, hm2a⟩
        rcases denMor_unique T d2b dPiG with ⟨_, _, hm2b⟩
        cases hA2; cases hB2
        exact (eq_of_heq hm2a).symm.trans (eq_of_heq hm2b)
      have hFG : f' = g' := T.chi_eq_of_mutual_factor u' v' huEq hvEq
      exact ⟨Y'₁, T.omega, f', dy₁, DenOb.omega, df, by rw [hFG]; exact dg⟩
    | _, _, _, _, _, .imIntro hpMor, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hpMor hPure.2 with ⟨A', B', p', da, db, dp⟩
      have dL : DenMor T _ A' T.omega (E.comp (T.im p') p') :=
        DenMor.comp da db DenOb.omega (DenMor.im da db dp) dp
      have dR : DenMor T _ A' T.omega (E.comp T.trueMor (T.bang A')) :=
        DenMor.comp da DenOb.top DenOb.omega DenMor.true (DenMor.bang da)
      rw [T.im_intro p'] at dL
      exact ⟨A', T.omega, E.comp T.trueMor (T.bang A'), da, DenOb.omega, dL, dR⟩
    | _, _, _, _, _, .imElim hpMor hψ hpf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfMor_denotes hpMor hPure.1.1.2 with ⟨A', B', p', da, db, dp⟩
      rcases wfMor_denotes hψ hPure.1.2 with ⟨B'₂, Ω₂, ψ', db₂, dω, dψ⟩
      have hB := denOb_unique T db₂ db
      have hω := denOb_unique T dω DenOb.omega
      cases hB; subst hω
      have hEq : E.comp ψ' p' = E.comp T.trueMor (T.bang A') := by
        rcases wfProof_sound hpf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.comp da db DenOb.omega dψ dp) with ⟨hA1, hB1, hm1⟩
        rcases denMor_unique T d2 (DenMor.comp da DenOb.top DenOb.omega DenMor.true (DenMor.bang da)) with
          ⟨_, _, hm2⟩
        cases hA1; cases hB1
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hElim := T.im_elim p' ψ' hEq
      have dImComp := denOb_rawImComp T da db dp
      have dInc := DenMor.pi1 db DenOb.top DenOb.omega (DenMor.im da db dp) DenMor.true
      have dL : DenMor T _ (T.imComp p') T.omega (E.comp ψ' (T.imInc p')) :=
        DenMor.comp dImComp db DenOb.omega dψ dInc
      have dR : DenMor T _ (T.imComp p') T.omega (E.comp T.trueMor (T.bang (T.imComp p'))) :=
        DenMor.comp dImComp DenOb.top DenOb.omega DenMor.true (DenMor.bang dImComp)
      change E.comp ψ' (T.imInc p') = E.comp T.trueMor (T.bang (T.imComp p')) at hElim
      rw [hElim] at dL
      exact ⟨T.imComp p', T.omega, E.comp T.trueMor (T.bang (T.imComp p')),
        dImComp, DenOb.omega, dL, dR⟩
    | _, _, _, _, _, .imElimParam hP hpMor hρ hpf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfOb_denotes hP hPure.1.1.1.1.1 with ⟨P', dP⟩
      rcases wfMor_denotes hpMor hPure.1.1.2 with ⟨A', B', p', da, db, dp⟩
      rcases wfMor_denotes hρ hPure.1.2 with ⟨domρ, Ω₂, ρ', dDomρ, dω, dρ⟩
      have dPI := denOb_rawProd T dP (denOb_rawImComp T da db dp)
      have hDom := denOb_unique T dDomρ dPI
      have hω := denOb_unique T dω DenOb.omega
      subst hDom; subst hω
      have dPA := denOb_rawProd T dP da
      have dMap := denMor_rawImParamMap T dP da db dp
      have hEq : E.comp ρ' (T.imParamMap P' p') = E.comp T.trueMor (T.bang (T.prod P' A')) := by
        rcases wfProof_sound hpf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.comp dPA dPI DenOb.omega dρ dMap) with ⟨hA, hB, hm1⟩
        rcases denMor_unique T d2 (DenMor.comp dPA DenOb.top DenOb.omega DenMor.true (DenMor.bang dPA)) with
          ⟨_, _, hm2⟩
        cases hA; cases hB
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hParam : T.Holds ρ' := T.im_elim_param P' p' ρ' hEq
      have dR : DenMor T _ (T.prod P' (T.imComp p')) T.omega
          (E.comp T.trueMor (T.bang (T.prod P' (T.imComp p')))) :=
        DenMor.comp dPI DenOb.top DenOb.omega DenMor.true (DenMor.bang dPI)
      change ρ' = E.comp T.trueMor (T.bang (T.prod P' (T.imComp p'))) at hParam
      rw [← hParam] at dR
      exact ⟨T.prod P' (T.imComp p'), T.omega, ρ', dPI, DenOb.omega, dρ, dR⟩
    | _, _, _, _, _, .imDescParamBeta (hResp := hRespRaw) hP hZ hpMor hf hResp, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfOb_denotes hP hPure.1.1.1.1.1.1 with ⟨P', dP⟩
      rcases wfOb_denotes hZ hPure.1.1.1.2 with ⟨Z', dZ⟩
      rcases wfMor_denotes hpMor hPure.1.1.2 with ⟨A', B', p', da, db, dp⟩
      rcases wfMor_denotes hf hPure.1.2 with ⟨PA', Z'₂, f', dpa, dz₂, df⟩
      have dPA := denOb_rawProd T dP da
      have hPA := denOb_unique T dpa dPA
      have hZeq := denOb_unique T dz₂ dZ
      subst hPA; cases hZeq
      let K' := T.pb p' p'
      have dK : DenOb T (.fib _ _ _ _ _) K' := DenOb.fib da da db dp dp
      have dPK : DenOb T (rawProd _ _) (T.prod P' K') := denOb_rawProd T dP dK
      have dL0 : DenMor T _ (T.prod P' K') Z'
          (E.comp f' (T.prodMap (E.id P') (T.pbFst p' p'))) :=
        DenMor.comp dPK dPA dZ df
          (denMor_rawProdMap T dP dK dP da (DenMor.id dP) (DenMor.pi1 da da db dp dp))
      have dR0 : DenMor T _ (T.prod P' K') Z'
          (E.comp f' (T.prodMap (E.id P') (T.pbSnd p' p'))) :=
        DenMor.comp dPK dPA dZ df
          (denMor_rawProdMap T dP dK dP da (DenMor.id dP) (DenMor.pi2 da da db dp dp))
      have hResp' : E.comp f' (T.prodMap (E.id P') (T.pbFst p' p')) =
          E.comp f' (T.prodMap (E.id P') (T.pbSnd p' p')) := by
        rcases wfProof_sound hResp hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 dL0 with ⟨h1, h2, hL⟩
        rcases denMor_unique T d2 dR0 with ⟨_, _, hR⟩
        cases h1; cases h2
        exact (eq_of_heq hL).symm.trans (eq_of_heq hR)
      have dDesc := DenMor.imDescParam (hResp := hRespRaw) hResp' dP da db dZ dp df
      have dMap := denMor_rawImParamMap T dP da db dp
      have dComp := DenMor.comp dPA (denOb_rawProd T dP (denOb_rawImComp T da db dp)) dZ dDesc dMap
      rw [T.imDescParam_beta p' f' hResp'] at dComp
      exact ⟨T.prod P' A', Z', f', dPA, dZ, dComp, df⟩
    | _, _, _, _, _, .diagElim (mono := mono) hΓ hX hMonoPf ht hu hpf, hPure => by
      simp only [RawProof.isPure, Bool.and_eq_true] at hPure
      rcases wfOb_denotes hΓ hPure.1.1.1.1.1 with ⟨Γ', dΓ⟩
      rcases wfOb_denotes hX hPure.1.1.1.1.2 with ⟨X', dX⟩
      rcases wfMor_denotes ht hPure.1.1.2 with ⟨Γ'₁, X'₁, t', dΓ₁, dx₁, dt⟩
      rcases wfMor_denotes hu hPure.1.2 with ⟨Γ'₂, X'₂, u', dΓ₂, dx₂, du⟩
      have hΓ1 := denOb_unique T dΓ₁ dΓ
      have hΓ2 := denOb_unique T dΓ₂ dΓ
      have hX1 := denOb_unique T dx₁ dX
      have hX2 := denOb_unique T dx₂ dX
      cases hΓ1; cases hΓ2; cases hX1; cases hX2
      have dDiag := denMor_rawDiag T dX
      have dXX := denOb_rawProd T dX dX
      have dChi := DenMor.chi (mono := mono) (T.diag_isMono X') dX dXX dDiag
      have dPair := denMor_rawPair T dΓ dX dX dt du
      have hPairEq : E.comp (T.chi (T.diag X') (T.diag_isMono X')) (T.pair t' u') =
          E.comp T.trueMor (T.bang Γ') := by
        rcases wfProof_sound hpf hPure.2 with ⟨_, _, _, _, _, d1, d2⟩
        rcases denMor_unique T d1 (DenMor.comp dΓ dXX DenOb.omega dChi dPair) with ⟨hA, hB, hm1⟩
        rcases denMor_unique T d2
            (DenMor.comp dΓ DenOb.top DenOb.omega DenMor.true (DenMor.bang dΓ)) with ⟨_, _, hm2⟩
        cases hA; cases hB
        exact (eq_of_heq hm1).symm.trans (eq_of_heq hm2)
      have hEq : t' = u' := T.diag_elim t' u' hPairEq
      exact ⟨Γ', X', t', dΓ, dX, dt, by rw [hEq]; exact du⟩
    | _, _, _, _, _, .acNat _ _, hPure => by
      simp only [RawProof.isPure] at hPure
      exact Bool.noConfusion hPure
end

theorem wfProof_sound_eq {p : RawProof} {X Y : RawOb} {f g : RawMor}
    (hp : WfProof p X Y f g) (hPure : p.isPure = true)
    {X' Y' : E.Obj} {f' g' : E.Hom X' Y'}
    (df : DenMor T f X' Y' f') (dg : DenMor T g X' Y' g') : f' = g' := by
  rcases wfProof_sound T hp hPure with ⟨X'₀, Y'₀, m', _, _, df₀, dg₀⟩
  rcases denMor_unique T df df₀ with ⟨hX1, hY1, hfEq⟩
  rcases denMor_unique T dg dg₀ with ⟨hX2, hY2, hgEq⟩
  subst hX1; subst hY1
  have hX2' : X' = X' := rfl
  cases hX2; cases hY2
  exact eq_of_heq (hfEq.trans hgEq.symm)

end Semantics

-- ============================================================
-- 5. Induced `LogicalFunctor pureCat E`
-- ============================================================

section InterpretationFunctor

private theorem isExponential_of_iso {C : Category.{u, v}} {X₁ Y₁ E₁ P₁ X₂ Y₂ E₂ P₂ : C.Obj}
    {π₁ : C.Hom P₁ E₁} {π₂ : C.Hom P₁ X₁} {ev₁ : C.Hom P₁ Y₁}
    {q₁ : C.Hom P₂ E₂} {q₂ : C.Hom P₂ X₂} {ev₂ : C.Hom P₂ Y₂}
    (h₂ : IsExponential q₁ q₂ ev₂)
    (eX : Iso (C := C) X₁ X₂) (eY : Iso (C := C) Y₁ Y₂) (eE : Iso (C := C) E₁ E₂)
    (hProd₁ : IsProduct π₁ π₂)
    {eP : C.Hom P₁ P₂}
    (heP1 : C.comp q₁ eP = C.comp eE.hom π₁)
    (heP2 : C.comp q₂ eP = C.comp eX.hom π₂)
    (heP3 : C.comp ev₂ eP = C.comp eY.hom ev₁) :
    IsExponential π₁ π₂ ev₁ := by
  refine ⟨hProd₁, ?_⟩
  intro Z PX r₁ r₂ hr h
  have hr₂ : IsProduct r₁ (C.comp eX.hom r₂) := by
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
        _ = C.comp eX.inv (C.comp (C.comp eX.hom r₂) w') := by
          rw [C.assoc, C.assoc]
        _ = C.comp eX.inv v := by rw [hw'2]
  rcases h₂.2 r₁ (C.comp eX.hom r₂) hr₂ (C.comp eY.hom h) with
    ⟨g₂, ⟨gId₂, hg1, hg2, hgev⟩, hgUniq⟩
  let g₁ := C.comp eE.inv g₂
  rcases hProd₁ (C.comp g₁ r₁) r₂ with ⟨gId₁, ⟨hg1a, hg1b⟩, _⟩
  have hTransport : C.comp eP gId₁ = gId₂ := by
    rcases h₂.1 (C.comp g₂ r₁) (C.comp eX.hom r₂) with ⟨_, _, qUniq⟩
    have hA := qUniq (C.comp eP gId₁)
      (by
        rw [← C.assoc, heP1, C.assoc, hg1a]
        dsimp [g₁]
        rw [C.assoc eE.inv g₂ r₁, ← C.assoc, eE.inv_hom, C.id_comp])
      (by rw [← C.assoc, heP2, C.assoc, hg1b])
    have hB := qUniq gId₂ hg1 hg2
    exact hA.trans hB.symm
  have hEv₁ : C.comp ev₁ gId₁ = h := by
    apply iso_isMono eY
    calc
      C.comp eY.hom (C.comp ev₁ gId₁)
        = C.comp (C.comp eY.hom ev₁) gId₁ := (C.assoc _ _ _).symm
      _ = C.comp (C.comp ev₂ eP) gId₁ := by rw [heP3]
      _ = C.comp ev₂ (C.comp eP gId₁) := C.assoc _ _ _
      _ = C.comp ev₂ gId₂ := by rw [hTransport]
      _ = C.comp eY.hom h := hgev
  refine ⟨g₁, ⟨gId₁, hg1a, hg1b, hEv₁⟩, ?_⟩
  intro g' gId' h1' h2' hEv'
  have hg'₂ : C.comp eE.hom g' = g₂ := by
    refine hgUniq (C.comp eE.hom g') (C.comp eP gId') ?_ ?_ ?_
    · rw [← C.assoc, heP1, C.assoc, h1', ← C.assoc]
    · rw [← C.assoc, heP2, C.assoc, h2']
    · rw [← C.assoc, heP3, C.assoc, hEv']
  calc
    g' = C.comp (C.id E₁) g' := (C.id_comp g').symm
    _ = C.comp (C.comp eE.inv eE.hom) g' := by rw [eE.hom_inv]
    _ = C.comp eE.inv (C.comp eE.hom g') := C.assoc _ _ _
    _ = g₁ := by rw [hg'₂]

private theorem isSubobjectClassifier_of_iso {C : Category.{u, v}}
    {T₁ Ω₁ T₂ Ω₂ : C.Obj} {t₁ : C.Hom T₁ Ω₁} {t₂ : C.Hom T₂ Ω₂}
    (h₂ : IsSubobjectClassifier t₂)
    (eT : Iso (C := C) T₁ T₂) (eΩ : Iso (C := C) Ω₁ Ω₂)
    (hSq : C.comp eΩ.hom t₁ = C.comp t₂ eT.hom) :
    IsSubobjectClassifier t₁ := by
  have hT₁ : IsTerminal C T₁ := isTerminal_of_iso h₂.1 eT.symm
  refine ⟨hT₁, ?_⟩
  intro X Y m hm
  rcases h₂.2 m hm with ⟨χ₂, ⟨b₂, hpb₂⟩, hχ₂Uniq⟩
  let χ₁ := C.comp eΩ.inv χ₂
  let b₁ := C.comp eT.inv b₂
  have hPb₁ : IsPullback χ₁ t₁ m b₁ := by
    refine ⟨?_, ?_⟩
    · calc
        C.comp χ₁ m = C.comp eΩ.inv (C.comp χ₂ m) := C.assoc _ _ _
        _ = C.comp eΩ.inv (C.comp t₂ b₂) := by rw [hpb₂.1]
        _ = C.comp eΩ.inv (C.comp t₂ (C.comp (C.comp eT.hom eT.inv) b₂)) := by
          rw [eT.inv_hom, C.id_comp]
        _ = C.comp eΩ.inv (C.comp (C.comp t₂ eT.hom) b₁) := by
          rw [C.assoc t₂ eT.hom (C.comp eT.inv b₂), C.assoc eT.hom eT.inv b₂]
        _ = C.comp eΩ.inv (C.comp (C.comp eΩ.hom t₁) b₁) := by rw [← hSq]
        _ = C.comp (C.comp eΩ.inv eΩ.hom) (C.comp t₁ b₁) := by
          rw [C.assoc, ← C.assoc eΩ.inv eΩ.hom (C.comp t₁ b₁)]
        _ = C.comp t₁ b₁ := by rw [eΩ.hom_inv, C.id_comp]
    · intro Z u v heq
      have heq₂ : C.comp χ₂ u = C.comp t₂ (C.comp eT.hom v) := by
        calc
          C.comp χ₂ u = C.comp (C.id Ω₂) (C.comp χ₂ u) := (C.id_comp _).symm
          _ = C.comp (C.comp eΩ.hom eΩ.inv) (C.comp χ₂ u) := by rw [eΩ.inv_hom]
          _ = C.comp eΩ.hom (C.comp χ₁ u) := by
            simp only [χ₁, C.assoc]
          _ = C.comp eΩ.hom (C.comp t₁ v) := by rw [heq]
          _ = C.comp (C.comp eΩ.hom t₁) v := (C.assoc _ _ _).symm
          _ = C.comp (C.comp t₂ eT.hom) v := by rw [hSq]
          _ = C.comp t₂ (C.comp eT.hom v) := C.assoc _ _ _
      rcases hpb₂.2 u (C.comp eT.hom v) heq₂ with ⟨h, ⟨hh1, hh2⟩, huniq⟩
      refine ⟨h, ⟨hh1, ?_⟩, ?_⟩
      · calc
          C.comp b₁ h = C.comp eT.inv (C.comp b₂ h) := C.assoc _ _ _
          _ = C.comp eT.inv (C.comp eT.hom v) := by rw [hh2]
          _ = v := by rw [← C.assoc, eT.hom_inv, C.id_comp]
      · intro h' hh1' hh2'
        apply huniq h' hh1'
        calc
          C.comp b₂ h' = C.comp (C.id T₂) (C.comp b₂ h') := (C.id_comp _).symm
          _ = C.comp (C.comp eT.hom eT.inv) (C.comp b₂ h') := by rw [eT.inv_hom]
          _ = C.comp eT.hom (C.comp b₁ h') := by
            simp only [b₁, C.assoc]
          _ = C.comp eT.hom v := by rw [hh2']
  refine ⟨χ₁, ⟨b₁, hPb₁⟩, ?_⟩
  intro χ'₁ b'₁ hPb'₁
  have hPb'₂ : IsPullback (C.comp eΩ.hom χ'₁) t₂ m (C.comp eT.hom b'₁) := by
    refine ⟨?_, ?_⟩
    · calc
        C.comp (C.comp eΩ.hom χ'₁) m = C.comp eΩ.hom (C.comp χ'₁ m) := C.assoc _ _ _
        _ = C.comp eΩ.hom (C.comp t₁ b'₁) := by rw [hPb'₁.1]
        _ = C.comp (C.comp eΩ.hom t₁) b'₁ := (C.assoc _ _ _).symm
        _ = C.comp (C.comp t₂ eT.hom) b'₁ := by rw [hSq]
        _ = C.comp t₂ (C.comp eT.hom b'₁) := C.assoc _ _ _
    · intro Z u v heq
      have heq₁ : C.comp χ'₁ u = C.comp t₁ (C.comp eT.inv v) := by
        calc
          C.comp χ'₁ u = C.comp (C.id Ω₁) (C.comp χ'₁ u) := (C.id_comp _).symm
          _ = C.comp (C.comp eΩ.inv eΩ.hom) (C.comp χ'₁ u) := by rw [eΩ.hom_inv]
          _ = C.comp eΩ.inv (C.comp (C.comp eΩ.hom χ'₁) u) := by
            rw [C.assoc, ← C.assoc eΩ.hom χ'₁ u]
          _ = C.comp eΩ.inv (C.comp t₂ v) := by rw [heq]
          _ = C.comp eΩ.inv (C.comp t₂ (C.comp (C.comp eT.hom eT.inv) v)) := by
            rw [eT.inv_hom, C.id_comp]
          _ = C.comp eΩ.inv (C.comp (C.comp t₂ eT.hom) (C.comp eT.inv v)) := by
            rw [C.assoc t₂ eT.hom (C.comp eT.inv v), C.assoc eT.hom eT.inv v]
          _ = C.comp eΩ.inv (C.comp (C.comp eΩ.hom t₁) (C.comp eT.inv v)) := by rw [← hSq]
          _ = C.comp (C.comp eΩ.inv eΩ.hom) (C.comp t₁ (C.comp eT.inv v)) := by
            rw [C.assoc, ← C.assoc eΩ.inv eΩ.hom (C.comp t₁ _)]
          _ = C.comp t₁ (C.comp eT.inv v) := by rw [eΩ.hom_inv, C.id_comp]
      rcases hPb'₁.2 u (C.comp eT.inv v) heq₁ with ⟨h, ⟨hh1, hh2⟩, huniq⟩
      refine ⟨h, ⟨hh1, ?_⟩, ?_⟩
      · calc
          C.comp (C.comp eT.hom b'₁) h = C.comp eT.hom (C.comp b'₁ h) := C.assoc _ _ _
          _ = C.comp eT.hom (C.comp eT.inv v) := by rw [hh2]
          _ = v := by rw [← C.assoc, eT.inv_hom, C.id_comp]
      · intro h' hh1' hh2'
        apply huniq h' hh1'
        calc
          C.comp b'₁ h' = C.comp (C.id T₁) (C.comp b'₁ h') := (C.id_comp _).symm
          _ = C.comp (C.comp eT.inv eT.hom) (C.comp b'₁ h') := by rw [eT.hom_inv]
          _ = C.comp eT.inv (C.comp (C.comp eT.hom b'₁) h') := by
            rw [C.assoc, ← C.assoc eT.hom b'₁ h']
          _ = C.comp eT.inv v := by rw [hh2']
  have hEq2 := hχ₂Uniq (C.comp eΩ.hom χ'₁) (C.comp eT.hom b'₁) hPb'₂
  calc
    χ'₁ = C.comp (C.id Ω₁) χ'₁ := (C.id_comp χ'₁).symm
    _ = C.comp (C.comp eΩ.inv eΩ.hom) χ'₁ := by rw [eΩ.hom_inv]
    _ = C.comp eΩ.inv (C.comp eΩ.hom χ'₁) := C.assoc _ _ _
    _ = χ₁ := by rw [hEq2]

private theorem isNNO_of_iso {C : Category.{u, v}} {T₁ N₁ T₂ N₂ : C.Obj}
    {z₁ : C.Hom T₁ N₁} {s₁ : C.Hom N₁ N₁}
    {z₂ : C.Hom T₂ N₂} {s₂ : C.Hom N₂ N₂}
    (h₂ : IsNNO z₂ s₂)
    (eT : Iso (C := C) T₁ T₂) (eN : Iso (C := C) N₁ N₂)
    (hz : C.comp eN.hom z₁ = C.comp z₂ eT.hom)
    (hs : C.comp eN.hom s₁ = C.comp s₂ eN.hom) :
    IsNNO z₁ s₁ := by
  refine ⟨isTerminal_of_iso h₂.1 eT.symm, ?_⟩
  intro X q f
  rcases h₂.2 (C.comp q eT.inv) f with ⟨u₂, ⟨hu1, hu2⟩, huUniq⟩
  let u₁ := C.comp u₂ eN.hom
  refine ⟨u₁, ⟨?_, ?_⟩, ?_⟩
  · calc
      C.comp u₁ z₁ = C.comp u₂ (C.comp eN.hom z₁) := C.assoc _ _ _
      _ = C.comp u₂ (C.comp z₂ eT.hom) := by rw [hz]
      _ = C.comp (C.comp u₂ z₂) eT.hom := (C.assoc _ _ _).symm
      _ = C.comp (C.comp q eT.inv) eT.hom := by rw [hu1]
      _ = q := by rw [C.assoc, eT.hom_inv, C.comp_id]
  · calc
      C.comp u₁ s₁ = C.comp u₂ (C.comp eN.hom s₁) := C.assoc _ _ _
      _ = C.comp u₂ (C.comp s₂ eN.hom) := by rw [hs]
      _ = C.comp (C.comp u₂ s₂) eN.hom := (C.assoc _ _ _).symm
      _ = C.comp (C.comp f u₂) eN.hom := by rw [hu2]
      _ = C.comp f u₁ := C.assoc _ _ _
  · intro u' hu'1 hu'2
    have hEq2 : C.comp u' eN.inv = u₂ := by
      refine huUniq (C.comp u' eN.inv) ?_ ?_
      · calc
          C.comp (C.comp u' eN.inv) z₂
            = C.comp u' (C.comp eN.inv z₂) := C.assoc _ _ _
          _ = C.comp u' (C.comp eN.inv (C.comp z₂ (C.comp eT.hom eT.inv))) := by
            rw [eT.inv_hom, C.comp_id]
          _ = C.comp u' (C.comp eN.inv (C.comp (C.comp z₂ eT.hom) eT.inv)) := by
            rw [← C.assoc z₂ eT.hom eT.inv]
          _ = C.comp u' (C.comp eN.inv (C.comp (C.comp eN.hom z₁) eT.inv)) := by rw [← hz]
          _ = C.comp (C.comp u' (C.comp eN.inv eN.hom)) (C.comp z₁ eT.inv) := by
            simp only [C.assoc]
          _ = C.comp (C.comp u' z₁) eT.inv := by rw [eN.hom_inv, C.comp_id, C.assoc]
          _ = C.comp q eT.inv := by rw [hu'1]
      · calc
          C.comp (C.comp u' eN.inv) s₂
            = C.comp u' (C.comp eN.inv (C.comp s₂ (C.id N₂))) := by rw [C.comp_id, C.assoc]
          _ = C.comp u' (C.comp eN.inv (C.comp s₂ (C.comp eN.hom eN.inv))) := by rw [eN.inv_hom]
          _ = C.comp u' (C.comp eN.inv (C.comp (C.comp s₂ eN.hom) eN.inv)) := by
            rw [← C.assoc s₂ eN.hom eN.inv]
          _ = C.comp u' (C.comp eN.inv (C.comp (C.comp eN.hom s₁) eN.inv)) := by rw [← hs]
          _ = C.comp (C.comp u' (C.comp eN.inv eN.hom)) (C.comp s₁ eN.inv) := by
            simp only [C.assoc]
          _ = C.comp (C.comp u' s₁) eN.inv := by rw [eN.hom_inv, C.comp_id, C.assoc]
          _ = C.comp (C.comp f u') eN.inv := by rw [hu'2]
          _ = C.comp f (C.comp u' eN.inv) := C.assoc _ _ _
    calc
      u' = C.comp u' (C.id N₁) := (C.comp_id u').symm
      _ = C.comp u' (C.comp eN.inv eN.hom) := by rw [eN.hom_inv]
      _ = C.comp (C.comp u' eN.inv) eN.hom := (C.assoc _ _ _).symm
      _ = u₁ := by rw [hEq2]

noncomputable def interpretObj {E : Category.{u, v}} (T : StdTopos E) (X : PureOb) : E.Obj :=
  Classical.choose (wfOb_denotes T X.1.wf X.2)

theorem interpretObj_denotes {E : Category.{u, v}} (T : StdTopos E) (X : PureOb) :
    DenOb T X.1.raw (interpretObj T X) :=
  Classical.choose_spec (wfOb_denotes T X.1.wf X.2)

theorem interpretObj_eq {E : Category.{u, v}} (T : StdTopos E) {X : PureOb} {X' : E.Obj}
    (dX : DenOb T X.1.raw X') : interpretObj T X = X' :=
  denOb_unique T (interpretObj_denotes T X) dX

private theorem wfMor_exists_at {E : Category.{u, v}} (T : StdTopos E) {X Y : PureOb}
    (f : PureMor X.1 Y.1) :
    ∃ m' : E.Hom (interpretObj T X) (interpretObj T Y),
      DenMor T f.1.raw (interpretObj T X) (interpretObj T Y) m' := by
  rcases wfMor_denotes T f.1.wf f.2 with ⟨X', Y', m', dX, dY, dm⟩
  have hX : X' = interpretObj T X := (interpretObj_eq T dX).symm
  have hY : Y' = interpretObj T Y := (interpretObj_eq T dY).symm
  subst hX; subst hY
  exact ⟨m', dm⟩

noncomputable def interpretMorRep {E : Category.{u, v}} (T : StdTopos E) {X Y : PureOb}
    (f : PureMor X.1 Y.1) : E.Hom (interpretObj T X) (interpretObj T Y) :=
  Classical.choose (wfMor_exists_at T f)

theorem interpretMorRep_denotes {E : Category.{u, v}} (T : StdTopos E) {X Y : PureOb}
    (f : PureMor X.1 Y.1) :
    DenMor T f.1.raw (interpretObj T X) (interpretObj T Y) (interpretMorRep T f) :=
  Classical.choose_spec (wfMor_exists_at T f)

noncomputable def interpretMap {E : Category.{u, v}} (T : StdTopos E) {X Y : PureOb}
    (f : pureCat.Hom X Y) : E.Hom (interpretObj T X) (interpretObj T Y) :=
  Quotient.liftOn f (interpretMorRep T) fun f₁ f₂ hEq => by
    rcases hEq with ⟨p, hp⟩
    exact wfProof_sound_eq T p.wf hp (interpretMorRep_denotes T f₁) (interpretMorRep_denotes T f₂)

theorem interpretMap_denotes {E : Category.{u, v}} (T : StdTopos E) {X Y : PureOb}
    (f₀ : PureMor X.1 Y.1) {m' : E.Hom (interpretObj T X) (interpretObj T Y)}
    (dm : DenMor T f₀.1.raw (interpretObj T X) (interpretObj T Y) m') :
    interpretMap T (Quotient.mk (pureMorSetoid X.1 Y.1) f₀) = m' :=
  denMor_unique_eq T (interpretMorRep_denotes T f₀) dm

private def eqToIso {C : Category.{u, v}} {A B : C.Obj} (h : A = B) : Iso (C := C) A B :=
  h ▸ Iso.refl A

private theorem eqToIso_denMor {T : StdTopos E} {m : RawMor} {X₁ X₂ Y₁ Y₂ : E.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {m' : E.Hom X₂ Y₂}
    (dm : DenMor T m X₂ Y₂ m') :
    DenMor T m X₁ Y₁ (E.comp (eqToIso hY).inv (E.comp m' (eqToIso hX).hom)) := by
  subst hX; subst hY
  simpa [eqToIso, Iso.refl] using dm

private theorem isTerminal_of_eq {C : Category.{u, v}} {T₁ T₂ : C.Obj}
    (h₂ : IsTerminal C T₂) (hEq : T₁ = T₂) : IsTerminal C T₁ := by
  subst hEq; exact h₂

private theorem isPullback_of_eq {C : Category.{u, v}} {X Y S P₁ P₂ : C.Obj}
    {f : C.Hom X S} {g : C.Hom Y S}
    {π₁ : C.Hom P₂ X} {π₂ : C.Hom P₂ Y}
    (h₂ : IsPullback f g π₁ π₂) (hEq : P₁ = P₂) :
    IsPullback f g (C.comp π₁ (eqToIso hEq).hom) (C.comp π₂ (eqToIso hEq).hom) := by
  subst hEq
  simpa [eqToIso, Iso.refl] using h₂

noncomputable def interpretBaseFunctor {E : Category.{u, v}} (T : StdTopos E) :
    Functor pureCat E where
  obj := interpretObj T
  map := interpretMap T
  map_id := fun X => interpretMap_denotes T ⟨Mor.id, Mor.id_isPure X.2⟩
    (DenMor.id (interpretObj_denotes T X))
  map_comp := fun {X Y Z} f g => by
    refine Quotient.inductionOn₂ f g fun f₀ g₀ => ?_
    exact interpretMap_denotes T ⟨f₀.1 ∘ g₀.1, Mor.comp_isPure f₀.2 g₀.2⟩
      (DenMor.comp (interpretObj_denotes T X) (interpretObj_denotes T Y)
        (interpretObj_denotes T Z) (interpretMorRep_denotes T f₀) (interpretMorRep_denotes T g₀))

private theorem interpret_preserves_pullback {E : Category.{u, v}} (T : StdTopos E)
    {X Y S P : pureCat.Obj} {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P X} {π₂ : pureCat.Hom P Y}
    (hPb : IsPullback f g π₁ π₂) :
    IsPullback
      ((interpretBaseFunctor T).map f) ((interpretBaseFunctor T).map g)
      ((interpretBaseFunctor T).map π₁) ((interpretBaseFunctor T).map π₂) := by
  rcases Quotient.exists_rep f with ⟨f₀, rfl⟩
  rcases Quotient.exists_rep g with ⟨g₀, rfl⟩
  rcases isPullback_unique_iso hPb (pullback_of_rep_isPullback f₀ g₀) with
    ⟨e, he1, he2, _⟩
  let F := interpretBaseFunctor T
  let f' := F.map (Quotient.mk (pureMorSetoid X.1 S.1) f₀)
  let g' := F.map (Quotient.mk (pureMorSetoid Y.1 S.1) g₀)
  have df' : DenMor T f₀.1.raw (F.obj X) (F.obj S) f' := interpretMorRep_denotes T f₀
  have dg' : DenMor T g₀.1.raw (F.obj Y) (F.obj S) g' := interpretMorRep_denotes T g₀
  have hFibEq : F.obj (fibPure f₀ g₀) = T.pb f' g' :=
    interpretObj_eq T
      (DenOb.fib (interpretObj_denotes T X) (interpretObj_denotes T Y)
        (interpretObj_denotes T S) df' dg')
  have hPi1 : F.map (pi1Pure f₀ g₀) = E.comp (T.pbFst f' g') (eqToIso hFibEq).hom := by
    have hm := eqToIso_denMor hFibEq rfl
      (DenMor.pi1 (interpretObj_denotes T X) (interpretObj_denotes T Y)
        (interpretObj_denotes T S) df' dg')
    have hm' : DenMor T (Mor.pi1 f₀.1 g₀.1).raw (F.obj (fibPure f₀ g₀)) (F.obj X)
        (E.comp (T.pbFst f' g') (eqToIso hFibEq).hom) := by
      simpa [eqToIso, Iso.refl] using hm
    exact @interpretMap_denotes E T (fibPure f₀ g₀) X
      ⟨Mor.pi1 f₀.1 g₀.1, Mor.pi1_isPure f₀.2 g₀.2⟩ _ hm'
  have hPi2 : F.map (pi2Pure f₀ g₀) = E.comp (T.pbSnd f' g') (eqToIso hFibEq).hom := by
    have hm := eqToIso_denMor hFibEq rfl
      (DenMor.pi2 (interpretObj_denotes T X) (interpretObj_denotes T Y)
        (interpretObj_denotes T S) df' dg')
    have hm' : DenMor T (f₀.1.pi2 g₀.1).raw (F.obj (fibPure f₀ g₀)) (F.obj Y)
        (E.comp (T.pbSnd f' g') (eqToIso hFibEq).hom) := by
      simpa [eqToIso, Iso.refl] using hm
    exact @interpretMap_denotes E T (fibPure f₀ g₀) Y
      ⟨Mor.pi2 f₀.1 g₀.1, Mor.pi2_isPure f₀.2 g₀.2⟩ _ hm'
  have hPbCan : IsPullback f' g' (F.map (pi1Pure f₀ g₀)) (F.map (pi2Pure f₀ g₀)) := by
    rw [hPi1, hPi2]
    exact isPullback_of_eq (T.pb_isPullback f' g') hFibEq
  have hMapIso := isPullback_of_iso hPbCan (F.mapIso e).symm
  have h1 : E.comp (F.map (pi1Pure f₀ g₀)) (F.mapIso e).symm.inv = F.map π₁ := by
    dsimp [Functor.mapIso, Iso.symm]
    rw [← F.map_comp, he1]
  have h2 : E.comp (F.map (pi2Pure f₀ g₀)) (F.mapIso e).symm.inv = F.map π₂ := by
    dsimp [Functor.mapIso, Iso.symm]
    rw [← F.map_comp, he2]
  simpa [h1, h2] using hMapIso

noncomputable def interpretFunctor {E : Category.{u, v}} (T : StdTopos E) :
    LogicalFunctor pureCat E where
  toFunctor := interpretBaseFunctor T
  preserves_terminal := fun {X} hX => by
    rcases isTerminal_unique_iso hX terminal_isTerminal with ⟨e, _⟩
    have hTopEq : (interpretBaseFunctor T).obj topPure = T.top :=
      interpretObj_eq T DenOb.top
    exact isTerminal_of_iso (isTerminal_of_eq T.top_isTerminal hTopEq)
      ((interpretBaseFunctor T).mapIso e).symm
  preserves_pullback := fun hPb => interpret_preserves_pullback T hPb
  preserves_exponential := fun {X Y E₀ P₀} {π₁ π₂ ev} hExp => by
    rcases isExponential_unique_iso hExp (exp_isExponential X Y) with
      ⟨eE, ⟨eP, hep1, hep2, hep3⟩, _⟩
    let F := interpretBaseFunctor T
    let X' := F.obj X
    let Y' := F.obj Y
    have hExpObjEq : F.obj (expPure Y X) = T.exp Y' X' :=
      interpretObj_eq T (DenOb.exp (interpretObj_denotes T Y) (interpretObj_denotes T X))
    have hProdObjEq : F.obj (prodPure (expPure Y X) X) = T.prod (T.exp Y' X') X' :=
      interpretObj_eq T
        (denOb_rawProd T
          (DenOb.exp (interpretObj_denotes T Y) (interpretObj_denotes T X))
          (interpretObj_denotes T X))
    let eExp : Iso (C := E) (F.obj (expPure Y X)) (T.exp Y' X') := eqToIso hExpObjEq
    let eProd : Iso (C := E) (F.obj (prodPure (expPure Y X) X)) (T.prod (T.exp Y' X') X') :=
      eqToIso hProdObjEq
    have hQ1 : E.comp (T.fst (X := T.exp Y' X') (Y := X')) eProd.hom =
        E.comp eExp.hom (F.map (fstPure (X := expPure Y X) (Y := X))) := by
      have hm := eqToIso_denMor hProdObjEq hExpObjEq
        (denMor_rawPi1Prod T
          (DenOb.exp (interpretObj_denotes T Y) (interpretObj_denotes T X))
          (interpretObj_denotes T X))
      have hMap : F.map (fstPure (X := expPure Y X) (Y := X)) =
          E.comp eExp.inv (E.comp (T.fst (X := T.exp Y' X') (Y := X')) eProd.hom) :=
        @interpretMap_denotes E T (prodPure (expPure Y X) X) (expPure Y X)
          ⟨Mor.fst, Mor.fst_isPure (expPure Y X).2 X.2⟩ _ hm
      calc
        E.comp (T.fst (X := T.exp Y' X') (Y := X')) eProd.hom
          = E.comp (E.id (T.exp Y' X'))
              (E.comp (T.fst (X := T.exp Y' X') (Y := X')) eProd.hom) := (E.id_comp _).symm
        _ = E.comp (E.comp eExp.hom eExp.inv)
              (E.comp (T.fst (X := T.exp Y' X') (Y := X')) eProd.hom) := by rw [eExp.inv_hom]
        _ = E.comp eExp.hom (F.map (fstPure (X := expPure Y X) (Y := X))) := by
          rw [hMap, E.assoc]
    have hQ2 : E.comp (T.snd (X := T.exp Y' X') (Y := X')) eProd.hom =
        F.map (sndPure (X := expPure Y X) (Y := X)) := by
      have hm := eqToIso_denMor hProdObjEq rfl
        (denMor_rawPi2Prod T
          (DenOb.exp (interpretObj_denotes T Y) (interpretObj_denotes T X))
          (interpretObj_denotes T X))
      have hm' : DenMor T (Mor.snd (X := (expPure Y X).1) (Y := X.1)).raw
          (interpretObj T (prodPure (expPure Y X) X)) (interpretObj T X)
          (E.comp (T.snd (X := T.exp Y' X') (Y := X')) eProd.hom) := by
        simpa [eqToIso, Iso.refl] using hm
      have hMap : F.map (sndPure (X := expPure Y X) (Y := X)) =
          E.comp (T.snd (X := T.exp Y' X') (Y := X')) eProd.hom :=
        @interpretMap_denotes E T (prodPure (expPure Y X) X) X
          ⟨Mor.snd, Mor.snd_isPure (expPure Y X).2 X.2⟩ _ hm'
      exact hMap.symm
    have hEv2 : E.comp (T.eval (X := X') (Y := Y')) eProd.hom =
        F.map (evalPure (X := X) (Y := Y)) := by
      have hm := eqToIso_denMor hProdObjEq rfl
        (DenMor.eval (interpretObj_denotes T X) (interpretObj_denotes T Y))
      have hm' : DenMor T (Mor.eval (X := X.1) (Y := Y.1)).raw
          (interpretObj T (prodPure (expPure Y X) X)) (interpretObj T Y)
          (E.comp (T.eval (X := X') (Y := Y')) eProd.hom) := by
        simpa [eqToIso, Iso.refl] using hm
      have hMap : F.map (evalPure (X := X) (Y := Y)) =
          E.comp (T.eval (X := X') (Y := Y')) eProd.hom :=
        @interpretMap_denotes E T (prodPure (expPure Y X) X) Y
          ⟨Mor.eval, Mor.eval_isPure X.2 Y.2⟩ _ hm'
      exact hMap.symm
    have hProd₁ : IsProduct (F.map π₁) (F.map π₂) := by
      rcases terminal_isTerminal E₀ with ⟨bE, _⟩
      rcases terminal_isTerminal X with ⟨bX, _⟩
      have hpbC : IsPullback bE bX π₁ π₂ :=
        (isPullback_of_terminal_prod terminal_isTerminal bE bX π₁ π₂).mp hExp.1
      have hpbE := interpret_preserves_pullback T hpbC
      have hTopEq : F.obj topPure = T.top := interpretObj_eq T DenOb.top
      have hTermF : IsTerminal E (F.obj topPure) := isTerminal_of_eq T.top_isTerminal hTopEq
      intro Z u v
      exact (isPullback_of_terminal_prod hTermF (F.map bE) (F.map bX)
        (F.map π₁) (F.map π₂)).mpr hpbE (Z := Z) u v
    let eE' : Iso (C := E) (F.obj E₀) (T.exp Y' X') := Iso.trans (F.mapIso eE) eExp
    let eP' : E.Hom (F.obj P₀) (T.prod (T.exp Y' X') X') := E.comp eProd.hom (F.map eP)
    refine isExponential_of_iso (T.exp_isExponential (X := X') (Y := Y'))
      (Iso.refl X') (Iso.refl Y') eE' hProd₁ (eP := eP') ?_ ?_ ?_
    · calc
        E.comp (T.fst (X := T.exp Y' X') (Y := X')) eP'
          = E.comp (E.comp (T.fst (X := T.exp Y' X') (Y := X')) eProd.hom) (F.map eP) :=
            (E.assoc _ _ _).symm
        _ = E.comp (E.comp eExp.hom (F.map (fstPure (X := expPure Y X) (Y := X)))) (F.map eP) := by
          rw [hQ1]
        _ = E.comp eExp.hom (E.comp (F.map fstPure) (F.map eP)) := E.assoc _ _ _
        _ = E.comp eExp.hom (E.comp (F.map eE.hom) (F.map π₁)) := by
          rw [← F.map_comp, hep1, F.map_comp]
        _ = E.comp eE'.hom (F.map π₁) := by
          dsimp [eE', Iso.trans, Functor.mapIso]
          rw [← E.assoc]
    · calc
        E.comp (T.snd (X := T.exp Y' X') (Y := X')) eP'
          = E.comp (E.comp (T.snd (X := T.exp Y' X') (Y := X')) eProd.hom) (F.map eP) :=
            (E.assoc _ _ _).symm
        _ = E.comp (F.map (sndPure (X := expPure Y X) (Y := X))) (F.map eP) := by rw [hQ2]
        _ = F.map π₂ := by rw [← F.map_comp, hep2]
        _ = E.comp (Iso.refl X').hom (F.map π₂) := by
          dsimp [Iso.refl]; rw [E.id_comp]
    · calc
        E.comp (T.eval (X := X') (Y := Y')) eP'
          = E.comp (E.comp (T.eval (X := X') (Y := Y')) eProd.hom) (F.map eP) :=
            (E.assoc _ _ _).symm
        _ = E.comp (F.map (evalPure (X := X) (Y := Y))) (F.map eP) := by rw [hEv2]
        _ = F.map ev := by rw [← F.map_comp, hep3]
        _ = E.comp (Iso.refl Y').hom (F.map ev) := by
          dsimp [Iso.refl]; rw [E.id_comp]
  preserves_classifier := fun {T₀ Ω₀} {t₀} hCls => by
    rcases isClassifier_iso_unique hCls classifier_isSubobjectClassifier with
      ⟨tIso, ωIso, hPb, _⟩
    let F := interpretBaseFunctor T
    have hTopEq : F.obj topPure = T.top := interpretObj_eq T DenOb.top
    have hOmEq : F.obj omegaPure = T.omega := interpretObj_eq T DenOb.omega
    let eT : Iso (C := E) (F.obj topPure) T.top := eqToIso hTopEq
    let eΩ : Iso (C := E) (F.obj omegaPure) T.omega := eqToIso hOmEq
    have hTrueMap : E.comp eΩ.hom (F.map truePure) = E.comp T.trueMor eT.hom := by
      have hm := eqToIso_denMor hTopEq hOmEq DenMor.true
      have hMap : F.map truePure = E.comp eΩ.inv (E.comp T.trueMor eT.hom) :=
        @interpretMap_denotes E T topPure omegaPure ⟨Mor.true, Mor.true_isPure⟩ _ hm
      rw [hMap, ← E.assoc, eΩ.inv_hom, E.id_comp]
    let eT₀ : Iso (C := E) (F.obj T₀) T.top := Iso.trans (F.mapIso tIso) eT
    let eΩ₀ : Iso (C := E) (F.obj Ω₀) T.omega := Iso.trans (F.mapIso ωIso) eΩ
    refine isSubobjectClassifier_of_iso T.classifier_isClassifier eT₀ eΩ₀ ?_
    calc
      E.comp eΩ₀.hom (F.map t₀)
        = E.comp eΩ.hom (E.comp (F.map ωIso.hom) (F.map t₀)) := by
          dsimp [eΩ₀, Iso.trans, Functor.mapIso]; rw [E.assoc]
      _ = E.comp eΩ.hom (E.comp (F.map truePure) (F.map tIso.hom)) := by
          rw [← F.map_comp, hPb.1, F.map_comp]
      _ = E.comp (E.comp eΩ.hom (F.map truePure)) (F.map tIso.hom) := (E.assoc _ _ _).symm
      _ = E.comp (E.comp T.trueMor eT.hom) (F.map tIso.hom) := by rw [hTrueMap]
      _ = E.comp T.trueMor eT₀.hom := by
          dsimp [eT₀, Iso.trans, Functor.mapIso]; rw [E.assoc]
  preserves_nno := fun {T₀ N₀} {z₀ s₀} hNno => by
    rcases isNNO_unique_iso hNno nno_isNNO with ⟨tIso, nIso, hz, hs, _⟩
    let F := interpretBaseFunctor T
    have hTopEq : F.obj topPure = T.top := interpretObj_eq T DenOb.top
    have hNatEq : F.obj natPure = T.nat := interpretObj_eq T DenOb.nat
    let eT : Iso (C := E) (F.obj topPure) T.top := eqToIso hTopEq
    let eN : Iso (C := E) (F.obj natPure) T.nat := eqToIso hNatEq
    have hZeroMap : E.comp eN.hom (F.map zeroPure) = E.comp T.zero eT.hom := by
      have hm := eqToIso_denMor hTopEq hNatEq DenMor.zero
      have hMap : F.map zeroPure = E.comp eN.inv (E.comp T.zero eT.hom) :=
        @interpretMap_denotes E T topPure natPure ⟨Mor.zero, Mor.zero_isPure⟩ _ hm
      rw [hMap, ← E.assoc, eN.inv_hom, E.id_comp]
    have hSucMap : E.comp eN.hom (F.map sucPure) = E.comp T.suc eN.hom := by
      have hm := eqToIso_denMor hNatEq hNatEq DenMor.suc
      have hMap : F.map sucPure = E.comp eN.inv (E.comp T.suc eN.hom) :=
        @interpretMap_denotes E T natPure natPure ⟨Mor.suc, Mor.suc_isPure⟩ _ hm
      rw [hMap, ← E.assoc, eN.inv_hom, E.id_comp]
    let eT₀ : Iso (C := E) (F.obj T₀) T.top := Iso.trans (F.mapIso tIso) eT
    let eN₀ : Iso (C := E) (F.obj N₀) T.nat := Iso.trans (F.mapIso nIso) eN
    refine isNNO_of_iso T.nno_isNNO eT₀ eN₀ ?_ ?_
    · calc
        E.comp eN₀.hom (F.map z₀)
          = E.comp eN.hom (E.comp (F.map nIso.hom) (F.map z₀)) := by
            dsimp [eN₀, Iso.trans, Functor.mapIso]; rw [E.assoc]
        _ = E.comp eN.hom (E.comp (F.map zeroPure) (F.map tIso.hom)) := by
            rw [← F.map_comp, hz, F.map_comp]
        _ = E.comp (E.comp eN.hom (F.map zeroPure)) (F.map tIso.hom) := (E.assoc _ _ _).symm
        _ = E.comp (E.comp T.zero eT.hom) (F.map tIso.hom) := by rw [hZeroMap]
        _ = E.comp T.zero eT₀.hom := by
            dsimp [eT₀, Iso.trans, Functor.mapIso]; rw [E.assoc]
    · calc
        E.comp eN₀.hom (F.map s₀)
          = E.comp eN.hom (E.comp (F.map nIso.hom) (F.map s₀)) := by
            dsimp [eN₀, Iso.trans, Functor.mapIso]; rw [E.assoc]
        _ = E.comp eN.hom (E.comp (F.map sucPure) (F.map nIso.hom)) := by
            rw [← F.map_comp, hs, F.map_comp]
        _ = E.comp (E.comp eN.hom (F.map sucPure)) (F.map nIso.hom) := (E.assoc _ _ _).symm
        _ = E.comp (E.comp T.suc eN.hom) (F.map nIso.hom) := by rw [hSucMap]
        _ = E.comp T.suc eN₀.hom := by
            dsimp [eN₀, Iso.trans, Functor.mapIso]; rw [E.assoc]

noncomputable def interpretFunctorOfTopos {E : Category.{u, v}}
    (hE : ToposWithNNO E) : LogicalFunctor pureCat E :=
  interpretFunctor (StdTopos.ofToposWithNNO hE)

end InterpretationFunctor

end Protop.FreeTopos
