# Protop Free Elementary Topos with NNO (`Protop/FreeTopos/`)

This document explains the mathematical construction and proof architecture of Track C: **`pureCat` is bi-initial in the 2-category of elementary toposes with a natural numbers object (`ToposWithNNO`)**, formalized with zero Mathlib dependencies.

---

## 1. The Categorical Interface (`Protop/FreeTopos/Category.lean`)

- **`Category.{u, v}`**: Universe-polymorphic categories with objects in `Type u` and hom-sets in `Type v`.
- **Standard universal properties in `Prop`**: `IsTerminal`, `IsProduct`, `IsPullback`, `IsExponential`, `IsSubobjectClassifier`, `IsNNO`. Every structure field of `ToposWithNNO C` is an ordinary existence statement in `Prop`—there are **no extra syntactic or primitive image fields** on target toposes.
- **`LogicalFunctor C D`**: Preserves terminal objects, binary products, pullbacks, exponentials, subobject classifiers, and NNOs.
- **`NatIso F G` and `IsBiInitial.{u, v, u₀, v₀} I`**: For any `(E : Category.{u, v}, hE : ToposWithNNO E)`,
  1. there exists a logical functor `F : LogicalFunctor I E` (`Nonempty (LogicalFunctor I E)`), and
  2. for any two logical functors `F, G : LogicalFunctor I E`, there exists a **unique** natural isomorphism `α : NatIso F.toFunctor G.toFunctor` (`∃ α, ∀ β, β = α`).

Notice that `ToposWithNNO` does not demand chosen limit/exponential operators in data (`StdTopos` is derived only internally inside proofs via `Classical.choice` in `ToposLogic.lean`), and `LogicalFunctor` does not demand strict equality of chosen objects—only preservation of the universal properties.

---

## 2. The Pure Syntactic Quotient Category (`Protop/FreeTopos/SyntacticTopos.lean`)

Protop's internal syntax (`RawOb`, `RawMor`, `RawProof`, typed as `Ob`, `Mor X Y`, `Proof f g`) carries both the elementary-topos primitives and the optional countable-choice rule `Proof.acNat`. The pure fragment is sliced statically by `isPure = true`.

- **Objects (`PureOb`)**: Subtype `{ X : Ob // X.isPure = true }`.
- **Morphisms (`PureHom X Y`)**: Quotient of `{ f : X ⟶ Y // f.isPure = true }` modulo syntactic provable equality `∃ p : f ≅ g, p.isPure = true`.
- **Topos structure (`pureToposWithNNO : ToposWithNNO pureCat`)**:
  - Terminal `topPure` (`Ob.top`), binary pullbacks via `Ob.fib f g`, products via pullbacks over `topPure`, exponentials `Y ^ₜ X`, NNO `natPure` (`Ob.nat`, `zeroPure`, `sucPure`), and subobject classifier `omegaPure` (`Ob.omega`, `truePure`).
  - Classifier uniqueness for an arbitrary monomorphism `m : X ⟶ Y` uses `Proof.chiUnique` together with `Mor.omega m`.

---

## 3. Primitive Coherence & Impredicative Image Equivalence (`Protop/FreeTopos/PrimitiveCoherence.lean`)

While standard `ToposWithNNO` only specifies finite limits, exponentials, Ω, and NNO, Protop's pure syntax also includes four derived primitive constructors: `Mor.im`, `Mor.imDescParam`, `Proof.imIntro`, `Proof.imElimParam`, `Proof.imDescParamBeta`, plus `Proof.diagElim` (and proof witnesses embedded inside `fib`/`chi`/`omega`/`imDescParam`). To interpret `pureCat` into an arbitrary `ToposWithNNO` **without** requiring extra fields on `ToposWithNNO`, `PrimitiveCoherence.lean` proves two theorems:

1. **Zero-axiom syntactic coherence (`collectAxioms = []`, `isPure = true`):**
   - `imageParamMap_cancel`: `id_P × imageLift p` is cancellable on the right by `Proof.imElimParam`.
   - `imDescParam_unique`: any arrow satisfying the descent equation equals `Mor.imDescParam p f hResp`.
   - Witness independence: `imDescParam_witnessIndependent`, `fib_witnessIndependent`, `chi_witnessIndependent`, `omegaOf_witnessIndependent`.
   - **Impredicative image equivalence (`im_eq_impredicative`)**: inside pure internal logic,
     ```
     (Mor.im p) ≅ imImpred p
     where imImpred p := ∀ r : Ω, (∀ e : E, p(e) = b ⇒ r) ⇒ r
     ```
2. **Quotient-level categorical lifts (`[propext, Classical.choice, Quot.sound]`):**
   - `imageParamMap_isEpi : IsEpi (C := pureCat) ...` — `Mor.imDescParam` satisfies the categorical universal property of descent along the regular epimorphism `id_P × imageLift p`.
   - `im_eq_impredicative_hom`: equality in `pureCat.Hom B omegaPure` between the primitive image classifier `Mor.im p` and the impredicative formula built solely from `∧ₜ`, `=ₜ`, `⇒ₜ`, `∀` (which only use finite limits, exponentials, and Ω).

---

## 4. Arbitrary-Topos Logic & Simultaneous Soundness Induction

### `Protop/FreeTopos/ToposLogic.lean`
Given `(E : Category.{u, v}, hE : ToposWithNNO E)`, `StdTopos.ofToposWithNNO hE` extracts pullback-based standard combinators (using `Classical.choice` inside `ToposLogic.lean`) so binary products align definitionally with Protop's pullback-over-terminal encoding (`pb (bang X) (bang Y)`). Inside `StdTopos E`, `ToposLogic` builds:
- Categorical subobject logic (`∧`, `⇒`, `=`, `∀` via exponential transposes + universal quantification as right adjoint to weakening).
- The impredicative image classifier `toposIm f' : Y' → Ω` and kernel-pair descent `imDescParam f' ...` with its uniqueness theorem, purely from standard topos axioms (`IsSubobjectClassifier`, `IsExponential`, `IsPullback`).

### `Protop/FreeTopos/Interpretation.lean`
Rather than assuming chosen structures agree definitionally or indexing a recursive evaluator by `WfOb`/`WfMor` proofs in `Type` (which live in `Prop`!), `Interpretation.lean` defines **`Prop`-valued mutual graph relations** `DenOb : RawOb → E.Obj → Prop` and `DenMor : RawMor → (X' Y' : E.Obj) → E.Hom X' Y' → Prop`:
- `denOb_unique` and `denMor_unique` establish functionality modulo `Eq`.
- **`wfOb_denotes`, `wfMor_denotes`, and `wfProof_sound`** are proved by **simultaneous mutual induction** over pure `WfOb`/`WfMor`/`WfProof` derivations!
- Why simultaneous? Well-typed objects (`Ob.fib f g`) depend on morphisms (`f`, `g`), morphisms (`Mor.fib ... p`, `Mor.chi m mono`, `Mor.imDescParam p f hResp`) carry embedded equational proofs (`p`, `mono`, `hResp`), and proofs depend on well-formed morphisms and objects. Notably, the `.omega` case verifies `IsMono f'` from `WfProof mono ...` (`IsMono f' ↔ π₁ = π₂`), and `.im`/`.imDescParam` interpret directly via `ToposLogic`'s impredicative image in `E`.
- **`interpretFunctorOfTopos hE : LogicalFunctor pureCat E`** packages the induced quotient-level functor and verifies preservation of all 6 topos structures (`ToposWithNNO`).

---

## 5. Unrestricted `NatIso` Uniqueness & Bi-Initiality (`Protop/FreeTopos/Freeness.lean`)

Given **any** two logical functors `F, G : LogicalFunctor pureCat E` into `(E, hE)`:
1. **`logicalFunctor_im_eq_toposIm`**: Any logical functor preserves equality, implication, universal quantification, and kernel pairs, hence automatically maps `Mor.im p` to the impredicative image `toposIm` in `E` and preserves `imageParamMap` epimorphisms—even though `LogicalFunctor` has no `im`-preservation field!
2. **`CanIso F G X e`**: A canonical-isomorphism invariant (`Iso (F.obj X) (G.obj X)`) requiring compatibility with the structure maps of `X`:
   - For `.top`, `.nat`, `.omega`: preservation of the terminal/NNO/classifier universal property (`isTerminal_unique_iso`, `isNNO_unique_iso`, `isClassifier_unique_iso`).
   - For `.exp Y X` and `.fib f₀ g₀`: square compatibility with evaluation (`evalPure`) and pullback projections (`pi1`/`pi2`), using `CanIso` witnesses on subobjects.
3. **`canIso_unique`**: Any two `Iso`s satisfying `CanIso F G X e` are equal, proved by induction on `X.wf` (`wfOb_canIso_unique`).
4. **Simultaneous induction on `WfOb` and `WfMor`**: `wfOb_canIso` constructs a canonical isomorphism at every pure object, and `wfMor_canIso_nat` proves naturality `E.comp (G.map f) eX.hom = E.comp eY.hom (F.map f)` on **all 16 raw morphism constructors** (`id`, `comp`, `bang`, `pi1`, `pi2`, `fib`, `eval`, `curry`, `zero`, `suc`, `natRec`, `true`, `chi`, `omega`, `im`, `imDescParam`)! Crucially, `imDescParam` naturality follows from `logicalFunctor_im_eq_toposIm` + `IsEpi` cancellation in `E`.
5. **`canonicalNatIso`**, **`canonicalNatIso_unique`**, and **`pureCat_isBiInitial.{u, v} : IsBiInitial.{u, v, 0, 0} pureCat`**: For any `β : NatIso F.toFunctor G.toFunctor`, preserving the topos structures forces `CanIso F G X (β.app X)` at every `X : PureOb`, so `β = canonicalNatIso T F G`. Thus bi-initiality holds over all **unrestricted** `LogicalFunctor`s and `NatIso`s in arbitrary universes `(u, v)`.

---

## 6. Exact Trust, Axiom, and Import Boundary

- **Zero Mathlib dependencies:** Only Lean 4 standard library and Protop core modules are used.
- **Strict foundational axioms:**
  - `Protop/FreeTopos/PrimitiveCoherence.lean` Sections 1–2 (`imageLift`, `imageParamMap`, `imageParamMap_cancel`, `imDescParam_unique`, witness-independence proofs, and `im_eq_impredicative`) depend on **zero Lean axioms** (`collectAxioms = []`).
  - `pureCat`, `pureToposWithNNO`, `imageParamMap_isEpi`, `im_eq_impredicative_hom`, `StdTopos.ofToposWithNNO`, `interpretFunctorOfTopos`, `canonicalNatIso`, `canonicalNatIso_unique`, and `pureCat_isBiInitial.{u, v}` depend only on Lean's standard foundational axioms **`[propext, Classical.choice, Quot.sound]`** (audited fail-closed in [`Tests/AxiomAudit.lean`](../Tests/AxiomAudit.lean)).
- **Exact import closure of `Protop.FreeTopos.Freeness`:**
  - **Imports:** `Protop.Raw`, `Protop.Syntax`, `Protop.Combinators`, `Protop.Purity`, `Protop.Pure.Core`, `Protop.Internal.{Core, Logic}`, and `Protop.FreeTopos.{Category, SyntacticTopos, PrimitiveCoherence, ToposLogic, Interpretation}` (plus `Protop.VM.CEK` and `Protop.VM.CompileCore` transitively through `Protop.Syntax`'s zero-axiom cached expression fields, and `Lean.Elab.Tactic` via `Protop.Purity`'s `prove_pure`).
  - **Completely excluded:** **`Protop.Eff.*`**, **`Protop.Canonicity.Freyd`**, **`Protop.AC`**, and **`Protop.Analysis.RealsAC`**.
- **Independent non-collapse check:** In [`Tests/FreeToposTests.lean`](../Tests/FreeToposTests.lean), `Protop.FreeTopos.Tests.SetModelProbe` constructs the concrete `Category.{1, 0}` topos `types` (`Type` / `→` / `Prop` / `Nat`) independently of `StdTopos`, and derives
  ```lean
  theorem pure_zero_ne_one_from_universal_property :
      zeroPure ≠ pureCat.comp sucPure zeroPure
  ```
  solely from `pureCat_isBiInitial.{1, 0}`—without touching `Protop.Eff` or `Protop.Canonicity.Freyd`.
