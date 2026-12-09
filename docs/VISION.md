# Protop: Vision, History, Topos Theory, and Realization in Lean 4

> **Historical & Architectural Note:** This document traces Protop's design history across earlier prototypes ([`brunjlar/protop`](https://github.com/brunjlar/protop), [`brunjlar/protop-idris`](https://github.com/brunjlar/protop-idris), [`brunjlar/protop-agda`](https://github.com/brunjlar/protop-agda), [`brunjlar/protop-reloaded`](https://github.com/brunjlar/protop-reloaded), and [`brunjlar/cubical-protop`](https://github.com/brunjlar/cubical-protop)), the structural obstacles observed in `--safe` Cubical Agda, and the Lean 4 realization in [`protop-lean`](../README.md).

---

## Contents

1. [The Vision: Computational Set-Theoretic Mathematics](#1-the-vision-computational-set-theoretic-mathematics)
2. [Chronicle of Earlier Attempts (2016–2025) and Presentations](#2-chronicle-of-earlier-attempts-20162025-and-presentations)
3. [Obstacles Encountered in `--safe` Cubical Agda (and How Lean 4 Avoids Them)](#3-obstacles-encountered-in---safe-cubical-agda-and-how-lean-4-avoids-them)
4. [Topos-Theoretic Results Behind Protop](#4-topos-theoretic-results-behind-protop)
5. [How Protop Compares to Agda, Lean, Rocq, and ZFC — An Honest Verdict](#5-how-protop-compares-to-agda-lean-rocq-and-zfc--an-honest-verdict)
6. [Realizing the Vision in `protop-lean` (Phases 1–4 Complete)](#6-realizing-the-vision-in-protop-lean-phases-14-complete)
7. [Where Protop Can Go Next](#7-where-protop-can-go-next)
8. [Repository & Presentation Index](#8-repository--presentation-index)

---

## 1. The Vision: Computational Set-Theoretic Mathematics

Protop (*"topos programming"*) grew out of a more than twenty-year dream, pursued through early experiments in Java, Python, C#, Common Lisp, Haskell, Idris, Agda, and Cubical Agda before finding its computational home in Lean 4.

The motivation articulated in Lars's presentations (*"Protop — Dependent Types through Topoi"*, Haskell eXchange 2017 and Regensburg Haskell Meetup 2018) begins with a cultural and foundational gap between type theory and everyday mathematics:

1. **Dependent type theories** make large parts of mathematics computational via the Curry–Howard correspondence, yet working mathematicians think in **sets**, **set comprehension** $\{x \in X \mid P(x)\}$, **quotients** $X / {\sim}$, and **unique existence** ($\forall x \in X.\; \exists! y \in Y.\; R(x, y)$ defines a function $f : X \to Y$).
2. **Elementary toposes with a natural numbers object (NNO)** capture this set-theoretic universe inside a tiny categorical signature:
   - **Finite limits:** a terminal object $\top$ (`*`), binary products / equalizers (equivalently $\top$ and pullbacks `Fib f g`),
   - **Exponentials:** internal function spaces $Y^X$,
   - **Subobject classifier:** $\mathrm{true} : \top \hookrightarrow \Omega$ giving set comprehension and higher-order intuitionistic logic,
   - **Natural numbers object:** $\top \xrightarrow{\mathrm{zero}} \mathbb{N} \xrightarrow{\mathrm{suc}} \mathbb{N}$, moving beyond finite sets to constructive analysis ($\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, function spaces, and more).

Protop therefore pursues **two goals at once**:

- **Syntactic generality:** Build objects, morphisms, and equational proofs using *only* the axioms valid in every elementary topos with an NNO. Because $\mathbf{Set}$ is such a topos, anything proved in Protop is automatically true in ordinary classical set theory.
- **Computational semantics:** Interpret those syntactic constructions in a model where closed morphisms $\top \longrightarrow \mathbb{N}$ *actually compute* concrete values—even when a morphism's very existence depends on an equational proof into $\Omega$.

### The Canonical Challenge: Computing `pred 42 = 41` via $\Omega$

In the 2017 and 2018 slides, Lars distilled the entire technical obstacle into one crisp pullback diagram:

```text
           !_{42}
    {42} ──────────────────────────► *
     │  ╲                            │
     │    ╲  42 ↦ 41 (red: ω)        │ true
     │      ▼                        ▼
     │       ℕ ───── ! _ℕ ─────────► *
     │       │                       │
     │   suc │ (monic)         true  │
     ▼       ▼                       ▼
    {42} ──► ℕ ────── χ_suc ───────► Ω
```

- Because $\mathrm{suc} : \mathbb{N} \to \mathbb{N}$ is monic, it has a characteristic morphism $\chi_{\mathrm{suc}} : \mathbb{N} \to \Omega$ making the inner square a pullback.
- Suppose we prove $\chi_{\mathrm{suc}} \circ 42 = \mathrm{true} \circ !_{\{42\}}$. By the universal property of the pullback, there must exist a unique morphism $\{42\} \to \mathbb{N}$ whose image under $\mathrm{suc}$ is $42$—namely, the predecessor $41$.
- Notice why ordinary Cartesian Closed Categories (CCCs) and even equalizers do *not* expose this problem:
  - In a CCC (`()`, `(a, b)`, `a -> b`), computation is plain $\lambda$-calculus.
  - Equalizers $\mathrm{Eq}_{f, g} = \{x \in X \mid f(x) = g(x)\}$ can be implemented naïvely by representing elements simply as $x \in X$ and *erasing* the proof that $f(x) = g(x)$.
  - **$\Omega$ breaks proof erasure.** If proofs are discarded, a proof of $\chi_{\mathrm{suc}}(42) = \mathrm{true}$ leaves behind no information with which to produce `41`. Yet *"somewhere in that proof, we probably mentioned the number 41."*

Hence Lars's central slogan from the 2017 slides:

> **"Take proofs seriously"** — make the witness information inside equality proofs explicit and give proofs computational content.

---

## 2. Chronicle of Earlier Attempts (2016–2025) and Presentations

Across roughly a decade on GitHub (following earlier prototypes in Java, Python, C#, and Common Lisp mentioned in `brunjlar/protop`), Protop evolved through five distinct repositories and two major slide decks:

| Era | Repository / Talk | Language / Paradigm | Key Idea & Furthest Milestone | Where It Stalled |
| :--- | :--- | :--- | :--- | :--- |
| Pre-2016 | *(pre-GitHub prototypes)* | Java, Python, C#, Common Lisp | Early attempts to model topos operations in mainstream languages | Lack of expressive type/proof infrastructure |
| Feb 2016 – Sep 2018 | [`brunjlar/protop`](https://github.com/brunjlar/protop) | Haskell (`GADTs`, `TypeFamilies`, `ConstraintKinds`, `Typeable`) | `IsSetoid`/`Functoid`, `IsObject`/`IsMorphism`/`IsProof`, `OPoint`/`OProof` carrying bidirectional witness maps, plus `Socrates` interactive builder | GHC choked on impredicativity across `OPoint`/`OProof` (forcing runtime `eqT'` casts); no totality or machine-checked soundness |
| Oct 2017 & Sep 2018 | [`brunjlar/talks`](https://github.com/brunjlar/talks) | Literate Haskell + LaTeX Beamer (`protop.lhs`) | *Protop — Dependent Types through Topoi* (`Haskell_eXchange_2017_Protop.pdf`, `Regensburg_Haskell_Meetup_Protop.pdf`) | — |
| Jun – Jul 2017 | [`brunjlar/protop-idris`](https://github.com/brunjlar/protop-idris) | Idris (`%default total`) | `Setoid`/`Morphoid` model (`add` computes), `Omega.idr` via subsingleton setoids, plus small STLC compiler in `Protop.Language` | Predicative universe/totality barriers quantifying `Omega` over `Setoid` |
| Jun 2018 – Jan 2020 | [`brunjlar/protop-agda`](https://github.com/brunjlar/protop-agda) | Agda | Switched to mutual inductive syntax (`Object`, `_⟶_`, `_≡_`) interpreted into `Setoid`s (`Point.agda`) | Holes remaining at `fib`, `χ`, `ω`, `mor` in `Point.agda` |
| Aug – Sep 2023 | [`brunjlar/protop-reloaded`](https://github.com/brunjlar/protop-reloaded) | Haskell (`GADTs` + `TypeFamilies`) | Type-indexed syntactic `Ob`/`Mor`/`Proof` (`Core.hs`, `Types.hs`) + `Point`/`compute` (`Points.hs`) for `T` and `N` | `FP` commented out; `O` (`Ω`) and `_^_` unimplemented |
| Jan 2020 – Apr 2025 | [`brunjlar/cubical-protop`](https://github.com/brunjlar/cubical-protop) (`master`, `677e345`) | `--safe` Cubical Agda | HIT free elementary topos + NNO (`Core.agda`), full `Hom→SUBS-Iso-Protop`, Freyd-style normalizer `record Norm` (`Norm.agda`) | Single remaining hole in `onNorm-ω` (`Norm.agda:548`) |
| Apr – May 2025 | [`brunjlar/cubical-protop`](https://github.com/brunjlar/cubical-protop) (`origin/new-syntax`, `9d5f357`) | `--safe` Cubical Agda | Explicit inductive `Ob`/`_⟶_`/`Proof` (`Syntax.agda`), quotiented Rezk-univalent category (`isUnivalentProtop`), stratified normalization (`Norm/NoOmega.agda`) | Could not close `no-ω-onPrf` over cut rules (`_⟫_`, `Χ`) |

### Key Highlights from Each Attempt

- **`brunjlar/protop` and the 2017–2018 Talks (`Haskell_eXchange_2017_Protop.pdf`, `Regensburg_Haskell_Meetup_Protop.pdf`):**
  - Modeled every object as a Haskell type equipped with an `IsSetoid` instance (`Proofs a`, `reflexivity`, `symmetry`, `transitivity`, `setLhs`, `setRhs`), morphisms as `Functoid`s (`onPoints` and `onProofs`), and equality proofs as `IsProof` instances producing `Proofs (Domain (TARGET p))`.
  - Crucially, `src/Protop/Core/Omega.hs` defined `OPoint` as a morphism packaged with a target point (`OPoint :: IsMorphism f => f -> DTarget f -> OPoint`), and `OProof` as a pair of morphisms together with **explicit bidirectional witness-transport functions**:
    ```haskell
    OProof :: (IsMorphism f, IsMorphism g)
           => f -> g -> DTarget f -> DTarget g
           -> ((DSource f, PTarget f) -> (DSource g, PTarget g))
           -> ((DSource g, PTarget g) -> (DSource f, PTarget f))
           -> OProof
    ```
    In retrospect, `OPoint`/`OProof` was **realizability in disguise**: proofs on $\Omega$ carried executable functions transporting witness pairs across equivalent subobjects, allowing `omega` to extract `41` from a proof that $\chi_{\mathrm{suc}}(42) = \mathrm{true}$.
  - Also included `Socrates` (`src/Socrates.hs`, `src/Protop/Logic/Socrates.hs`), an interactive scoped choice/proof assistant prototype for constructing `Object`, `Morphism`, `Proof`, `Lambda`, and `Sigma` entities step by step.

- **`brunjlar/protop-idris`:**
  - Built a clean `Setoid`/`Morphoid` category (`Examples.idr` runs `add` via `rec` and `curry`) alongside an experimental STLC language (`Protop/Language/{Core,TypeChecker,Compiler}.idr`).
  - `src/Protop/Setoids/Omega.idr` encoded points of $\Omega$ as dependent pairs `(s : Setoid ** (x : Points s) -> (y : Points s) -> Proofs s x y)` and proofs in $\Omega$ as pairs of functions `(Points s -> Points t, Points t -> Points s)`—anticipating the exact same computational interpretation of $\Omega$-equality in a dependently typed setting.

- **`brunjlar/protop-agda`:**
  - Introduced the clean three-sort syntactic presentation (`data Object`, `data _⟶_`, `data _≡_`) with pullbacks `Fib`, exponentials `_^_`, `true`, `χ`, and `ω` in `src/Protop/Syntax.agda`, separating syntax from the `Setoid` model (`Setoid.agda`, `Point.agda`).

- **`brunjlar/protop-reloaded`:**
  - Attempted a fresh GADT + `TypeFamilies` syntactic embedding in GHC (`Ob`, `Mor`, `Proof` in `Protop/Types.hs` and `Protop/Core.hs`), evaluating `Point`s in `Protop/Points.hs` for `T` and `N`, before halting right at `Fib` (`FP`) and `O`.

- **[`brunjlar/cubical-protop`](https://github.com/brunjlar/cubical-protop):**
  - **`master` (`677e345`, Apr 13, 2025):** Took advantage of Higher Inductive Types (HITs) in Cubical Agda to define the free elementary topos with NNO directly as a quotiented category in `src/Protop/Core.agda` (`0`-truncated Hom-sets, path constructors for every categorical equation). Finished proving all elementary topos structure—finite limits, exponentials, NNO, epi-mono factorization, and the subobject classifier isomorphism `Hom→SUBS-Iso-Protop` (`Omega.agda`)—and built a Freyd-cover normalizer `record Norm` in `src/Protop/Norm.agda`, getting all the way down to **a single hole** in `onNorm-ω` (`Norm.agda:548`).
  - **`origin/new-syntax` (`9d5f357`, May 29, 2025):** Pivoted 20 commits further to an explicit inductive `Ob`/`_⟶_`/`Proof` AST (`Syntax.agda`), quotiented Hom-sets (`_⇒_`), a Rezk-univalent object type (`isUnivalentProtop` in `Core/Univalence.agda`), and a stratified normalization system (`Norm/Base.agda`, `Norm/Class.agda`, `Norm/NormSystem.agda`) trying to normalize an $\omega$-free fragment (`Norm/NoOmega.agda`) first—stalling on `no-ω-onPrf`.

---

## 3. Obstacles Encountered in `--safe` Cubical Agda (and How Lean 4 Avoids Them)

Both stalls in `cubical-protop` reflect concrete design, universe, and recursion obstructions encountered in those Agda encodings:

```text
  master (Norm.agda)                   origin/new-syntax (NoOmega.agda)
  ──────────────────                   ────────────────────────────────
  norm Ω = Subs {C = Protop} ⊤         P : f ≅ g  (inductive Proof tree)
     │                                    │
     ▼                                    ▼
  onNorm-ω needs witness from          Cut rules (_⟫_, Χ) let an ω-free
  MonoRel inside Prop truncation       proof detour through terms WITH ω
     │                                    │
     ▼                                    ▼
  Calls (onNorm v tt) on non-          no-ω-onPrf cannot close over
  structurally-smaller v (line 548)    arbitrary cuts (lines 62–75)
```

These were serious structural difficulties for a `--safe` Cubical Agda normalizer, falling into three concrete categories observed directly in `cubical-protop`:

### 1. Predicativity vs. Impredicativity

In an elementary topos, arbitrary subobjects of an object $Y$ correspond to morphisms $Y \to \Omega$ ($\mathrm{Sub}(Y) \cong \mathrm{Hom}(Y, \Omega)$), and in particular global points $\top \to \Omega$ classify subobjects $m : X \hookrightarrow \top$ of $\top$ itself (including pullbacks involving $\Omega$ and exponentials $\Omega^X$).

- In `--safe` Cubical Agda, `Ob` and `_⟶_` live in `Type₀`, so `Subs {C = Protop} ⊤` (quantifying over *all* objects `X : Ob`) lives one universe higher in **`Type₁`** (`record Norm (X : Obj) : Type₁`).
- Universe-polymorphic or predicative stratification clashes directly with forming power objects $\Omega^X$ and arbitrary-formula subobjects at the same level as `Ob`.
- In **Lean 4**, `Prop : Type 0` is **impredicative**: a predicate `Val → Prop` lives in `Type 0` regardless of how many object/function quantifiers it contains, so $\Omega$ stays in `Type 0` without universe bumps.

### 2. Non-Structural Recursion, Cut Rules, and Metatheoretic Scope

Two concrete proof-engineering blocks stopped the Cubical Agda normalizers directly:

- In `master` (`Norm.agda:548`), `onNorm-ω` needed to call `onNorm` on a witness extracted from `MonoRel` inside a propositionally truncated subobject — a term that is not structurally smaller than the syntax under recursion, blocking Agda's termination checker.
- In `origin/new-syntax` (`NoOmega.agda:62–75`), equality proofs (`Proof`) in $\mathcal{F}$ contain **cuts** (transitivity `_⟫_`, composition `CONG`, and `Χ`-uniqueness): two $\omega$-free morphisms can be proved equal via an intermediate morphism that uses `ω` or arbitrary subobjects. Without an independent cut-elimination theorem, even proofs between $\omega$-free terms cannot be structurally restricted to $\omega$-free witnesses.
- **Careful scope note on consistency and impossibility:** Merely exhibiting a surjection `onNorm : (x : ⊤ ⟶ ℕ) → Σ[ n ∈ Nat ] (nat→point n ≡ x)` is **not** enough by itself to deduce consistency (`numeral 0 ≠ numeral 1`), because a trivial collapsed target (`numeral _ := ()`, `onNorm _ := ⟨0, rfl⟩`) satisfies that type without axioms unless numeral separation and equality compatibility are also proved. Likewise, while predicativity/termination blocks in the two attempted Cubical Agda architectures motivated moving to Lean 4, establishing a general impossibility theorem across *all* possible `--safe` Cubical Agda encodings would require a separate formal metatheoretic proof with explicit theory interpretations.
- **How Lean 4 resolves the architectural problem:** Separating executable untyped compilation (`compileMor`/`compileProof`) from Lean's impredicative `Prop : Type 0` semantics (`Protop/Eff/`) and Freyd gluing (`Protop/Canonicity/Freyd.lean`) avoids the HIT recursion block while proving soundness, consistency, and mathematical pure canonicity inside Lean's kernel.

### 3. Homotopy and Coherence Overhead

Cubical Agda treats every type as an $\infty$-groupoid. Doing 1-categorical elementary topos theory inside Cubical Agda forces every equality over dependent objects (`Core/Mor.agda`, `Norm.agda`) to carry `SquareP` fillers, `transp` transport paths, and `isSet` truncation witnesses (`--cubical --safe` also took minutes just to cold-check `Omega.agda`).

---

## 4. Topos-Theoretic Results Behind Protop

One of the richest discoveries of reviewing all five repositories together is how closely Lars's independent design intuitions rediscovered classic theorems of categorical logic from the 1970s and 1980s.

### 1. Freyd's Free Topos & Artin Gluing (`cubical-protop/src/Protop/Norm.agda`)

- **The theorem (Freyd 1978; Lambek & Scott 1986, *Introduction to Higher Order Categorical Logic*):**
  The free elementary topos with NNO ($\mathcal{F}$) satisfies the **existence property**, **disjunction property**, and **numeral property**:
  $$\mathrm{Hom}_{\mathcal{F}}(\top, \mathbb{N}) \cong \mathbb{N}.$$
- **The proof technique:** Take the **Freyd cover** (also called **sconing**, a special case of **Artin gluing** $\mathbf{Set} \downarrow \Gamma$) along the global-sections functor $\Gamma = \mathrm{Hom}_{\mathcal{F}}(\top, -) : \mathcal{F} \to \mathbf{Set}$. Objects of the glued category are pairs $(X, S, \alpha : S \to \Gamma(X))$, and the universal property of $\mathcal{F}$ gives a logical functor $\mathcal{F} \to \mathbf{Set} \downarrow \Gamma$ projecting back to $\mathcal{F}$—so every global element of $\mathbb{N}$ in $\mathcal{F}$ is lifted to an honest $n \in \mathbb{N}$.
- **What Lars independently built:** `record Norm (X : Obj)` in `cubical-protop/src/Protop/Norm.agda`—with fields `NSet : Type`, `NMap : NSet → ∣ X ∣`, and `NMono`—*is* the Freyd cover!
- **Why Lean 4 gluing alone isn't enough for execution:** If you simply translate `Norm.agda` into Lean 4 using `Prop : Type 0`, Lean 4 lets you *prove* $\mathrm{Hom}_{\mathcal{F}}(\top, \mathbb{N}) \cong \mathbb{N}$ cleanly without universe errors—**but it still will not run under `#eval`!** Because `Prop` is erased at runtime in Lean 4, extracting the witness from `Subs {C = Protop} ⊤` (`∃! x, ...`) inside `onNorm-ω` falls back on `Classical.choice`, making the normalizer `noncomputable`.

### 2. Hyland's Effective Topos ($\mathbf{Eff}$, 1982) & Realizability

- **First, a crucial terminology point:** It is the ***Effective*** **Topos** ($\mathbf{Eff}$), **not** the *"Efficient"* Topos! In logic and computability theory, *"effective"* means *computable by an effective procedure* (Turing/$\lambda$-computable), *not* fast. In fact, realizers extracted from proofs often carry substantial proof-witness overhead ("effective, not efficient").
- **The exact syntax–semantics relationship between Protop and $\mathbf{Eff}$:**
  - **Protop's pure fragment ($\mathcal{F}$)** is the **syntax / language**: its pure syntactic quotient is the free elementary topos with a natural numbers object, formalized as **bi-initiality**. Any theorem or construction in the pure fragment uses only axioms valid in *every* elementary topos with NNO (and therefore holds in ordinary classical $\mathbf{Set}$); the optional internal `AC_ℕ` extension has a separate scope.
  - **Realizability toposes & Hyland's $\mathbf{Eff}$ (1982):** $\mathbf{Eff} = \mathrm{RT}(\mathcal{K}_1)$ (Martin Hyland, 1982) is a **specific topos** built as a realizability topos over Kleene's first algebra $\mathcal{K}_1$; more generally, any partial combinatory algebra $\mathcal{A}$ (including untyped $\lambda$/CEK calculi) induces a realizability topos $\mathrm{RT}(\mathcal{A})$ whose objects are sets equipped with PERs / realizability relations and whose morphisms are functions tracked by computable programs. `protop-lean` builds an explicit CEK realizability semantics (`Protop/Eff/`) modeled on this construction; a formal comparison of the CEK realizability model with Hyland's effective topos $\mathbf{Eff} = \mathrm{RT}(\mathcal{K}_1)$ remains open.
  - Because the pure syntactic quotient is **bi-initial**, every elementary topos with NNO admits a logical interpretation functor from it, and any two such functors are related by a unique natural isomorphism (`pureCat_isBiInitial`, proved in [`Protop/FreeTopos/Freeness.lean`](../Protop/FreeTopos/Freeness.lean)). Into a realizability model, this turns both morphisms and proofs into computable realizers.
- **What Lars independently rediscovered in 2017:** `OPoint` / `OProof` in `brunjlar/protop` (`src/Protop/Core/Omega.hs`) and `Omega.idr` in `protop-idris` were **untyped realizability in embryo**—storing explicit functions between witness pairs inside $\Omega$-equality proofs. What blocked Haskell in 2017 was trying to keep those realizers statically typed inside GHC's type system across impredicative quantifiers. Switching the target runtime to an **untyped** realizer VM (mirroring $\mathbf{Eff}$'s untyped PCA) removes the type-system bottleneck completely, while Lean 4's impredicative `Prop` proves on the meta-level that the untyped realizers are always well-typed and terminating!
- **Internal properties of $\mathbf{Eff}$ vs. $\mathbf{Set}$:**
  Inside $\mathbf{Eff}$, several famous non-classical or semi-classical principles hold:
  - *Anti-classical (false in $\mathbf{Set}$):* **Church's Thesis** (*"every function $\mathbb{N} \to \mathbb{N}$ is computed by an index/Turing machine"*) and Brouwer's theorem that every total function $\mathbb{R} \to \mathbb{R}$ is continuous. Protop intentionally does **not** assert these, so Protop math stays valid in $\mathbf{Set}$.
  - *$\mathbf{Set}$-compatible and computably realizable in $\mathbf{Eff}$:* **Countable Choice ($\text{AC}_{\mathbb{N}}$)**, **Dependent Choice ($\text{DC}$)**, and **Markov's Principle ($\text{MP}$)** (unbounded $\mu$-search when $\neg\neg\exists n,\, P(n)$ for decidable $P$).

### 3. Mitchell–Bénabou Internal Language & Kripke–Joyal Semantics

Every elementary topos comes with an internal higher-order intuitionistic type theory (the **Mitchell–Bénabou language**):

- Variables $x : X$ in context $\Gamma$ interpret as morphisms $\Gamma \to X$,
- Formulas $\varphi(x)$ interpret as predicates $\Gamma \times X \to \Omega$,
- Set comprehensions $\{x \in X \mid \varphi(x)\}$ interpret as pullbacks of $\mathrm{true} : \top \to \Omega$ along $\varphi$,
- Logical connectives ($\top, \bot, \land, \lor, \Rightarrow, \neg, =_X, \forall, \exists, \exists!$) compile purely out of `⊤`, `Fib`, `_^_`, and `Ω` (via impredicative encodings like $P \lor Q :\equiv \forall p : \Omega,\, (P \Rightarrow p) \Rightarrow (Q \Rightarrow p) \Rightarrow p$),
- Definite description (`the` / $\iota x.\, R(\gamma, x)$) compiles a proof of $\forall \gamma,\, \exists! y,\, R(\gamma, y)$ directly into a morphism $\Gamma \to Y$ via the subobject classifier extractor `ω`.

### 4. The Mikkelsen–Paré Theorem (1973–1974): Finite Colimits for Free

Elementary topos axioms mention only finite *limits*, exponentials, and $\Omega$—no sums, empty set, quotients, or coequalizers. Yet a classic theorem of Mikkelsen and Paré proves that **every elementary topos automatically has all finite colimits**:

- **Initial object / empty set:** $\emptyset := \{ u \in \top \mid \bot \}$,
- **Coproducts / sums:** $X + Y := \{ (A, B) \in \Omega^X \times \Omega^Y \mid (\exists! x,\, x \in A \land B = \emptyset) \lor (A = \emptyset \land \exists! y,\, y \in B) \}$,
- **Quotients $X / {\sim}$ and coequalizers:** the image of $q : X \to \Omega^X$, $x \mapsto \{y \in X \mid x \sim y\}$ (taking the smallest equivalence relation generated by $r_1, r_2 : R \to X$ via impredicative intersection in $\Omega^{X \times X}$),
- **Pushouts:** coequalizers of binary sums.

Remarkably, in $\mathbf{Eff}$, the impredicative disjunction $\lor$ compiles to a **Church-encoded tagged union**, so case splits on $X + Y$ and lifts out of $X / {\sim}$ **execute directly on the VM with zero new primitives or soundness axioms**.

### 5. Constructive Reals and Countable Choice ($\text{AC}_{\mathbb{N}}$) (Fourman–Ščedrov; Lubarsky 2007)

When doing constructive real analysis inside a topos, two classic constructions diverge unless $\text{AC}_{\mathbb{N}}$ is assumed:

- **Modulated Cauchy / Bishop reals ($\mathbb{R}_C$):** regular sequences $s : \mathbb{N} \to \mathbb{Q}$ with explicit error modulus (e.g. $|s(m) - s(n)| \le \frac{1}{m+1} + \frac{1}{n+1}$) quotiented by metric equivalence.
  - *Without $\text{AC}_{\mathbb{N}}$:* All concrete functions (`+`, `-`, `*`, `1/x` for $x \# 0$, `|x|`, `min`/`max`, `√x`, `exp`, `sin`, `cos`, `log`, `arctan`, `π`, `e`, Riemann integrals of uniformly continuous functions) work cleanly because they operate on explicit rational formulas/moduli. **However** (proved formally by Lubarsky, 2007), without $\text{AC}_{\mathbb{N}}$, $\mathbb{R}_C$ is **not provably Cauchy-complete** for *arbitrary* sequences $x : \mathbb{N} \to \mathbb{R}_C$, because extracting rational representatives from $\forall n.\; \exists q \in \mathbb{Q}.\; |x_n - q| < 2^{-n}$ cannot be done deterministically without choice (since $|x_n - q| < 2^{-n}$ is undecidable in $q$).
- **Dedekind reals ($\mathbb{R}_D$):** pairs of rational cuts $(L, U) \in \Omega^{\mathbb{Q}} \times \Omega^{\mathbb{Q}}$ that are inhabited, rounded, disjoint, and located ($q < r \Rightarrow q \in L \lor r \in U$).
  - *Without $\text{AC}_{\mathbb{N}}$:* $\mathbb{R}_D$ **is** purely Cauchy-complete without any choice (limits of cuts are formed directly via set comprehension), and in general sheaf toposes $\mathrm{Sh}(X)$, $\mathbb{R}_D$ is strictly larger than $\mathbb{R}_C$ (modeling the sheaf of continuous real-valued functions on $X$). Moreover, in $\mathbf{Eff}$, locatedness witnesses keep $\mathbb{R}_D$ computable!
- **Adding $\text{AC}_{\mathbb{N}}$ ($\mathbb{N}$ internally projective):**
  - In $\mathbf{Eff}$, every $n : \mathbb{N}$ has a **unique canonical realizer** (`Val.nat n`), making $\mathbb{N}$ internally projective. Thus $\text{AC}_{\mathbb{N}}$ is 100% sound and computably realized (building the section closure $\lambda n.\, \mathrm{extract}(r(n))$), valid in both $\mathbf{Set}$ and $\mathbf{Eff}$ (though no longer in general sheaf toposes $\mathrm{Sh}(X)$), and yields $\mathbb{R}_C \cong \mathbb{R}_D$ plus full Cauchy completeness of $\mathbb{R}_C$.

---

## 5. How Protop Compares to Agda, Lean, Rocq, and ZFC — An Honest Verdict

When evaluating whether Protop is genuinely interesting and distinct from existing proof assistants, three concrete differences stand out, balanced by three honest limitations:

### Why Protop Is Genuinely Different from Lean 4 / Rocq / Cubical Agda

1. **Unique existence ($\exists!$) computes automatically without a `Type`/`Prop` split:**
   - In **Lean 4 / Rocq**, `Prop` is erased at runtime. If you prove `∀ x, ∃! y, R x y` in `Prop`, turning that functional relation into a function `X → Y` requires `Classical.choice` (`noncomputable`) in general, from such a proof alone, killing evaluation. Users must manually separate computational `Type` witnesses from erased `Prop` proofs.
   - In **Protop**, functional relations *are* morphisms: `ω` / `the` extracts `41` directly from the proof that $\chi_{\mathrm{suc}}(42) = \mathrm{true}$.
2. **Impredicative set comprehension ($\Omega$ in the same universe):**
   - **Cubical Agda** *can* compute from unique existence (contractible $\Sigma$-types are not erased), **but** `--safe` Cubical Agda is predicative: forming power objects $\mathcal{P}(X) = \Omega^X$ or Dedekind cuts over arbitrary formulas bumps universe levels.
   - **Protop** has a genuine impredicative $\Omega$ and power objects $\Omega^X$ inside one category—just like Zermelo set theory—while remaining executable.
3. **First-class sets, quotients, and extensionality without homotopy overhead:**
   - In **Cubical Agda**, every type is a homotopy space/groupoid, dragging `isSet`, `SquareP`, and `transp` boilerplate into ordinary set constructions.
   - In **Protop**, everything is natively set-level with function extensionality, comprehension $\{x \in X \mid P(x)\}$, and quotients $X / {\sim}$ built in—and because $\mathbf{Eff}$ tracks quotients and cuts with realizers, textbook Dedekind reals $(L, U) \in \Omega^{\mathbb{Q}} \times \Omega^{\mathbb{Q}}$ remain computable.

### Candid Assessment: What Protop Is *Not* vs. Why It *Is* Worth Building

- **Where it is *not* new or practical:**
  - *Not a new pure-math theorem:* Freyd (1978), Hyland (1982), and Lambek–Scott (1986) already studied the existence property of the free elementary topos and computable realizability interpretations into $\mathbf{Eff}$ (arbitrary-topos bi-initiality for the pure fragment is proved in [`Protop/FreeTopos/Freeness.lean`](../Protop/FreeTopos/Freeness.lean), though an interpretation functor does not automatically establish a faithful embedding, and formal comparison between our CEK realizability model and $\mathbf{Eff} = \mathrm{RT}(\mathcal{K}_1)$ remains open); systems like Nuprl and Minlog also studied realizability extraction.
  - *Not for fast production numerics:* Extracted realizers carry proof-witness overhead ("effective, not efficient"). For high-speed verified computation, hand-written verified algorithms (such as `exact-reals-lean`) remain orders of magnitude faster.
  - *Not classical ZFC:* Elementary toposes are constructive/intuitionistic. Adding the Law of Excluded Middle ($\Omega \cong \top + \top$) breaks general computability (otherwise the halting problem would be decidable as a morphism $\mathbb{N} \to \Omega$).
- **Where it *is* genuinely rare, original, and worthwhile:**
  - *An end-to-end, machine-verified executable realization:* Textbooks establish on paper that the free topos is a programming language via Freyd gluing and Hyland realizability; `protop-lean` pairs a zero-Mathlib proof of free-topos bi-initiality (`pureCat_isBiInitial`), an untyped CEK realizer compiler with machine-checked realizability adequacy, constructive real/complex analysis with a certified fair FTA solver, and zero-axiom DAG-verifiable executable certified point readback across all five primitive shapes inside one self-contained Lean 4 artifact.
  - *A natural 10-year follow-up talk or paper:* *"Protop Revisited: Compiling and Verifying the Free Topos in Lean 4"*—bringing the 2017 Haskell eXchange vision to full fruition.

---

## 6. Realizing the Vision in `protop-lean` (Phases 1–4 Complete)

By combining **two cleanly separated layers** inside Lean 4 (`4.29.0`, pinned via Nix), `protop-lean` achieves both **zero-axiom execution** and **machine-checked computational adequacy**:

```text
  Internal Topos Syntax (Ob, Mor, Proof + optional AC_ℕ, tracked by isPure)
     │
     ├──► Layer 1: Zero-Axiom Compiler ──► Untyped Call-by-Value CEK VM
     │       (Protop/VM/CompileCore.lean,     (Protop/VM/CEK.lean)
     │        Protop/VM/Compile.lean)          → runs #eval / native binary
     │
     └──► Layer 2: Machine-Checked Soundness in CEK Realizability (Prop : Type 0)
             (Protop/Eff/Operational.lean, Semantics.lean, Soundness.lean)
              → proves VM always terminates with exact semantic natural
```

1. **Layer 1 — Zero-Axiom Executable Realizer Compiler & CEK VM:**
   - Explicit syntax (`RawOb`, `RawMor`, `RawProof` in [`Protop/Raw.lean`](../Protop/Raw.lean) — whose pure fragment includes primitive image, parameterized image-descent, and diagonal-elimination rules alongside the core topos-with-NNO signature), bundled into typed `Ob`, `Mor` / `⟶`, `Proof` / `≅` with lazy `Thunk` sharing in [`Protop/Syntax.lean`](../Protop/Syntax.lean).
   - Linear-time compiler (`compileMor`, `compileProof` in [`Protop/VM/CompileCore.lean`](../Protop/VM/CompileCore.lean) and [`Protop/VM/Compile.lean`](../Protop/VM/Compile.lean)) targeting a total small-step untyped call-by-value CEK machine ([`Protop/VM/CEK.lean`](../Protop/VM/CEK.lean)) with native binary/GMP `Nat` arithmetic (`Val.nat`, `NatOp`).
   - All syntax definitions, purity certificates (`isPure`), `compileMor`/`compileProof`, and O(1) closedness proofs depend on **zero Lean axioms** (not even `propext` or `Classical.choice`).

2. **Layer 2 — Standalone Machine-Checked Soundness in CEK Realizability:**
   - [`Protop/Eff/Operational.lean`](../Protop/Eff/Operational.lean) proves determinism and big-step laws for the CEK VM (`Steps.of_stripState`, `EvalClosedApp.to_evalNat`).
   - [`Protop/Eff/Semantics.lean`](../Protop/Eff/Semantics.lean) formalizes an explicit CEK realizability semantics modeled on Hyland's Effective Topos directly using Lean 4's impredicative `Prop : Type 0`: `RawEl .omega := Val → Prop`, with PER semantics `semOb` and denotation `semMor`. (Formal equivalence with $\mathbf{Eff} = \mathrm{RT}(\mathcal{K}_1)$ remains an open foundational milestone; arbitrary-topos bi-initiality for the pure fragment is proved independently in [`Protop/FreeTopos/Freeness.lean`](../Protop/FreeTopos/Freeness.lean).)
   - [`Protop/Eff/Soundness.lean`](../Protop/Eff/Soundness.lean) proves `soundMor`, `soundProof`, `adequacy_nat`, `adequacy` (closed-natural termination), `proof_sound_nat`, `eval_eq_of_proof`, `numeral_injective`, and syntactic consistency `consistent` (`¬ Nonempty (Mor.numeral 0 ≅ Mor.numeral 1)`), depending only on Lean's standard `[propext, Classical.choice, Quot.sound]`, with **zero `sorry`**, **zero `native_decide`**, and **zero `unsafe`/`@[implemented_by]`**. (Pure syntactic canonicity `pt ≅ Mor.numeral n`, `PureHom Ob.top Ob.nat ≃ Nat`, and existential witness extraction `pure_exists_witness` for `isPure = true` are proved separately in [`Protop/Canonicity/Freyd.lean`](../Protop/Canonicity/Freyd.lean).)

### How Phases 1–4 Built Out the System

- **Phase 1 — Core Syntax + Untyped Realizer VM:**
  Implemented `Ob` (`top`, `fib`, `exp`, `nat`, `omega`), `Mor`, `Proof` (including `chiUnique`, `im`, `imDescParam`, and `diagElim`), the CEK VM, `compileMor`/`compileProof`, and [`Protop/Examples.lean`](../Protop/Examples.lean), running `add`, `mul`, `predViaOmega`, and `predViaChiAndOmega` (`pred 42 = 41`) end-to-end.
- **Phase 2 — Machine-Checked Soundness & Adequacy:**
  Closed the mutual soundness proof across all syntax and proof constructors in our CEK realizability model, yielding certified termination (`adequacy_nat`, `adequacy`) and syntactic consistency (`consistent`).
- **Phase 3 — Mitchell–Bénabou DSL & Mikkelsen–Paré Finite Colimits:**
  Built internal intuitionistic higher-order logic (`∧ₜ`, `=ₜ`, `⇒ₜ`, `⇔ₜ`, `∀`, `⊥`, `¬ₜ`, `∨ₜ`, `∃`, `∃!`, `the` in [`Protop/Internal/Logic.lean`](../Protop/Internal/Logic.lean)), comprehension subobjects (`Comp`, `compInc`, `Valid`, `⊢ₜ` in [`Protop/Internal/Core.lean`](../Protop/Internal/Core.lean)), the `mb[...]` / `mb_sub{...}` macro DSL ([`Protop/Internal/DSL.lean`](../Protop/Internal/DSL.lean)), all finite colimits (`emptyOb` / `∅ₜ`, `coprodOb` / `+ₜ`, `quotOb`, `coeqOb`, `pushoutOb` in [`Protop/Internal/Colimits.lean`](../Protop/Internal/Colimits.lean)), and diagonal-aware VM specialization (`O(1)` static closedness proofs).
- **Phase 4 — Constructive Analysis, Pure-Core vs. Optional `AC_ℕ`, and VM Optimization:**
  - **Compiler-accelerated Peano NNO:** Kept pure Peano `zero`/`suc`/`natRec` in `Syntax.lean` (so induction proofs stay standard) while compiling recognized Peano arithmetic patterns (`numeral`, `add`, `mul`, `sub`, `div`, `mod`, `sqrt`, etc. via [`Protop/NatArith.lean`](../Protop/NatArith.lean) and `CompileCore.lean`) to native `NatOp` VM instructions backed by realizability soundness proofs.
  - **Pure Fragment vs. Opt-In `AC_ℕ`:** Rather than splitting into two codebases, [`Protop/Purity.lean`](../Protop/Purity.lean) attaches a zero-axiom static `isPure : Bool` check. All of `ℕ`, `ℤₜ`, `ℚₜ`, `ℝ_C`, `ℝ_D`, `cauchyToDedekind : ℝ_C ⟶ ℝ_D`, and regular-sequence completeness `realDLimSpec` carry `isPure = true` theorems. Opting into [`Protop/AC.lean`](../Protop/AC.lean) adds internal countable choice (`Proof.acNat` / `acNatLogicValid`), proving `ℝ_C ≅ ℝ_D` (`dedekindToCauchy : ℝ_D ⟶ ℝ_C`) and `realCLim` in [`Protop/Analysis/RealsAC.lean`](../Protop/Analysis/RealsAC.lean).
  - **Constructive Number Tower & VM Scaling:** Built `ℤₜ` ([`Int.lean`](../Protop/Analysis/Int.lean)), `ℚₜ` ([`Rat.lean`](../Protop/Analysis/Rat.lean)), `ℝ_C` ([`CauchyReal.lean`](../Protop/Analysis/CauchyReal.lean) — ring/arithmetic operations, order, `sqrt2C_sq`, and domain-restricted `floorAwayFromGrid`/`roundNearInt`), and `ℝ_D` ([`DedekindReal.lean`](../Protop/Analysis/DedekindReal.lean) — `sqrt2D_sq` and pure `realDLimSpec`), plus lazy `Thunk` sharing and proof-erasure/delay combinators (`Mor.delay`, `Proof.delayFalse`). In host measurements (not formal resource bounds), all **31** checks in [`Main.lean`](../Main.lean) ran in ~`0.7 s`–`1.2 s` and ~`1.1 GiB`–`1.6 GiB` peak RSS across hosts.

### Benchmark Snapshot (`.lake/build/bin/protop`)

Selected outputs from running the built native binary (`./.lake/build/bin/protop`, where all 31 checks pass):

| Benchmark | Result | CEK Steps | Layer / Status |
| :--- | :---: | :---: | :--- |
| `add 17 25` | `42` | `53` | Core NNO (accelerated) |
| `mul 6 7` | `42` | `53` | Core NNO (accelerated) |
| `pred 42 via ω` | `41` | `121` | Subobject classifier extraction (`ω`) |
| `pred 42 via Χ-uniqueness + ω` (bwd / fwd) | `41` | `450` / `522` | `chiUnique` + `ω` extraction |
| `predDSL 42 (mb_sub + the)` | `41` | `5,812` | Mitchell–Bénabou macro DSL |
| `copair (+10) (*2) (inr 21)` | `42` | `23,409` | Impredicative coproduct (`+ₜ`) |
| `quotLift pred (proj 42)` / `coeqLift pred (proj 42)` | `41` | `221` / `221` | Topos quotient & coequalizer |
| `pushoutLift id pred (inr 42)` | `41` | `23,886` | Finite colimit pushout |
| `42 / 5` & `isqrt 20000` (pure) | `8` & `141` | `77` & `265` | Pure `ℕ` arithmetic |
| `floor (1000 * √2_C)` (pure) | `1414` | `282,157` | Pure modulated Cauchy real (`ℝ_C`) |
| `round (√2_C * √2_C)` (pure) | `2` | `50,859` | Pure `ℝ_C` multiplication |
| `round (√2_D * √2_D)` via `AC_ℕ` | `2` | `669,537` | Dedekind cuts (`ℝ_D`) via `AC_ℕ` isomorphism |
| `round (10 * √2_D)` via `AC_ℕ` | `14` | `488,749` | Dedekind cuts (`ℝ_D`) via `AC_ℕ` isomorphism |

### Module Map (`protop-lean` v1.0.0: 53 library/entrypoint Lean files + 10 test/example files)

| Area | Key Modules |
| :--- | :--- |
| **Free Topos Syntax & Purity** | [`Protop/Raw.lean`](../Protop/Raw.lean), [`Protop/Syntax.lean`](../Protop/Syntax.lean), [`Protop/Combinators.lean`](../Protop/Combinators.lean), [`Protop/Purity.lean`](../Protop/Purity.lean), [`Protop/Pure/Core.lean`](../Protop/Pure/Core.lean), [`Protop/NatArith.lean`](../Protop/NatArith.lean), [`Protop/Examples.lean`](../Protop/Examples.lean) |
| **Untyped Realizer VM** | [`Protop/VM/CEK.lean`](../Protop/VM/CEK.lean), [`Protop/VM/CompileCore.lean`](../Protop/VM/CompileCore.lean), [`Protop/VM/Compile.lean`](../Protop/VM/Compile.lean) |
| **`Eff` Soundness & Adequacy** | [`Protop/Eff/Operational.lean`](../Protop/Eff/Operational.lean), [`Protop/Eff/Semantics.lean`](../Protop/Eff/Semantics.lean), [`Protop/Eff/Soundness.lean`](../Protop/Eff/Soundness.lean) |
| **Canonicity, Proof Checkers & Executable Readback** | [`Protop/Canonicity/Freyd.lean`](../Protop/Canonicity/Freyd.lean), [`Protop/Canonicity/NormalForms.lean`](../Protop/Canonicity/NormalForms.lean), [`Protop/Canonicity/ProofCheck.lean`](../Protop/Canonicity/ProofCheck.lean), [`Protop/Canonicity/DagCheck.lean`](../Protop/Canonicity/DagCheck.lean), [`Protop/Canonicity/FastChecks.lean`](../Protop/Canonicity/FastChecks.lean), [`Protop/Canonicity/Readback.lean`](../Protop/Canonicity/Readback.lean), [`Protop/Canonicity/ReadbackTermination.lean`](../Protop/Canonicity/ReadbackTermination.lean) |
| **Uniform Representation & Point Readers** | [`Protop/Canonicity/Representation.lean`](../Protop/Canonicity/Representation.lean), [`Protop/Canonicity/PointReadback.lean`](../Protop/Canonicity/PointReadback.lean), [`Protop/Canonicity/PointReadbackBridge.lean`](../Protop/Canonicity/PointReadbackBridge.lean), [`Protop/Canonicity/DerivedReadback.lean`](../Protop/Canonicity/DerivedReadback.lean), [`Protop/Canonicity/DerivedReadbackBridge.lean`](../Protop/Canonicity/DerivedReadbackBridge.lean) |
| **Free-Topos Bi-Initiality** | [`Protop/FreeTopos/Category.lean`](../Protop/FreeTopos/Category.lean), [`Protop/FreeTopos/SyntacticTopos.lean`](../Protop/FreeTopos/SyntacticTopos.lean), [`Protop/FreeTopos/PrimitiveCoherence.lean`](../Protop/FreeTopos/PrimitiveCoherence.lean), [`Protop/FreeTopos/ToposLogic.lean`](../Protop/FreeTopos/ToposLogic.lean), [`Protop/FreeTopos/Interpretation.lean`](../Protop/FreeTopos/Interpretation.lean), [`Protop/FreeTopos/Freeness.lean`](../Protop/FreeTopos/Freeness.lean) |
| **Internal Logic, DSL & Colimits** | [`Protop/Internal/Core.lean`](../Protop/Internal/Core.lean), [`Protop/Internal/Logic.lean`](../Protop/Internal/Logic.lean), [`Protop/Internal/DSL.lean`](../Protop/Internal/DSL.lean), [`Protop/Internal/Colimits.lean`](../Protop/Internal/Colimits.lean), [`Protop/Internal/Examples.lean`](../Protop/Internal/Examples.lean) |
| **Optional `AC_ℕ` Extension** | [`Protop/AC.lean`](../Protop/AC.lean) |
| **Constructive Analysis** | [`Protop/Analysis/Nat.lean`](../Protop/Analysis/Nat.lean), [`Protop/Analysis/Int.lean`](../Protop/Analysis/Int.lean), [`Protop/Analysis/Rat.lean`](../Protop/Analysis/Rat.lean), [`Protop/Analysis/CauchyReal.lean`](../Protop/Analysis/CauchyReal.lean), [`Protop/Analysis/DedekindReal.lean`](../Protop/Analysis/DedekindReal.lean), [`Protop/Analysis/RealAlgebra.lean`](../Protop/Analysis/RealAlgebra.lean), [`Protop/Analysis/RealSqrt.lean`](../Protop/Analysis/RealSqrt.lean), [`Protop/Analysis/Complex.lean`](../Protop/Analysis/Complex.lean), [`Protop/Analysis/ComplexFTA.lean`](../Protop/Analysis/ComplexFTA.lean), [`Protop/Analysis/ComplexFTASolver.lean`](../Protop/Analysis/ComplexFTASolver.lean), [`Protop/Analysis/ComplexFTAFairSolver.lean`](../Protop/Analysis/ComplexFTAFairSolver.lean), [`Protop/Analysis/RealsAC.lean`](../Protop/Analysis/RealsAC.lean), [`Protop/Analysis/Examples.lean`](../Protop/Analysis/Examples.lean) |
| **Entrypoint, Quickstart & Benchmarks** | [`Protop.lean`](../Protop.lean), [`Protop/Basic.lean`](../Protop/Basic.lean), [`Main.lean`](../Main.lean), [`Examples/ReadbackQuickstart.lean`](../Examples/ReadbackQuickstart.lean) |
| **Verification & Audits** | [`scripts/check.sh`](../scripts/check.sh), [`Tests/DSLTests.lean`](../Tests/DSLTests.lean), [`Tests/CanonicityTests.lean`](../Tests/CanonicityTests.lean), [`Tests/RepresentationTests.lean`](../Tests/RepresentationTests.lean), [`Tests/RealAlgebraTests.lean`](../Tests/RealAlgebraTests.lean), [`Tests/ComplexTests.lean`](../Tests/ComplexTests.lean), [`Tests/ArithmeticProbe.lean`](../Tests/ArithmeticProbe.lean), [`Tests/FreeToposTests.lean`](../Tests/FreeToposTests.lean), [`Tests/SetModelIsolationTests.lean`](../Tests/SetModelIsolationTests.lean), [`Tests/AxiomAudit.lean`](../Tests/AxiomAudit.lean) |

---

## 7. Where Protop Can Go Next

For `v1.0.0`, the foundational program is complete: the core VM and CEK realizability adequacy, Mitchell–Bénabou DSL and finite colimits, constructive real/complex arithmetic and fair complete approximate FTA solver, mathematical Freyd-gluing canonicity (`Track B`), zero-axiom structural tree & hash-consed DAG proof verifiers (`Track B2`), unconditional all-pure certified point readback across all five primitive shapes plus derived products and tagged coproducts (`Representation`, `PointReadback`, `DerivedReadback`), and free-topos bi-initiality (`Track C`, `pureCat_isBiInitial`) are all implemented and verified:

1. **Track B — Mathematical Pure Syntactic Canonicity ($\mathrm{Hom}_{\text{pure}}(\top, \mathbb{N}) \cong \mathbb{N}$) (done):**
   Implemented via Freyd gluing in [`Protop/Canonicity/Freyd.lean`](../Protop/Canonicity/Freyd.lean): zero-axiom `Mor.ofPureRawTyped` / `Proof.ofPureRawTyped` (`collectAxioms = []`) plus `pure_canonicity_nat`, `pure_canonicity_nat_eq_sem`, `pure_eval_reflects`, `pureEq_iff_same_successful_outputs`, `pure_canonicity_nat_pair`, `pureHomTopNatEquiv`, and closed/global witness extraction (`pure_im_existence`, `pure_exists_witness`, distinct from uniform choice in arbitrary contexts) strictly for the `isPure = true` fragment (`AC_ℕ` kept separate). Note that `pureReadbackNat` is `noncomputable` (`semMor` + `Classical.choose`); closed naturals run numerically on the VM (`evalNat`).
2. **Track A1 — Pure Real Algebra, Apartness Reciprocal & Modulus Reindexing (done):**
   Implemented in [`Protop/Analysis/RealAlgebra.lean`](../Protop/Analysis/RealAlgebra.lean) and verified in [`Tests/RealAlgebraTests.lean`](../Tests/RealAlgebraTests.lean): pure `CommRingOps` for `ℝ_D` and `ℝ_C` (`realDRingOps`, `realCRingOps`) with `realDPoly1`–`4`/`realCPoly1`–`4`, apartness `#d`/`#c` with apartness-aware reciprocals (`realDInv`/`realCInv`, `cauchyToDedekindInv`), and prefix-max modulus normalization (`modMonotone`) yielding arbitrary-modulus completeness (`realDModLim`/`realCModRatLim`).
3. **Track B2 — Executable Proof-Producing Readback, Uniform Representation, Five-Shape Point Readback & Unconditional All-Pure Termination (done):**
   Implemented in [`Protop/Canonicity/NormalForms.lean`](../Protop/Canonicity/NormalForms.lean), [`Protop/Canonicity/ProofCheck.lean`](../Protop/Canonicity/ProofCheck.lean), [`Protop/Canonicity/DagCheck.lean`](../Protop/Canonicity/DagCheck.lean), [`Protop/Canonicity/FastChecks.lean`](../Protop/Canonicity/FastChecks.lean), [`Protop/Canonicity/Readback.lean`](../Protop/Canonicity/Readback.lean), [`Protop/Canonicity/ReadbackTermination.lean`](../Protop/Canonicity/ReadbackTermination.lean), [`Protop/Canonicity/Representation.lean`](../Protop/Canonicity/Representation.lean), [`Protop/Canonicity/PointReadback.lean`](../Protop/Canonicity/PointReadback.lean), [`Protop/Canonicity/PointReadbackBridge.lean`](../Protop/Canonicity/PointReadbackBridge.lean), [`Protop/Canonicity/DerivedReadback.lean`](../Protop/Canonicity/DerivedReadback.lean), and [`Protop/Canonicity/DerivedReadbackBridge.lean`](../Protop/Canonicity/DerivedReadbackBridge.lean). Every closed pure point `⊤ ⟶ X` terminates unconditionally at `vmFuel = 0` with an explicit five-shape (or derived product/coproduct) representative and independently DAG-verifiable pure `Proof` syntax tree.
4. **Track A2 — Pure Real Square Root, Internal `ℂ`, Constructive Approximate FTA & Fair Complete Certified Solver (done):**
   Implemented in [`Protop/Analysis/RealSqrt.lean`](../Protop/Analysis/RealSqrt.lean), [`Protop/Analysis/Complex.lean`](../Protop/Analysis/Complex.lean), [`Protop/Analysis/ComplexFTA.lean`](../Protop/Analysis/ComplexFTA.lean), [`Protop/Analysis/ComplexFTASolver.lean`](../Protop/Analysis/ComplexFTASolver.lean), and [`Protop/Analysis/ComplexFTAFairSolver.lean`](../Protop/Analysis/ComplexFTAFairSolver.lean), and verified in [`Tests/ComplexTests.lean`](../Tests/ComplexTests.lean).
5. **Track C — Free-Topos Bi-Initiality (`pureCat_isBiInitial`, done):**
   Implemented with zero Mathlib dependencies across [`Protop/FreeTopos/`](../Protop/FreeTopos/Freeness.lean) and verified in [`Tests/FreeToposTests.lean`](../Tests/FreeToposTests.lean) and [`Tests/SetModelIsolationTests.lean`](../Tests/SetModelIsolationTests.lean) (`docs/FREE_TOPOS.md`).
6. **Future Directions — Exact-Root FTA, Transcendentals, Formal $\mathbf{Eff}$ Equivalence & Frontend (open):**
   - Extend `ComplexFTA` to exact arbitrary-degree root convergence and full factorization alongside transcendental functions (`exp`, `sin`, `cos`, `log`, `arctan`, `π`, `e`) and Riemann integration (plus optional `DC` / Markov's Principle).
   - Formally prove equivalence between Protop's CEK realizability semantics (`Protop/Eff/`) and Hyland's Effective Topos $\mathbf{Eff} = \mathrm{RT}(\mathcal{K}_1)$.
   - Build a proof-script/tactic frontend succeeding 2017's `Socrates` for authoring `Proof` terms ergonomically, and write up *"Protop Revisited: Compiling and Verifying an Executable Internal-Topos Language in Lean 4"*.

---

## 8. Repository & Presentation Index

| Artifact | Location | Notes |
| :--- | :--- | :--- |
| **`protop-lean` (`v1.0.0`, active)** | [GitHub `brunjlar/protop-lean`](https://github.com/brunjlar/protop-lean) | Lean 4.29.0 + Nix realization (MIT License) |
| **`cubical-protop` (reference)** | [GitHub `brunjlar/cubical-protop`](https://github.com/brunjlar/cubical-protop) | `master` (HIT free topos + `Norm.agda`) & `origin/new-syntax` (Rezk univalence + `NoOmega.agda`) |
| **`protop`** | [GitHub `brunjlar/protop`](https://github.com/brunjlar/protop) | 2016–2018 Haskell `IsSetoid`/`Functoid`, `OPoint`/`OProof`, `Socrates`, and `slides/protop/protop.lhs` |
| **`talks`** | [GitHub `brunjlar/talks`](https://github.com/brunjlar/talks) | `Haskell_eXchange_2017_Protop.pdf` (2017-10-13), `Regensburg_Haskell_Meetup_Protop.pdf` (2018-09-20) |
| **`protop-idris`** | [GitHub `brunjlar/protop-idris`](https://github.com/brunjlar/protop-idris) | 2017 Idris `Setoid`/`Morphoid` + `Omega.idr` + `Protop.Language` |
| **`protop-agda`** | [GitHub `brunjlar/protop-agda`](https://github.com/brunjlar/protop-agda) | 2018–2020 non-cubical Agda explicit syntax + `Setoid` model |
| **`protop-reloaded`** | [GitHub `brunjlar/protop-reloaded`](https://github.com/brunjlar/protop-reloaded) | 2023 Haskell GADTs + `TypeFamilies` syntax & `Point` evaluator |
