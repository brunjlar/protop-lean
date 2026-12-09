import Protop.Canonicity.ProofCheck

set_option relaxedAutoImplicit false
set_option backward.match.sparseCases false

/-!
# Fast Zero-Axiom Purity and Well-Formed Structural Equality Checks (`[]`)

This module lives in Lean's zero-axiom executable tier (`collectAxioms = []`) and provides:

1. **Endpoint-Propagating Purity Check (`fastPureOb`, `fastPureMor`, `fastPureProof`,
   `checkPureMorFast`):**
   Traverses `RawOb`/`RawMor`/`RawProof` without repeating endpoint `Ob`/`Mor` checks when
   well-formedness already determines them.
   - **Preconditions on `fastPureProof lhsP rhsP p`:** Callers passing `lhsP = true` or
     `rhsP = true` assert as a proof obligation that the corresponding syntactic endpoint of
     `p : f = g` is already pure (`lhsP = true → f.isPure = true` and
     `rhsP = true → g.isPure = true`), as stated in `fastPureProof_spec`. Calling
     `fastPureProof true true p` at top level without already having established purity of `p`'s
     endpoints would skip endpoint checks (e.g. on `.refl`); always pass `false false` unless
     endpoint purity has already been established, or call standalone `fastPureOb` /
     `fastPureMor` / `checkPureMorFast` which carry **no** endpoint preconditions.
   - **Traversal scope & resource caveats:** Executes via a tail-recursive explicit-worklist engine
     (`pureLoop`) backed by Lean 4 core's safe zero-axiom `withPtrAddr` + `withPtrEq` pointer
     primitives (whose invariants are kernel-checked within Lean's compiler/runtime trust
     boundary) and lazily allocated fixed-size pointer caches (`VisPureCache`: `1,024` object
     buckets and `16,384` morphism/proof buckets with linear list scans per bucket) up to a
     `100_000_000`-step worklist budget. On pointer-shared pure heap DAGs within budget, shared
     subnodes are not re-traversed, though lookup cost depends on bucket load and sharing. If the
     `100_000_000`-step budget were exhausted, the engine falls back to the recursive structural
     reference specification (`fastPure*Spec`), preserving exactness without an unconditional
     `O(1)` native-stack bound for the whole public entry point.

2. **Annotation-Skipping Endpoint-Propagating Structural Equality (`skelObEq`, `skelMorEq`,
   `skelProofEq`, `wfEqOb?`, `wfEqMorFull?`, `wfEqMor?`, `wfEqProof?`, `fastEqOb`, `fastEqMor`):**
   Compares only the non-redundant syntactic skeleton of `RawOb`, `RawMor`, and `RawProof`
   (skipping redundant object/morphism/endpoint annotations already fixed by `WfOb`, `WfMor`, and
   `WfProof`, and propagating endpoint equalities `lhsEq`/`rhsEq` through proof combinators to
   skip redundant endpoint checks inside `Proof` trees). Every non-leaf node wraps its recursion
   in Lean 4 core's safe zero-axiom `withPtrEq` pointer-equality fast path to skip identical
   heap allocations, **without** maintaining a memo table of previously compared node pairs;
   distinct allocations fall back to structural recursion and may revisit internal sharing.
   - **Preconditions on `skelProofEq lhsEq rhsEq p₁ p₂`:** Unlike `fastPureProof`'s endpoint-purity
     flags, `lhsEq = true` asserts that the two proofs have **literally equal raw left endpoints**
     (`lhs₁ = lhs₂`), and `rhsEq = true` asserts that they have **literally equal raw right
     endpoints** (`rhs₁ = rhs₂`). Endpoint purity alone does *not* satisfy this precondition. Callers
     that have not already established exact raw endpoint equalities should pass `false false` or
     use `wfEqProof?` (the safe certified entry point, which supplies `false false`), `wfEqMor?`, or
     `wfEqOb?`.
   - **Scope & completeness:** Decides **exact raw syntactic equality** (`a = b`), *not*
     categorical equality (`a ≅ b`). On all well-formed terms (`WfOb`/`WfMor`/`WfProof`), both
     pure and impure (`acNat` included), `wfEqOb?`/`wfEqMor?`/`fastEqOb`/`fastEqMor` agree
     extensionally with `eqOb?` and `eqMor?` (`fastEqOb_eq`, `fastEqMor_eq`), and `wfEqProof?`
     is complete for `eqProof?`; returning `none` certifies raw syntactic inequality (`a ≠ b`).
-/

namespace Protop.Canonicity

open Protop

-- ============================================================
-- Section 1: Endpoint-Propagating Purity Check (Zero Axioms)
-- ============================================================

private theorem bool_and_intro'' : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

private theorem bool_and_elim'' : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_eq_of_true_iff {a b : Bool}
    (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b <;>
    first | rfl | exact Bool.noConfusion (h1 rfl) | exact Bool.noConfusion (h2 rfl)

private theorem rawProd_isPure_iff {X Y : RawOb} :
    ((rawProd X Y).isPure = true → X.isPure = true ∧ Y.isPure = true) ∧
    (X.isPure = true → Y.isPure = true → (rawProd X Y).isPure = true) :=
  ⟨fun h =>
      let ⟨h1, _⟩ := bool_and_elim'' h
      let ⟨h2, _⟩ := bool_and_elim'' h1
      let ⟨h3, _⟩ := bool_and_elim'' h2
      bool_and_elim'' h3,
   fun hx hy =>
      bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) rfl) hx) hy⟩

private theorem rawPair_isPure_iff {Z X Y : RawOb} {u v : RawMor} :
    ((rawPair Z X Y u v).isPure = true →
      Z.isPure = true ∧ X.isPure = true ∧ Y.isPure = true ∧ u.isPure = true ∧ v.isPure = true) ∧
    (Z.isPure = true → X.isPure = true → Y.isPure = true → u.isPure = true → v.isPure = true →
      (rawPair Z X Y u v).isPure = true) :=
  ⟨fun h =>
      let ⟨h1, _⟩ := bool_and_elim'' h
      let ⟨h2, hv⟩ := bool_and_elim'' h1
      let ⟨h3, hu⟩ := bool_and_elim'' h2
      let ⟨h4, hy⟩ := bool_and_elim'' h3
      let ⟨h5, hx⟩ := bool_and_elim'' h4
      let ⟨_, hz⟩ := bool_and_elim'' h5
      ⟨hz, hx, hy, hu, hv⟩,
   fun hz hx hy hu hv => by
      dsimp only [rawPair, RawMor.isPure, RawOb.isPure, RawProof.isPure]
      rw [hx, hy, hz, hu, hv]
      rfl⟩

private theorem rawDiag_isPure_iff {X : RawOb} :
    ((rawDiag X).isPure = true → X.isPure = true) ∧
    (X.isPure = true → (rawDiag X).isPure = true) :=
  ⟨fun h => (rawPair_isPure_iff.1 h).1,
   fun hx => rawPair_isPure_iff.2 hx hx hx hx hx⟩

private theorem rawImComp_isPure_iff {E B : RawOb} {p : RawMor} :
    ((rawImComp E B p).isPure = true → E.isPure = true ∧ B.isPure = true ∧ p.isPure = true) ∧
    (E.isPure = true → B.isPure = true → p.isPure = true → (rawImComp E B p).isPure = true) :=
  ⟨fun h =>
      let ⟨h1, _⟩ := bool_and_elim'' h
      let ⟨_, hIm⟩ := bool_and_elim'' h1
      let ⟨heb, hp⟩ := bool_and_elim'' hIm
      let ⟨he, hb⟩ := bool_and_elim'' heb
      ⟨he, hb, hp⟩,
   fun he hb hp => by
      dsimp only [rawImComp, RawOb.isPure, RawMor.isPure]
      rw [he, hb, hp]
      rfl⟩

private theorem mkTopPure : RawOb.top.isPure = true := rfl
private theorem mkNatObPure : RawOb.nat.isPure = true := rfl
private theorem mkOmegaObPure : RawOb.omega.isPure = true := rfl
private theorem mkZeroPure : RawMor.zero.isPure = true := rfl
private theorem mkSucPure : RawMor.suc.isPure = true := rfl
private theorem mkTruePure : RawMor.true.isPure = true := rfl
private theorem mkExpPure {Y X : RawOb} (hy : Y.isPure = true) (hx : X.isPure = true) :
    (RawOb.exp Y X).isPure = true :=
  bool_and_intro'' hy hx

private theorem mkCompPure {X Y Z : RawOb} {f g : RawMor}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hz : Z.isPure = true)
    (hf : f.isPure = true) (hg : g.isPure = true) :
    (RawMor.comp X Y Z f g).isPure = true := by
  dsimp only [RawMor.isPure]; rw [hx, hy, hz, hf, hg]; rfl

private theorem mkFibObPure {X Y S : RawOb} {f g : RawMor}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hs : S.isPure = true)
    (hf : f.isPure = true) (hg : g.isPure = true) :
    (RawOb.fib X Y S f g).isPure = true := by
  dsimp only [RawOb.isPure]; rw [hx, hy, hs, hf, hg]; rfl

private theorem mkPi1Pure {X Y S : RawOb} {f g : RawMor}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hs : S.isPure = true)
    (hf : f.isPure = true) (hg : g.isPure = true) :
    (RawMor.pi1 X Y S f g).isPure = true :=
  mkFibObPure hx hy hs hf hg

private theorem mkPi2Pure {X Y S : RawOb} {f g : RawMor}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hs : S.isPure = true)
    (hf : f.isPure = true) (hg : g.isPure = true) :
    (RawMor.pi2 X Y S f g).isPure = true :=
  mkFibObPure hx hy hs hf hg

private theorem mkFibMorPure {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hs : S.isPure = true) (hz : Z.isPure = true)
    (hf : f.isPure = true) (hg : g.isPure = true) (hu : u.isPure = true) (hv : v.isPure = true)
    (hp : p.isPure = true) :
    (RawMor.fib X Y S Z f g u v p).isPure = true := by
  dsimp only [RawMor.isPure]; rw [hx, hy, hs, hz, hf, hg, hu, hv, hp]; rfl

private theorem mkBangPure {X : RawOb} (hx : X.isPure = true) :
    (RawMor.bang X).isPure = true := hx

private theorem mkCurryPure {X Y Z : RawOb} {f : RawMor}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hz : Z.isPure = true) (hf : f.isPure = true) :
    (RawMor.curry X Y Z f).isPure = true := by
  dsimp only [RawMor.isPure]; rw [hx, hy, hz, hf]; rfl

private theorem mkNatRecPure {X : RawOb} {z s : RawMor}
    (hx : X.isPure = true) (hz : z.isPure = true) (hs : s.isPure = true) :
    (RawMor.natRec X z s).isPure = true := by
  dsimp only [RawMor.isPure]; rw [hx, hz, hs]; rfl

private theorem mkChiPure {X Y : RawOb} {f : RawMor} {m : RawProof}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hf : f.isPure = true) (hm : m.isPure = true) :
    (RawMor.chi X Y f m).isPure = true := by
  dsimp only [RawMor.isPure]; rw [hx, hy, hf, hm]; rfl

private theorem mkOmegaPure {X Y : RawOb} {f : RawMor} {m : RawProof}
    (hx : X.isPure = true) (hy : Y.isPure = true) (hf : f.isPure = true) (hm : m.isPure = true) :
    (RawMor.omega X Y f m).isPure = true :=
  mkChiPure hx hy hf hm

private theorem mkImPure {E B : RawOb} {p : RawMor}
    (he : E.isPure = true) (hb : B.isPure = true) (hp : p.isPure = true) :
    (RawMor.im E B p).isPure = true := by
  dsimp only [RawMor.isPure]; rw [he, hb, hp]; rfl

private theorem mkEvalPure {X Y : RawOb} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (RawMor.eval X Y).isPure = true :=
  bool_and_intro'' hx hy

private theorem mkImDescParamPure {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof}
    (hpO : P.isPure = true) (he : E.isPure = true) (hb : B.isPure = true) (hz : Z.isPure = true)
    (hpM : p.isPure = true) (hf : f.isPure = true) (hr : hResp.isPure = true) :
    (RawMor.imDescParam P E B Z p f hResp).isPure = true := by
  dsimp only [RawMor.isPure]; rw [hpO, he, hb, hz, hpM, hf, hr]; rfl

private theorem rawProdMap_isPure_iff {P₁ Q₁ P₂ Q₂ : RawOb} {u v : RawMor} :
    P₁.isPure = true → Q₁.isPure = true → P₂.isPure = true → Q₂.isPure = true →
    u.isPure = true → v.isPure = true → (rawProdMap P₁ Q₁ P₂ Q₂ u v).isPure = true :=
  fun hp1 hq1 hp2 hq2 hu hv => by
    dsimp only [rawProdMap, rawProd, RawMor.isPure, RawOb.isPure, RawProof.isPure]
    rw [hp1, hq1, hp2, hq2, hu, hv]
    rfl

private theorem rawImParamMap_isPure_iff {P E B : RawOb} {p : RawMor} :
    P.isPure = true → E.isPure = true → B.isPure = true → p.isPure = true →
    (rawImParamMap P E B p).isPure = true :=
  fun hp he hb hpr => by
    dsimp only [rawImParamMap, rawImLift, rawImComp, rawProd, RawMor.isPure, RawOb.isPure, RawProof.isPure]
    rw [hp, he, hb, hpr]
    rfl

mutual
  /-- Structural purity checker for `RawOb` (skips redundant `Ob` annotations on `.fib`). -/
  private def fastPureObSpec : RawOb → Bool
    | .top => true
    | .fib _ _ _ f g => fastPureMorSpec f && fastPureMorSpec g
    | .exp Y X => fastPureObSpec Y && fastPureObSpec X
    | .nat => true
    | .omega => true

  /-- Structural purity checker for `RawMor` (skips redundant domain/codomain annotations). -/
  private def fastPureMorSpec : RawMor → Bool
    | .id X => fastPureObSpec X
    | .comp _ _ _ f g => fastPureMorSpec f && fastPureMorSpec g
    | .bang X => fastPureObSpec X
    | .pi1 _ _ _ f g => fastPureMorSpec f && fastPureMorSpec g
    | .pi2 _ _ _ f g => fastPureMorSpec f && fastPureMorSpec g
    | .fib _ _ _ _ f g u v p =>
      fastPureMorSpec f && fastPureMorSpec g && fastPureMorSpec u && fastPureMorSpec v && fastPureProofSpec true true p
    | .eval X Y => fastPureObSpec X && fastPureObSpec Y
    | .curry _ _ _ f => fastPureMorSpec f
    | .zero => true
    | .suc => true
    | .natRec _ z s => fastPureMorSpec z && fastPureMorSpec s
    | .true => true
    | .chi _ _ f mono => fastPureMorSpec f && fastPureProofSpec true true mono
    | .omega _ _ f mono => fastPureMorSpec f && fastPureProofSpec true true mono
    | .im _ _ p => fastPureMorSpec p
    | .imDescParam P _ _ _ p f hResp =>
      fastPureObSpec P && fastPureMorSpec p && fastPureMorSpec f && fastPureProofSpec true true hResp

  /-- Structural purity checker for `RawProof` parameterized by caller-verified endpoint flags
      `lhsP` and `rhsP` (`lhsP = true → f.isPure = true` and `rhsP = true → g.isPure = true`). -/
  private def fastPureProofSpec (lhsP rhsP : Bool) : RawProof → Bool
    | .refl _ _ f => if lhsP || rhsP then true else fastPureMorSpec f
    | .sym _ _ _ _ p => fastPureProofSpec rhsP lhsP p
    | .trans _ _ _ _ _ p q => fastPureProofSpec lhsP false p && fastPureProofSpec true rhsP q
    | .cong _ _ _ _ _ _ _ p q => fastPureProofSpec lhsP rhsP p && fastPureProofSpec lhsP rhsP q
    | .ass _ _ _ _ f g h => if lhsP || rhsP then true else fastPureMorSpec f && fastPureMorSpec g && fastPureMorSpec h
    | .leftId _ _ f => if lhsP || rhsP then true else fastPureMorSpec f
    | .rightId _ _ f => if lhsP || rhsP then true else fastPureMorSpec f
    | .term _ f g => (if lhsP then true else fastPureMorSpec f) && (if rhsP then true else fastPureMorSpec g)
    | .pi1Pi2 _ _ _ f g => if lhsP || rhsP then true else fastPureMorSpec f && fastPureMorSpec g
    | .fib1 _ _ _ _ f g u v p =>
      if lhsP then true
      else fastPureMorSpec f && fastPureMorSpec g && (if rhsP then true else fastPureMorSpec u) && fastPureMorSpec v &&
           fastPureProofSpec true true p
    | .fib2 _ _ _ _ f g u v p =>
      if lhsP then true
      else fastPureMorSpec f && fastPureMorSpec g && fastPureMorSpec u && (if rhsP then true else fastPureMorSpec v) &&
           fastPureProofSpec true true p
    | .fibUnique _ _ _ _ _ _ _ _ p₁ p₂ =>
      fastPureProofSpec lhsP rhsP p₁ && fastPureProofSpec lhsP rhsP p₂
    | .curryEval _ _ _ f q =>
      if lhsP then true
      else (if rhsP then true else fastPureMorSpec f) && fastPureProofSpec true true q
    | .curryUnique _ _ _ f g q p =>
      (if lhsP then true else fastPureMorSpec g) &&
      (if rhsP then true else fastPureMorSpec f) &&
      fastPureProofSpec true true q && fastPureProofSpec true true p
    | .recZ _ z s =>
      if lhsP then true else (if rhsP then true else fastPureMorSpec z) && fastPureMorSpec s
    | .recS _ z s =>
      if lhsP || rhsP then true else fastPureMorSpec z && fastPureMorSpec s
    | .recUnique _ z s f pz ps =>
      (if lhsP then true else fastPureMorSpec f) &&
      (if rhsP then true else fastPureMorSpec z && fastPureMorSpec s) &&
      fastPureProofSpec true true pz && fastPureProofSpec true true ps
    | .chiComm _ _ f mono =>
      if lhsP then true else fastPureMorSpec f && fastPureProofSpec true true mono
    | .omegaFactor _ _ f mono =>
      if lhsP || rhsP then true else fastPureMorSpec f && fastPureProofSpec true true mono
    | .chiUnique _ f g u v p₁ p₂ =>
      (if lhsP then true else fastPureMorSpec f) &&
      (if rhsP then true else fastPureMorSpec g) &&
      fastPureMorSpec u && fastPureMorSpec v &&
      fastPureProofSpec true true p₁ && fastPureProofSpec true true p₂
    | .imIntro _ _ p => if lhsP then true else fastPureMorSpec p
    | .imElim _ _ p ψ h =>
      (if lhsP then true else fastPureMorSpec p && fastPureMorSpec ψ) &&
      fastPureProofSpec true true h
    | .imElimParam P _ _ p ρ h =>
      (if lhsP then true else fastPureObSpec P && fastPureMorSpec p && fastPureMorSpec ρ) &&
      fastPureProofSpec true true h
    | .imDescParamBeta P _ _ _ p f hResp =>
      if lhsP then true
      else fastPureObSpec P && fastPureMorSpec p && (if rhsP then true else fastPureMorSpec f) &&
           fastPureProofSpec true true hResp
    | .diagElim _ X mono t u h =>
      (if lhsP then true else fastPureMorSpec t) &&
      (if rhsP then true else fastPureMorSpec u) &&
      fastPureObSpec X && fastPureProofSpec true true mono && fastPureProofSpec true true h
    | .acNat _ _ _ _ => false
end

mutual
  private theorem fastPureObSpec_spec : {X : RawOb} → WfOb X → fastPureObSpec X = X.isPure
    | .top, .top => rfl
    | .nat, .nat => rfl
    | .omega, .omega => rfl
    | .exp _ _, .exp hY hX => by
      dsimp only [fastPureObSpec, RawOb.isPure]
      rw [fastPureObSpec_spec hY, fastPureObSpec_spec hX]
    | .fib _ _ _ _ _, .fib _ _ _ hf hg => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureObSpec, RawOb.isPure]
      refine bool_eq_of_true_iff ?_ ?_
      · intro h
        have ⟨hfF, hgF⟩ := bool_and_elim'' h
        rw [hEqF] at hfF
        rw [hEqG] at hgF
        have ⟨hx, hs⟩ := hEndsF hfF
        have ⟨hy, _⟩ := hEndsG hgF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfF) hgF
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨_, hfT⟩ := bool_and_elim'' h1
        rw [hEqF, hEqG]
        exact bool_and_intro'' hfT hgT

  private theorem fastPureMorSpec_spec : {f : RawMor} → {X Y : RawOb} → WfMor f X Y →
      fastPureMorSpec f = f.isPure ∧ (f.isPure = true → X.isPure = true ∧ Y.isPure = true)
    | .id _, _, _, .id hX =>
      ⟨fastPureObSpec_spec hX, fun h => ⟨h, h⟩⟩
    | .comp _ _ _ _ _, _, _, .comp hf hg => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfF, hgF⟩ := bool_and_elim'' h
        rw [hEqF] at hfF
        rw [hEqG] at hgF
        have ⟨hy, hz⟩ := hEndsF hfF
        have ⟨hx, _⟩ := hEndsG hgF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hz) hfF) hgF
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨_, hfT⟩ := bool_and_elim'' h1
        rw [hEqF, hEqG]
        exact bool_and_intro'' hfT hgT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, hz⟩ := bool_and_elim'' h2
        have ⟨hx, _⟩ := bool_and_elim'' h3
        exact ⟨hx, hz⟩
    | .bang _, _, _, .bang hX =>
      ⟨fastPureObSpec_spec hX, fun h => ⟨h, rfl⟩⟩
    | .pi1 _ _ _ _ _, _, _, .pi1 hf hg => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfF, hgF⟩ := bool_and_elim'' h
        rw [hEqF] at hfF
        rw [hEqG] at hgF
        have ⟨hx, hs⟩ := hEndsF hfF
        have ⟨hy, _⟩ := hEndsG hgF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfF) hgF
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨_, hfT⟩ := bool_and_elim'' h1
        rw [hEqF, hEqG]
        exact bool_and_intro'' hfT hgT
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hs⟩ := bool_and_elim'' h2
        have ⟨hx, hy⟩ := bool_and_elim'' h3
        exact ⟨bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfT) hgT, hx⟩
    | .pi2 _ _ _ _ _, _, _, .pi2 hf hg => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfF, hgF⟩ := bool_and_elim'' h
        rw [hEqF] at hfF
        rw [hEqG] at hgF
        have ⟨hx, hs⟩ := hEndsF hfF
        have ⟨hy, _⟩ := hEndsG hgF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfF) hgF
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨_, hfT⟩ := bool_and_elim'' h1
        rw [hEqF, hEqG]
        exact bool_and_intro'' hfT hgT
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hs⟩ := bool_and_elim'' h2
        have ⟨hx, hy⟩ := bool_and_elim'' h3
        exact ⟨bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfT) hgT, hy⟩
    | .fib _ _ _ _ _ _ _ _ _, _, _, .fib hf hg hu hv hp => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      have ⟨hEqU, hEndsU⟩ := fastPureMorSpec_spec hu
      have ⟨hEqV, _⟩ := fastPureMorSpec_spec hv
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, hpF⟩ := bool_and_elim'' h
        have ⟨h2, hvF⟩ := bool_and_elim'' h1
        have ⟨h3, huF⟩ := bool_and_elim'' h2
        have ⟨hfF, hgF⟩ := bool_and_elim'' h3
        rw [hEqF] at hfF; rw [hEqG] at hgF; rw [hEqU] at huF; rw [hEqV] at hvF
        have ⟨hx, hs⟩ := hEndsF hfF
        have ⟨hy, _⟩ := hEndsG hgF
        have ⟨hz, _⟩ := hEndsU huF
        have hEndL : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hz hx) hs) hfF) huF
        have hEndR : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hz hy) hs) hgF) hvF
        have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hEndL) (fun _ => hEndR)
        rw [hEqP] at hpF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hz)
            hfF) hgF) huF) hvF) hpF
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨h2, hvT⟩ := bool_and_elim'' h1
        have ⟨h3, huT⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        have hEndL : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hz hx) hs) hfT) huT
        have hEndR : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hz hy) hs) hgT) hvT
        have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hEndL) (fun _ => hEndR)
        rw [hEqF, hEqG, hEqU, hEqV, hEqP]
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hfT hgT) huT) hvT) hpT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, _⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        exact ⟨hz, bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfT) hgT⟩
    | .eval _ _, _, _, .eval hX hY => by
      dsimp only [fastPureMorSpec, RawMor.isPure]
      rw [fastPureObSpec_spec hX, fastPureObSpec_spec hY]
      refine ⟨rfl, fun h => ?_⟩
      have ⟨hx, hy⟩ := bool_and_elim'' h
      exact ⟨bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
        (bool_and_intro'' hy hx) hx) rfl) (bool_and_intro'' hy hx)) hx, hy⟩
    | .curry _ _ _ _, _, _, .curry hX hY hZ hf => by
      have hEqX := fastPureObSpec_spec hX
      have hEqY := fastPureObSpec_spec hY
      have hEqZ := fastPureObSpec_spec hZ
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        rw [hEqF] at h
        have ⟨hDom, hy⟩ := hEndsF h
        have ⟨hz, hx⟩ := rawProd_isPure_iff.1 hDom
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hz) h
      · intro h
        have ⟨_, hfT⟩ := bool_and_elim'' h
        rw [hEqF]
        exact hfT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, hz⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        let _ := hEqX; let _ := hEqY; let _ := hEqZ
        exact ⟨hz, bool_and_intro'' hy hx⟩
    | .zero, _, _, .zero => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    | .suc, _, _, .suc => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    | .natRec _ _ _, _, _, .natRec hz hs => by
      have ⟨hEqZ, hEndsZ⟩ := fastPureMorSpec_spec hz
      have ⟨hEqS, _⟩ := fastPureMorSpec_spec hs
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hzF, hsF⟩ := bool_and_elim'' h
        rw [hEqZ] at hzF; rw [hEqS] at hsF
        have ⟨_, hx⟩ := hEndsZ hzF
        exact bool_and_intro'' (bool_and_intro'' hx hzF) hsF
      · intro h
        have ⟨h1, hsT⟩ := bool_and_elim'' h
        have ⟨_, hzT⟩ := bool_and_elim'' h1
        rw [hEqZ, hEqS]
        exact bool_and_intro'' hzT hsT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨hx, _⟩ := bool_and_elim'' h1
        exact ⟨rfl, hx⟩
    | .true, _, _, .true => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    | .chi _ _ _ _, _, _, .chi hf hm => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfF, hmF⟩ := bool_and_elim'' h
        rw [hEqF] at hfF
        have ⟨hx, hy⟩ := hEndsF hfF
        have hP : (RawMor.pi1 _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hx) hy) hfF) hfF
        have hQ : (RawMor.pi2 _ _ _ _ _).isPure = true := hP
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hP) (fun _ => hQ)
        rw [hEqM] at hmF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hfF) hmF
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        have hP : (RawMor.pi1 _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hx) hy) hfT) hfT
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hP) (fun _ => hP)
        rw [hEqF, hEqM]
        exact bool_and_intro'' hfT hmT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨_, hy⟩ := bool_and_elim'' h2
        exact ⟨hy, rfl⟩
    | .omega _ _ _ _, _, _, .omega hf hm => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfF, hmF⟩ := bool_and_elim'' h
        rw [hEqF] at hfF
        have ⟨hx, hy⟩ := hEndsF hfF
        have hP : (RawMor.pi1 _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hx) hy) hfF) hfF
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hP) (fun _ => hP)
        rw [hEqM] at hmF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hfF) hmF
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        have hP : (RawMor.pi1 _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hx) hy) hfT) hfT
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hP) (fun _ => hP)
        rw [hEqF, hEqM]
        exact bool_and_intro'' hfT hmT
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        have hChi : (RawMor.chi _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hfT) hmT
        exact ⟨bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hy rfl) rfl) hChi) rfl, hx⟩
    | .im _ _ _, _, _, .im hp => by
      have ⟨hEqP, hEndsP⟩ := fastPureMorSpec_spec hp
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        rw [hEqP] at h
        have ⟨he, hb⟩ := hEndsP h
        exact bool_and_intro'' (bool_and_intro'' he hb) h
      · intro h
        have ⟨_, hpT⟩ := bool_and_elim'' h
        rw [hEqP]
        exact hpT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨_, hb⟩ := bool_and_elim'' h1
        exact ⟨hb, rfl⟩
    | .imDescParam _ _ _ _ _ _ _, _, _, .imDescParam hP hZ hp hf hResp => by
      have hEqP := fastPureObSpec_spec hP
      have hEqZ := fastPureObSpec_spec hZ
      have ⟨hEqPr, hEndsPr⟩ := fastPureMorSpec_spec hp
      have ⟨hEqF, _⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureMorSpec, RawMor.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, hRespF⟩ := bool_and_elim'' h
        have ⟨h2, hfF⟩ := bool_and_elim'' h1
        have ⟨hPF, hPrF⟩ := bool_and_elim'' h2
        rw [hEqP] at hPF; rw [hEqPr] at hPrF; rw [hEqF] at hfF
        have ⟨he, hb⟩ := hEndsPr hPrF
        have ⟨_, hz⟩ := (fastPureMorSpec_spec hf).2 hfF
        have hDiag : (RawMor.pi1 _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' he he) hb) hPrF) hPrF
        have hDiag2 : (RawMor.pi2 _ _ _ _ _).isPure = true := hDiag
        have hFibEE : (RawOb.fib _ _ _ _ _).isPure = true := hDiag
        have hPM1 : (rawProdMap _ _ _ _ (.id _) (.pi1 _ _ _ _ _)).isPure = true :=
          rawProdMap_isPure_iff hPF hFibEE hPF he (show (RawMor.id _).isPure = true from hPF) hDiag
        have hPM2 : (rawProdMap _ _ _ _ (.id _) (.pi2 _ _ _ _ _)).isPure = true :=
          rawProdMap_isPure_iff hPF hFibEE hPF he (show (RawMor.id _).isPure = true from hPF) hDiag2
        have hDomR : (rawProd _ (RawOb.fib _ _ _ _ _)).isPure = true :=
          rawProd_isPure_iff.2 hPF hFibEE
        have hMidR : (rawProd _ _).isPure = true := rawProd_isPure_iff.2 hPF he
        have hEndL : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hDomR hMidR) hz) hfF) hPM1
        have hEndR : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hDomR hMidR) hz) hfF) hPM2
        have ⟨hEqR, _⟩ := fastPureProofSpec_spec hResp true true (fun _ => hEndL) (fun _ => hEndR)
        rw [hEqR] at hRespF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' hPF he) hb) hz) hPrF) hfF) hRespF
      · intro h
        have ⟨h1, hRespT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hPrT⟩ := bool_and_elim'' h2
        have ⟨h4, hz⟩ := bool_and_elim'' h3
        have ⟨h5, hb⟩ := bool_and_elim'' h4
        have ⟨hPT, he⟩ := bool_and_elim'' h5
        have hDiag : (RawMor.pi1 _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' he he) hb) hPrT) hPrT
        have hFibEE : (RawOb.fib _ _ _ _ _).isPure = true := hDiag
        have hPM : (rawProdMap _ _ _ _ (.id _) (.pi1 _ _ _ _ _)).isPure = true :=
          rawProdMap_isPure_iff hPT hFibEE hPT he (show (RawMor.id _).isPure = true from hPT) hDiag
        have hDomR : (rawProd _ (RawOb.fib _ _ _ _ _)).isPure = true :=
          rawProd_isPure_iff.2 hPT hFibEE
        have hMidR : (rawProd _ _).isPure = true := rawProd_isPure_iff.2 hPT he
        have hEnd : (RawMor.comp _ _ _ _ _).isPure = true :=
          bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hDomR hMidR) hz) hfT) hPM
        have ⟨hEqR, _⟩ := fastPureProofSpec_spec hResp true true (fun _ => hEnd) (fun _ => hEnd)
        rw [hEqP, hEqPr, hEqF, hEqR]
        let _ := hEqZ
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hPT hPrT) hfT) hRespT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, hPrT⟩ := bool_and_elim'' h2
        have ⟨h4, hz⟩ := bool_and_elim'' h3
        have ⟨h5, hb⟩ := bool_and_elim'' h4
        have ⟨hPT, he⟩ := bool_and_elim'' h5
        exact ⟨rawProd_isPure_iff.2 hPT (rawImComp_isPure_iff.2 he hb hPrT), hz⟩

  private theorem fastPureProofSpec_spec : {p : RawProof} → {X Y : RawOb} → {f g : RawMor} →
      WfProof p X Y f g → ∀ (lhsP rhsP : Bool),
        (lhsP = true → f.isPure = true) → (rhsP = true → g.isPure = true) →
        fastPureProofSpec lhsP rhsP p = p.isPure ∧
          (p.isPure = true → X.isPure = true ∧ Y.isPure = true ∧ f.isPure = true ∧ g.isPure = true)
    | .refl X Y f, _, _, _, _, .refl hf, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hFof : (if lhsP || rhsP then true else fastPureMorSpec f) = true → f.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h; rw [hEqF] at h; exact h
        · intro _; exact hR rfl
        · intro _; exact hL rfl
        · intro _; exact hL rfl
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have hfT := hFof h
        have ⟨hx, hy⟩ := hEndsF hfT
        exact bool_and_intro'' (bool_and_intro'' hx hy) hfT
      · intro h
        have ⟨_, hfT⟩ := bool_and_elim'' h
        cases lhsP <;> cases rhsP <;> first | rfl | (rw [hEqF]; exact hfT)
      · intro h
        have ⟨h1, hfT⟩ := bool_and_elim'' h
        have ⟨hx, hy⟩ := bool_and_elim'' h1
        exact ⟨hx, hy, hfT, hfT⟩
    | .sym _ _ _ _ _, _, _, _, _, .sym hp, lhsP, rhsP, hL, hR => by
      have ⟨hEqP, hEndsP⟩ := fastPureProofSpec_spec hp rhsP lhsP hR hL
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        rw [hEqP] at h
        have ⟨hx, hy, hgT, hfT⟩ := hEndsP h
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hgT) hfT) h
      · intro h
        have ⟨_, hpT⟩ := bool_and_elim'' h
        rw [hEqP]; exact hpT
      · intro h
        have ⟨_, hpT⟩ := bool_and_elim'' h
        have ⟨hx, hy, hgT, hfT⟩ := hEndsP hpT
        exact ⟨hx, hy, hfT, hgT⟩
    | .trans _ _ _ _ _ _ _, _, _, _, _, .trans hp hq, lhsP, rhsP, hL, hR => by
      have ⟨hEqP, hEndsP⟩ := fastPureProofSpec_spec hp lhsP false hL (fun h => Bool.noConfusion h)
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hpF, hqF⟩ := bool_and_elim'' h
        rw [hEqP] at hpF
        have ⟨hx, hy, hfT, hgT⟩ := hEndsP hpF
        have ⟨hEqQ, hEndsQ⟩ := fastPureProofSpec_spec hq true rhsP (fun _ => hgT) hR
        rw [hEqQ] at hqF
        have ⟨_, _, _, hhT⟩ := hEndsQ hqF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' hx hy) hfT) hgT) hhT) hpF) hqF
      · intro h
        have ⟨h1, hqT⟩ := bool_and_elim'' h
        have ⟨h2, hpT⟩ := bool_and_elim'' h1
        have ⟨_, _⟩ := bool_and_elim'' h2
        have ⟨_, _, _, hgT⟩ := hEndsP hpT
        have ⟨hEqQ, _⟩ := fastPureProofSpec_spec hq true rhsP (fun _ => hgT) hR
        rw [hEqP, hEqQ]
        exact bool_and_intro'' hpT hqT
      · intro h
        have ⟨h1, hqT⟩ := bool_and_elim'' h
        have ⟨h2, hpT⟩ := bool_and_elim'' h1
        have ⟨hx, hy, hfT, hgT⟩ := hEndsP hpT
        have ⟨_, hEndsQ⟩ := fastPureProofSpec_spec hq true rhsP (fun _ => hgT) hR
        have ⟨_, _, _, hhT⟩ := hEndsQ hqT
        exact ⟨hx, hy, hfT, hhT⟩
    | .cong X Y Z f₁ f₂ g₁ g₂ _ _, _, _, _, _, .cong hp hq, lhsP, rhsP, hL, hR => by
      have hLf1 : lhsP = true → f₁.isPure = true := fun h =>
        (bool_and_elim'' (bool_and_elim'' (hL h)).1).2
      have hRf2 : rhsP = true → f₂.isPure = true := fun h =>
        (bool_and_elim'' (bool_and_elim'' (hR h)).1).2
      have hLg1 : lhsP = true → g₁.isPure = true := fun h =>
        (bool_and_elim'' (hL h)).2
      have hRg2 : rhsP = true → g₂.isPure = true := fun h =>
        (bool_and_elim'' (hR h)).2
      have ⟨hEqP, hEndsP⟩ := fastPureProofSpec_spec hp lhsP rhsP hLf1 hRf2
      have ⟨hEqQ, hEndsQ⟩ := fastPureProofSpec_spec hq lhsP rhsP hLg1 hRg2
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hpF, hqF⟩ := bool_and_elim'' h
        rw [hEqP] at hpF; rw [hEqQ] at hqF
        have ⟨hy, hz, hf1, hf2⟩ := hEndsP hpF
        have ⟨hx, _, hg1, hg2⟩ := hEndsQ hqF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hz)
            hf1) hf2) hg1) hg2) hpF) hqF
      · intro h
        have ⟨h1, hqT⟩ := bool_and_elim'' h
        have ⟨_, hpT⟩ := bool_and_elim'' h1
        rw [hEqP, hEqQ]
        exact bool_and_intro'' hpT hqT
      · intro h
        have ⟨h1, hqT⟩ := bool_and_elim'' h
        have ⟨h2, hpT⟩ := bool_and_elim'' h1
        have ⟨hy, hz, hf1, hf2⟩ := hEndsP hpT
        have ⟨hx, _, hg1, hg2⟩ := hEndsQ hqT
        exact ⟨hx, hz, mkCompPure hx hy hz hf1 hg1, mkCompPure hx hy hz hf2 hg2⟩
    | .ass X Y Z U f g hM, _, _, _, _, .ass hf hg hh, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      have ⟨hEqH, hEndsH⟩ := fastPureMorSpec_spec hh
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP || rhsP then true else fastPureMorSpec f && fastPureMorSpec g && fastPureMorSpec hM) = true →
          f.isPure = true ∧ g.isPure = true ∧ hM.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h
          have ⟨h1, hhF⟩ := bool_and_elim'' h
          have ⟨hfF, hgF⟩ := bool_and_elim'' h1
          rw [hEqF] at hfF; rw [hEqG] at hgF; rw [hEqH] at hhF
          exact ⟨hfF, hgF, hhF⟩
        · intro _
          have hr := hR rfl
          have ⟨h1, hCompGH⟩ := bool_and_elim'' hr
          have ⟨_, hfT⟩ := bool_and_elim'' h1
          have ⟨h2, hhT⟩ := bool_and_elim'' hCompGH
          have ⟨_, hgT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hgT, hhT⟩
        · intro _
          have hl := hL rfl
          have ⟨h1, hhT⟩ := bool_and_elim'' hl
          have ⟨_, hCompFG⟩ := bool_and_elim'' h1
          have ⟨h2, hgT⟩ := bool_and_elim'' hCompFG
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hgT, hhT⟩
        · intro _
          have hl := hL rfl
          have ⟨h1, hhT⟩ := bool_and_elim'' hl
          have ⟨_, hCompFG⟩ := bool_and_elim'' h1
          have ⟨h2, hgT⟩ := bool_and_elim'' hCompFG
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hgT, hhT⟩
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfT, hgT, hhT⟩ := hOf h
        have ⟨hz, hu⟩ := hEndsF hfT
        have ⟨hy, _⟩ := hEndsG hgT
        have ⟨hx, _⟩ := hEndsH hhT
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' hx hy) hz) hu) hfT) hgT) hhT
      · intro h
        have ⟨h1, hhT⟩ := bool_and_elim'' h
        have ⟨h2, hgT⟩ := bool_and_elim'' h1
        have ⟨_, hfT⟩ := bool_and_elim'' h2
        cases lhsP <;> cases rhsP <;>
          first | rfl | (rw [hEqF, hEqG, hEqH]; exact bool_and_intro'' (bool_and_intro'' hfT hgT) hhT)
      · intro h
        have ⟨h1, hhT⟩ := bool_and_elim'' h
        have ⟨h2, hgT⟩ := bool_and_elim'' h1
        have ⟨h3, hfT⟩ := bool_and_elim'' h2
        have ⟨h4, hu⟩ := bool_and_elim'' h3
        have ⟨h5, hz⟩ := bool_and_elim'' h4
        have ⟨hx, hy⟩ := bool_and_elim'' h5
        exact ⟨hx, hu, mkCompPure hx hy hu (mkCompPure hy hz hu hfT hgT) hhT,
          mkCompPure hx hz hu hfT (mkCompPure hx hy hz hgT hhT)⟩
    | .leftId X Y f, _, _, _, _, .leftId hf, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP || rhsP then true else fastPureMorSpec f) = true → f.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h; rw [hEqF] at h; exact h
        · intro _; exact hR rfl
        · intro _; exact (bool_and_elim'' (hL rfl)).2
        · intro _; exact hR rfl
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have hfT := hOf h
        have ⟨hx, hy⟩ := hEndsF hfT
        exact bool_and_intro'' (bool_and_intro'' hx hy) hfT
      · intro h
        have ⟨_, hfT⟩ := bool_and_elim'' h
        cases lhsP <;> cases rhsP <;> first | rfl | (rw [hEqF]; exact hfT)
      · intro h
        have ⟨h1, hfT⟩ := bool_and_elim'' h
        have ⟨hx, hy⟩ := bool_and_elim'' h1
        exact ⟨hx, hy, mkCompPure hx hy hy hy hfT, hfT⟩
    | .rightId X Y f, _, _, _, _, .rightId hf, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP || rhsP then true else fastPureMorSpec f) = true → f.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h; rw [hEqF] at h; exact h
        · intro _; exact hR rfl
        · intro _; exact (bool_and_elim'' (bool_and_elim'' (hL rfl)).1).2
        · intro _; exact hR rfl
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have hfT := hOf h
        have ⟨hx, hy⟩ := hEndsF hfT
        exact bool_and_intro'' (bool_and_intro'' hx hy) hfT
      · intro h
        have ⟨_, hfT⟩ := bool_and_elim'' h
        cases lhsP <;> cases rhsP <;> first | rfl | (rw [hEqF]; exact hfT)
      · intro h
        have ⟨h1, hfT⟩ := bool_and_elim'' h
        have ⟨hx, hy⟩ := bool_and_elim'' h1
        exact ⟨hx, hy, mkCompPure hx hx hy hfT hx, hfT⟩
    | .term X f g, _, _, _, _, .term hf hg, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, _⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hFof : (if lhsP then true else fastPureMorSpec f) = true → f.isPure = true := by
        cases lhsP
        · intro h; rw [hEqF] at h; exact h
        · intro _; exact hL rfl
      have hGof : (if rhsP then true else fastPureMorSpec g) = true → g.isPure = true := by
        cases rhsP
        · intro h; rw [hEqG] at h; exact h
        · intro _; exact hR rfl
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, h2⟩ := bool_and_elim'' h
        have hfT := hFof h1
        have hgT := hGof h2
        have ⟨hx, _⟩ := hEndsF hfT
        exact bool_and_intro'' (bool_and_intro'' hx hfT) hgT
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨_, hfT⟩ := bool_and_elim'' h1
        have hA : (if lhsP then true else fastPureMorSpec f) = true := by
          cases lhsP <;> first | rfl | (rw [hEqF]; exact hfT)
        have hB : (if rhsP then true else fastPureMorSpec g) = true := by
          cases rhsP <;> first | rfl | (rw [hEqG]; exact hgT)
        exact bool_and_intro'' hA hB
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨hx, hfT⟩ := bool_and_elim'' h1
        exact ⟨hx, rfl, hfT, hgT⟩
    | .pi1Pi2 X Y S f g, _, _, _, _, .pi1Pi2 hf hg, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP || rhsP then true else fastPureMorSpec f && fastPureMorSpec g) = true →
          f.isPure = true ∧ g.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h
          have ⟨hfF, hgF⟩ := bool_and_elim'' h
          rw [hEqF] at hfF; rw [hEqG] at hgF
          exact ⟨hfF, hgF⟩
        · intro _
          have hr := hR rfl
          have ⟨h1, hPi2⟩ := bool_and_elim'' hr
          have ⟨_, _⟩ := bool_and_elim'' h1
          have ⟨h2, hgT⟩ := bool_and_elim'' hPi2
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hgT⟩
        · intro _
          have hl := hL rfl
          have ⟨h1, hPi1⟩ := bool_and_elim'' hl
          have ⟨_, _⟩ := bool_and_elim'' h1
          have ⟨h2, hgT⟩ := bool_and_elim'' hPi1
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hgT⟩
        · intro _
          have hl := hL rfl
          have ⟨h1, hPi1⟩ := bool_and_elim'' hl
          have ⟨_, _⟩ := bool_and_elim'' h1
          have ⟨h2, hgT⟩ := bool_and_elim'' hPi1
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hgT⟩
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfT, hgT⟩ := hOf h
        have ⟨hx, hs⟩ := hEndsF hfT
        have ⟨hy, _⟩ := hEndsG hgT
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hfT) hgT
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨_, hfT⟩ := bool_and_elim'' h1
        cases lhsP <;> cases rhsP <;>
          first | rfl | (rw [hEqF, hEqG]; exact bool_and_intro'' hfT hgT)
      · intro h
        have ⟨h1, hgT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hs⟩ := bool_and_elim'' h2
        have ⟨hx, hy⟩ := bool_and_elim'' h3
        have hFib := mkFibObPure hx hy hs hfT hgT
        exact ⟨hFib, hs,
          mkCompPure hFib hx hs hfT (mkPi1Pure hx hy hs hfT hgT),
          mkCompPure hFib hy hs hgT (mkPi2Pure hx hy hs hfT hgT)⟩
    | .fib1 X Y S Z f g u v p, _, _, _, _, .fib1 hf hg hu hv hp, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      have ⟨hEqU, hEndsU⟩ := fastPureMorSpec_spec hu
      have ⟨hEqV, _⟩ := fastPureMorSpec_spec hv
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        cases lhsP
        · have ⟨h1, hpF⟩ := bool_and_elim'' h
          have ⟨h2, hvF⟩ := bool_and_elim'' h1
          have ⟨h3, huCond⟩ := bool_and_elim'' h2
          have ⟨hfF, hgF⟩ := bool_and_elim'' h3
          rw [hEqF] at hfF; rw [hEqG] at hgF; rw [hEqV] at hvF
          have huT : u.isPure = true := by
            cases rhsP
            · rw [hEqU] at huCond; exact huCond
            · exact hR rfl
          have ⟨hx, hs⟩ := hEndsF hfF
          have ⟨hy, _⟩ := hEndsG hgF
          have ⟨hz, _⟩ := hEndsU huT
          have hEndL := mkCompPure hz hx hs hfF huT
          have hEndR := mkCompPure hz hy hs hgF hvF
          have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hEndL) (fun _ => hEndR)
          rw [hEqP] at hpF
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
            (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hz)
              hfF) hgF) huT) hvF) hpF
        · have hl := hL rfl
          have ⟨_, hFib⟩ := bool_and_elim'' hl
          exact hFib
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨h2, hvT⟩ := bool_and_elim'' h1
        have ⟨h3, huT⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        have hEndL := mkCompPure hz hx hs hfT huT
        have hEndR := mkCompPure hz hy hs hgT hvT
        have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hEndL) (fun _ => hEndR)
        cases lhsP
        · have hUcond : (if rhsP then true else fastPureMorSpec u) = true := by
            cases rhsP <;> first | rfl | (rw [hEqU]; exact huT)
          rw [hEqF, hEqG, hEqV, hEqP]
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hfT hgT) hUcond) hvT) hpT
        · rfl
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨h2, hvT⟩ := bool_and_elim'' h1
        have ⟨h3, huT⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        have hFibOb := mkFibObPure hx hy hs hfT hgT
        have hPi1 := mkPi1Pure hx hy hs hfT hgT
        have hFibM := mkFibMorPure hx hy hs hz hfT hgT huT hvT hpT
        exact ⟨hz, hx, mkCompPure hz hFibOb hx hPi1 hFibM, huT⟩
    | .fib2 X Y S Z f g u v p, _, _, _, _, .fib2 hf hg hu hv hp, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, hEndsG⟩ := fastPureMorSpec_spec hg
      have ⟨hEqU, hEndsU⟩ := fastPureMorSpec_spec hu
      have ⟨hEqV, _⟩ := fastPureMorSpec_spec hv
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        cases lhsP
        · have ⟨h1, hpF⟩ := bool_and_elim'' h
          have ⟨h2, hvCond⟩ := bool_and_elim'' h1
          have ⟨h3, huF⟩ := bool_and_elim'' h2
          have ⟨hfF, hgF⟩ := bool_and_elim'' h3
          rw [hEqF] at hfF; rw [hEqG] at hgF; rw [hEqU] at huF
          have hvT : v.isPure = true := by
            cases rhsP
            · rw [hEqV] at hvCond; exact hvCond
            · exact hR rfl
          have ⟨hx, hs⟩ := hEndsF hfF
          have ⟨hy, _⟩ := hEndsG hgF
          have ⟨hz, _⟩ := hEndsU huF
          have hEndL := mkCompPure hz hx hs hfF huF
          have hEndR := mkCompPure hz hy hs hgF hvT
          have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hEndL) (fun _ => hEndR)
          rw [hEqP] at hpF
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
            (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hs) hz)
              hfF) hgF) huF) hvT) hpF
        · have hl := hL rfl
          have ⟨_, hFib⟩ := bool_and_elim'' hl
          exact hFib
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨h2, hvT⟩ := bool_and_elim'' h1
        have ⟨h3, huT⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        have hEndL := mkCompPure hz hx hs hfT huT
        have hEndR := mkCompPure hz hy hs hgT hvT
        have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hEndL) (fun _ => hEndR)
        cases lhsP
        · have hVcond : (if rhsP then true else fastPureMorSpec v) = true := by
            cases rhsP <;> first | rfl | (rw [hEqV]; exact hvT)
          rw [hEqF, hEqG, hEqU, hEqP]
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hfT hgT) huT) hVcond) hpT
        · rfl
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨h2, hvT⟩ := bool_and_elim'' h1
        have ⟨h3, huT⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        have hFibOb := mkFibObPure hx hy hs hfT hgT
        have hPi2 := mkPi2Pure hx hy hs hfT hgT
        have hFibM := mkFibMorPure hx hy hs hz hfT hgT huT hvT hpT
        exact ⟨hz, hy, mkCompPure hz hFibOb hy hPi2 hFibM, hvT⟩
    | .fibUnique X Y S Z f g a b p₁ p₂, _, _, _, _, .fibUnique hf hg ha hb hp1 hp2, lhsP, rhsP, hL, hR => by
      have hLa : lhsP = true → (RawMor.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a).isPure = true := fun h =>
        have haT := hL h
        have ⟨hz, hFib⟩ := (fastPureMorSpec_spec ha).2 haT
        have ⟨h1, _⟩ := bool_and_elim'' hFib
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, _⟩ := bool_and_elim'' h2
        have ⟨hx, _⟩ := bool_and_elim'' h3
        mkCompPure hz hFib hx hFib haT
      have hRb : rhsP = true → (RawMor.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b).isPure = true := fun h =>
        have hbT := hR h
        have ⟨hz, hFib⟩ := (fastPureMorSpec_spec hb).2 hbT
        have ⟨h1, _⟩ := bool_and_elim'' hFib
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, _⟩ := bool_and_elim'' h2
        have ⟨hx, _⟩ := bool_and_elim'' h3
        mkCompPure hz hFib hx hFib hbT
      have hLa2 : lhsP = true → (RawMor.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a).isPure = true := fun h =>
        have haT := hL h
        have ⟨hz, hFib⟩ := (fastPureMorSpec_spec ha).2 haT
        have ⟨h1, _⟩ := bool_and_elim'' hFib
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, _⟩ := bool_and_elim'' h2
        have ⟨_, hy⟩ := bool_and_elim'' h3
        mkCompPure hz hFib hy hFib haT
      have hRb2 : rhsP = true → (RawMor.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b).isPure = true := fun h =>
        have hbT := hR h
        have ⟨hz, hFib⟩ := (fastPureMorSpec_spec hb).2 hbT
        have ⟨h1, _⟩ := bool_and_elim'' hFib
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, _⟩ := bool_and_elim'' h2
        have ⟨_, hy⟩ := bool_and_elim'' h3
        mkCompPure hz hFib hy hFib hbT
      have ⟨hEqP1, hEndsP1⟩ := fastPureProofSpec_spec hp1 lhsP rhsP hLa hRb
      have ⟨hEqP2, _⟩ := fastPureProofSpec_spec hp2 lhsP rhsP hLa2 hRb2
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hp1F, hp2F⟩ := bool_and_elim'' h
        rw [hEqP1] at hp1F; rw [hEqP2] at hp2F
        have ⟨hz, _, hcL, hcR⟩ := hEndsP1 hp1F
        have ⟨h1, haT⟩ := bool_and_elim'' hcL
        have ⟨_, hbT⟩ := bool_and_elim'' hcR
        have ⟨h3, hPi1⟩ := bool_and_elim'' h1
        have ⟨_, hx⟩ := bool_and_elim'' h3
        have ⟨h4, hgT⟩ := bool_and_elim'' hPi1
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hs⟩ := bool_and_elim'' h5
        have ⟨_, hy⟩ := bool_and_elim'' h6
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
            (bool_and_intro'' hx hy) hs) hz) hfT) hgT) haT) hbT) hp1F) hp2F
      · intro h
        have ⟨h1, hp2T⟩ := bool_and_elim'' h
        have ⟨_, hp1T⟩ := bool_and_elim'' h1
        rw [hEqP1, hEqP2]
        exact bool_and_intro'' hp1T hp2T
      · intro h
        have ⟨h0, _⟩ := bool_and_elim'' h
        have ⟨h1, _⟩ := bool_and_elim'' h0
        have ⟨h2, hbT⟩ := bool_and_elim'' h1
        have ⟨h3, haT⟩ := bool_and_elim'' h2
        have ⟨h4, hgT⟩ := bool_and_elim'' h3
        have ⟨h5, hfT⟩ := bool_and_elim'' h4
        have ⟨h6, hz⟩ := bool_and_elim'' h5
        have ⟨h7, hs⟩ := bool_and_elim'' h6
        have ⟨hx, hy⟩ := bool_and_elim'' h7
        exact ⟨hz, mkFibObPure hx hy hs hfT hgT, haT, hbT⟩
    | .curryEval X Y Z f q, _, _, _, _, .curryEval hX hY hZ hf hq, lhsP, rhsP, hL, hR => by
      have hEqX := fastPureObSpec_spec hX
      have hEqY := fastPureObSpec_spec hY
      have hEqZ := fastPureObSpec_spec hZ
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        cases lhsP
        · have ⟨hFcond, hqF⟩ := bool_and_elim'' h
          have hfT : f.isPure = true := by
            cases rhsP
            · rw [hEqF] at hFcond; exact hFcond
            · exact hR rfl
          have ⟨hZX, hy⟩ := hEndsF hfT
          have ⟨hz, hx⟩ := rawProd_isPure_iff.1 hZX
          have hExp := mkExpPure hy hx
          have hCurry := mkCurryPure hx hy hz hfT
          have hPi1 := mkPi1Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
          have hPi2 := mkPi2Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
          have hQL := mkCompPure hZX hExp mkTopPure (mkBangPure hExp) (mkCompPure hZX hz hExp hCurry hPi1)
          have hQR := mkCompPure hZX hx mkTopPure (mkBangPure hx) hPi2
          have ⟨hEqQ, _⟩ := fastPureProofSpec_spec hq true true (fun _ => hQL) (fun _ => hQR)
          rw [hEqQ] at hqF
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hz) hfT) hqF
        · have hl := hL rfl
          have ⟨_, hFib⟩ := bool_and_elim'' hl
          have ⟨h1, hqT⟩ := bool_and_elim'' hFib
          have ⟨h2, _⟩ := bool_and_elim'' h1
          have ⟨_, hComp⟩ := bool_and_elim'' h2
          have ⟨h3, _⟩ := bool_and_elim'' hComp
          have ⟨_, hCur⟩ := bool_and_elim'' h3
          exact bool_and_intro'' hCur hqT
      · intro h
        have ⟨h1, hqT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hz⟩ := bool_and_elim'' h2
        have ⟨hx, hy⟩ := bool_and_elim'' h3
        have hZX := rawProd_isPure_iff.2 hz hx
        have hExp := mkExpPure hy hx
        have hCurry := mkCurryPure hx hy hz hfT
        have hPi1 := mkPi1Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hPi2 := mkPi2Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hQL := mkCompPure hZX hExp mkTopPure (mkBangPure hExp) (mkCompPure hZX hz hExp hCurry hPi1)
        have hQR := mkCompPure hZX hx mkTopPure (mkBangPure hx) hPi2
        have ⟨hEqQ, _⟩ := fastPureProofSpec_spec hq true true (fun _ => hQL) (fun _ => hQR)
        cases lhsP
        · have hFcond : (if rhsP then true else fastPureMorSpec f) = true := by
            cases rhsP <;> first | rfl | (rw [hEqF]; exact hfT)
          rw [hEqQ]; exact bool_and_intro'' hFcond hqT
        · rfl
      · intro h
        have ⟨h1, hqT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hz⟩ := bool_and_elim'' h2
        have ⟨hx, hy⟩ := bool_and_elim'' h3
        have hZX := rawProd_isPure_iff.2 hz hx
        have hExp := mkExpPure hy hx
        have hExpProd := rawProd_isPure_iff.2 hExp hx
        have hCurry := mkCurryPure hx hy hz hfT
        have hPi1 := mkPi1Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hPi2 := mkPi2Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hComp := mkCompPure hZX hz hExp hCurry hPi1
        have hFib := mkFibMorPure hExp hx mkTopPure hZX (mkBangPure hExp) (mkBangPure hx) hComp hPi2 hqT
        let _ := hEqX; let _ := hEqY; let _ := hEqZ
        exact ⟨hZX, hy, mkCompPure hZX hExpProd hy (mkEvalPure hx hy) hFib, hfT⟩
    | .curryUnique X Y Z f g q p, _, _, _, _, .curryUnique hX hY hZ hf hg hq hp, lhsP, rhsP, hL, hR => by
      have hEqX := fastPureObSpec_spec hX
      have hEqY := fastPureObSpec_spec hY
      have hEqZ := fastPureObSpec_spec hZ
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, _⟩ := fastPureMorSpec_spec hg
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, hpF⟩ := bool_and_elim'' h
        have ⟨h2, hqF⟩ := bool_and_elim'' h1
        have ⟨hGcond, hFcond⟩ := bool_and_elim'' h2
        have hgT : g.isPure = true := by
          cases lhsP
          · rw [hEqG] at hGcond; exact hGcond
          · exact hL rfl
        have hfT : f.isPure = true := by
          cases rhsP
          · rw [hEqF] at hFcond; exact hFcond
          · exact (bool_and_elim'' (hR rfl)).2
        have ⟨hZX, hy⟩ := hEndsF hfT
        have ⟨hz, hx⟩ := rawProd_isPure_iff.1 hZX
        have hExp := mkExpPure hy hx
        have hPi1 := mkPi1Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hPi2 := mkPi2Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hComp := mkCompPure hZX hz hExp hgT hPi1
        have hQL := mkCompPure hZX hExp mkTopPure (mkBangPure hExp) hComp
        have hQR := mkCompPure hZX hx mkTopPure (mkBangPure hx) hPi2
        have ⟨hEqQ, _⟩ := fastPureProofSpec_spec hq true true (fun _ => hQL) (fun _ => hQR)
        rw [hEqQ] at hqF
        have hPL := mkCompPure hZX (rawProd_isPure_iff.2 hExp hx) hy (mkEvalPure hx hy)
          (mkFibMorPure hExp hx mkTopPure hZX (mkBangPure hExp) (mkBangPure hx) hComp hPi2 hqF)
        have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hPL) (fun _ => hfT)
        rw [hEqP] at hpF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' hx hy) hz) hfT) hgT) hqF) hpF
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨h2, hqT⟩ := bool_and_elim'' h1
        have ⟨h3, hgT⟩ := bool_and_elim'' h2
        have ⟨h4, hfT⟩ := bool_and_elim'' h3
        have ⟨h5, hz⟩ := bool_and_elim'' h4
        have ⟨hx, hy⟩ := bool_and_elim'' h5
        have hZX := rawProd_isPure_iff.2 hz hx
        have hExp := mkExpPure hy hx
        have hPi1 := mkPi1Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hPi2 := mkPi2Pure hz hx mkTopPure (mkBangPure hz) (mkBangPure hx)
        have hComp := mkCompPure hZX hz hExp hgT hPi1
        have hQL := mkCompPure hZX hExp mkTopPure (mkBangPure hExp) hComp
        have hQR := mkCompPure hZX hx mkTopPure (mkBangPure hx) hPi2
        have ⟨hEqQ, _⟩ := fastPureProofSpec_spec hq true true (fun _ => hQL) (fun _ => hQR)
        have hPL := mkCompPure hZX (rawProd_isPure_iff.2 hExp hx) hy (mkEvalPure hx hy)
          (mkFibMorPure hExp hx mkTopPure hZX (mkBangPure hExp) (mkBangPure hx) hComp hPi2 hqT)
        have ⟨hEqP, _⟩ := fastPureProofSpec_spec hp true true (fun _ => hPL) (fun _ => hfT)
        have hGc : (if lhsP then true else fastPureMorSpec g) = true := by
          cases lhsP <;> first | rfl | (rw [hEqG]; exact hgT)
        have hFc : (if rhsP then true else fastPureMorSpec f) = true := by
          cases rhsP <;> first | rfl | (rw [hEqF]; exact hfT)
        rw [hEqQ, hEqP]
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hGc hFc) hqT) hpT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, hgT⟩ := bool_and_elim'' h2
        have ⟨h4, hfT⟩ := bool_and_elim'' h3
        have ⟨h5, hz⟩ := bool_and_elim'' h4
        have ⟨hx, hy⟩ := bool_and_elim'' h5
        let _ := hEqX; let _ := hEqY; let _ := hEqZ
        exact ⟨hz, mkExpPure hy hx, hgT, mkCurryPure hx hy hz hfT⟩
    | .recZ X z s, _, _, _, _, .recZ hz hs, lhsP, rhsP, hL, hR => by
      have ⟨hEqZ, hEndsZ⟩ := fastPureMorSpec_spec hz
      have ⟨hEqS, _⟩ := fastPureMorSpec_spec hs
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        cases lhsP
        · have ⟨hZcond, hsF⟩ := bool_and_elim'' h
          rw [hEqS] at hsF
          have hzT : z.isPure = true := by
            cases rhsP
            · rw [hEqZ] at hZcond; exact hZcond
            · exact hR rfl
          have ⟨_, hx⟩ := hEndsZ hzT
          exact bool_and_intro'' (bool_and_intro'' hx hzT) hsF
        · have hl := hL rfl
          have ⟨h1, _⟩ := bool_and_elim'' hl
          have ⟨_, hRec⟩ := bool_and_elim'' h1
          exact hRec
      · intro h
        have ⟨h1, hsT⟩ := bool_and_elim'' h
        have ⟨_, hzT⟩ := bool_and_elim'' h1
        cases lhsP
        · have hZc : (if rhsP then true else fastPureMorSpec z) = true := by
            cases rhsP <;> first | rfl | (rw [hEqZ]; exact hzT)
          rw [hEqS]; exact bool_and_intro'' hZc hsT
        · rfl
      · intro h
        have ⟨h1, hsT⟩ := bool_and_elim'' h
        have ⟨hx, hzT⟩ := bool_and_elim'' h1
        exact ⟨rfl, hx, mkCompPure mkTopPure mkNatObPure hx (mkNatRecPure hx hzT hsT) mkZeroPure, hzT⟩
    | .recS X z s, _, _, _, _, .recS hz hs, lhsP, rhsP, hL, hR => by
      have ⟨hEqZ, hEndsZ⟩ := fastPureMorSpec_spec hz
      have ⟨hEqS, _⟩ := fastPureMorSpec_spec hs
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP || rhsP then true else fastPureMorSpec z && fastPureMorSpec s) = true →
          z.isPure = true ∧ s.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h
          have ⟨hzF, hsF⟩ := bool_and_elim'' h
          rw [hEqZ] at hzF; rw [hEqS] at hsF
          exact ⟨hzF, hsF⟩
        · intro _
          have hr := hR rfl
          have ⟨_, hRec⟩ := bool_and_elim'' hr
          have ⟨h1, hsT⟩ := bool_and_elim'' hRec
          have ⟨_, hzT⟩ := bool_and_elim'' h1
          exact ⟨hzT, hsT⟩
        · intro _
          have hl := hL rfl
          have ⟨h1, _⟩ := bool_and_elim'' hl
          have ⟨_, hRec⟩ := bool_and_elim'' h1
          have ⟨h2, hsT⟩ := bool_and_elim'' hRec
          have ⟨_, hzT⟩ := bool_and_elim'' h2
          exact ⟨hzT, hsT⟩
        · intro _
          have hr := hR rfl
          have ⟨_, hRec⟩ := bool_and_elim'' hr
          have ⟨h1, hsT⟩ := bool_and_elim'' hRec
          have ⟨_, hzT⟩ := bool_and_elim'' h1
          exact ⟨hzT, hsT⟩
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hzT, hsT⟩ := hOf h
        have ⟨_, hx⟩ := hEndsZ hzT
        exact bool_and_intro'' (bool_and_intro'' hx hzT) hsT
      · intro h
        have ⟨h1, hsT⟩ := bool_and_elim'' h
        have ⟨_, hzT⟩ := bool_and_elim'' h1
        cases lhsP <;> cases rhsP <;>
          first | rfl | (rw [hEqZ, hEqS]; exact bool_and_intro'' hzT hsT)
      · intro h
        have ⟨h1, hsT⟩ := bool_and_elim'' h
        have ⟨hx, hzT⟩ := bool_and_elim'' h1
        have hRec := mkNatRecPure hx hzT hsT
        exact ⟨rfl, hx, mkCompPure mkNatObPure mkNatObPure hx hRec mkSucPure,
          mkCompPure mkNatObPure hx hx hsT hRec⟩
    | .recUnique X z s f pz ps, _, _, _, _, .recUnique hz hs hf hpz hps, lhsP, rhsP, hL, hR => by
      have ⟨hEqZ, hEndsZ⟩ := fastPureMorSpec_spec hz
      have ⟨hEqS, _⟩ := fastPureMorSpec_spec hs
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, hpsF⟩ := bool_and_elim'' h
        have ⟨h2, hpzF⟩ := bool_and_elim'' h1
        have ⟨hFcond, hZScond⟩ := bool_and_elim'' h2
        have hfT : f.isPure = true := by
          cases lhsP
          · rw [hEqF] at hFcond; exact hFcond
          · exact hL rfl
        have hZS : z.isPure = true ∧ s.isPure = true := by
          cases rhsP
          · have ⟨hzF, hsF⟩ := bool_and_elim'' hZScond
            rw [hEqZ] at hzF; rw [hEqS] at hsF
            exact ⟨hzF, hsF⟩
          · have hr := hR rfl
            have ⟨h3, hsT⟩ := bool_and_elim'' hr
            have ⟨_, hzT⟩ := bool_and_elim'' h3
            exact ⟨hzT, hsT⟩
        have ⟨hzT, hsT⟩ := hZS
        have ⟨_, hx⟩ := hEndsF hfT
        have hPzL := mkCompPure mkTopPure mkNatObPure hx hfT mkZeroPure
        have hPsL := mkCompPure mkNatObPure mkNatObPure hx hfT mkSucPure
        have hPsR := mkCompPure mkNatObPure hx hx hsT hfT
        have ⟨hEqPz, _⟩ := fastPureProofSpec_spec hpz true true (fun _ => hPzL) (fun _ => hzT)
        have ⟨hEqPs, _⟩ := fastPureProofSpec_spec hps true true (fun _ => hPsL) (fun _ => hPsR)
        rw [hEqPz] at hpzF; rw [hEqPs] at hpsF
        let _ := hEndsZ
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' hx hzT) hsT) hfT) hpzF) hpsF
      · intro h
        have ⟨h1, hpsT⟩ := bool_and_elim'' h
        have ⟨h2, hpzT⟩ := bool_and_elim'' h1
        have ⟨h3, hfT⟩ := bool_and_elim'' h2
        have ⟨h4, hsT⟩ := bool_and_elim'' h3
        have ⟨hx, hzT⟩ := bool_and_elim'' h4
        have hPzL := mkCompPure mkTopPure mkNatObPure hx hfT mkZeroPure
        have hPsL := mkCompPure mkNatObPure mkNatObPure hx hfT mkSucPure
        have hPsR := mkCompPure mkNatObPure hx hx hsT hfT
        have ⟨hEqPz, _⟩ := fastPureProofSpec_spec hpz true true (fun _ => hPzL) (fun _ => hzT)
        have ⟨hEqPs, _⟩ := fastPureProofSpec_spec hps true true (fun _ => hPsL) (fun _ => hPsR)
        have hFc : (if lhsP then true else fastPureMorSpec f) = true := by
          cases lhsP <;> first | rfl | (rw [hEqF]; exact hfT)
        have hZSc : (if rhsP then true else fastPureMorSpec z && fastPureMorSpec s) = true := by
          cases rhsP <;> first | rfl | (rw [hEqZ, hEqS]; exact bool_and_intro'' hzT hsT)
        rw [hEqPz, hEqPs]
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hFc hZSc) hpzT) hpsT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, hfT⟩ := bool_and_elim'' h2
        have ⟨h4, hsT⟩ := bool_and_elim'' h3
        have ⟨hx, hzT⟩ := bool_and_elim'' h4
        exact ⟨rfl, hx, hfT, mkNatRecPure hx hzT hsT⟩
    | .chiComm X Y f mono, _, _, _, _, .chiComm hf hm, lhsP, _, hL, _ => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        cases lhsP
        · have ⟨hfF, hmF⟩ := bool_and_elim'' h
          rw [hEqF] at hfF
          have ⟨hx, hy⟩ := hEndsF hfF
          have hPi1 := mkPi1Pure hx hx hy hfF hfF
          have hPi2 := mkPi2Pure hx hx hy hfF hfF
          have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hPi1) (fun _ => hPi2)
          rw [hEqM] at hmF
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hfF) hmF
        · have hl := hL rfl
          have ⟨h1, hfT⟩ := bool_and_elim'' hl
          have ⟨h2, hChi⟩ := bool_and_elim'' h1
          have ⟨h3, _⟩ := bool_and_elim'' h2
          have ⟨hx, hy⟩ := bool_and_elim'' h3
          have ⟨_, hmT⟩ := bool_and_elim'' hChi
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hfT) hmT
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        have hPi1 := mkPi1Pure hx hx hy hfT hfT
        have hPi2 := mkPi2Pure hx hx hy hfT hfT
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hPi1) (fun _ => hPi2)
        cases lhsP
        · rw [hEqF, hEqM]; exact bool_and_intro'' hfT hmT
        · rfl
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        exact ⟨hx, rfl, mkCompPure hx hy mkOmegaObPure (mkChiPure hx hy hfT hmT) hfT,
          mkCompPure hx mkTopPure mkOmegaObPure mkTruePure (mkBangPure hx)⟩
    | .omegaFactor X Y f mono, _, _, _, _, .omegaFactor hf hm, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP || rhsP then true else fastPureMorSpec f && fastPureProofSpec true true mono) = true →
          f.isPure = true ∧ mono.isPure = true := by
        cases lhsP <;> cases rhsP
        · intro h
          have ⟨hfF, hmF⟩ := bool_and_elim'' h
          rw [hEqF] at hfF
          have ⟨hx, hy⟩ := hEndsF hfF
          have hPi1 := mkPi1Pure hx hx hy hfF hfF
          have hPi2 := mkPi2Pure hx hx hy hfF hfF
          have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hPi1) (fun _ => hPi2)
          rw [hEqM] at hmF
          exact ⟨hfF, hmF⟩
        · intro _
          have hr := hR rfl
          have ⟨h1, _⟩ := bool_and_elim'' hr
          have ⟨_, hChi⟩ := bool_and_elim'' h1
          have ⟨h2, hmT⟩ := bool_and_elim'' hChi
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hmT⟩
        · intro _
          have hl := hL rfl
          have ⟨h1, hOm⟩ := bool_and_elim'' hl
          have ⟨_, hfT⟩ := bool_and_elim'' h1
          have ⟨_, hmT⟩ := bool_and_elim'' hOm
          exact ⟨hfT, hmT⟩
        · intro _
          have hr := hR rfl
          have ⟨h1, _⟩ := bool_and_elim'' hr
          have ⟨_, hChi⟩ := bool_and_elim'' h1
          have ⟨h2, hmT⟩ := bool_and_elim'' hChi
          have ⟨_, hfT⟩ := bool_and_elim'' h2
          exact ⟨hfT, hmT⟩
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hfT, hmT⟩ := hOf h
        have ⟨hx, hy⟩ := hEndsF hfT
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hx hy) hfT) hmT
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        have hPi1 := mkPi1Pure hx hx hy hfT hfT
        have hPi2 := mkPi2Pure hx hx hy hfT hfT
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hPi1) (fun _ => hPi2)
        cases lhsP <;> cases rhsP <;>
          first | rfl | (rw [hEqF, hEqM]; exact bool_and_intro'' hfT hmT)
      · intro h
        have ⟨h1, hmT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨hx, hy⟩ := bool_and_elim'' h2
        have hChi := mkChiPure hx hy hfT hmT
        have hFib := mkFibObPure hy mkTopPure mkOmegaObPure hChi mkTruePure
        exact ⟨hFib, hy, mkCompPure hFib hx hy hfT (mkOmegaPure hx hy hfT hmT),
          mkPi1Pure hy mkTopPure mkOmegaObPure hChi mkTruePure⟩
    | .chiUnique Y f g u v p₁ p₂, _, _, _, _, .chiUnique hf hg hu hv hp1 hp2, lhsP, rhsP, hL, hR => by
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      have ⟨hEqG, _⟩ := fastPureMorSpec_spec hg
      have ⟨hEqU, _⟩ := fastPureMorSpec_spec hu
      have ⟨hEqV, _⟩ := fastPureMorSpec_spec hv
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, hp2F⟩ := bool_and_elim'' h
        have ⟨h2, hp1F⟩ := bool_and_elim'' h1
        have ⟨h3, hvF⟩ := bool_and_elim'' h2
        have ⟨h4, huF⟩ := bool_and_elim'' h3
        have ⟨hFcond, hGcond⟩ := bool_and_elim'' h4
        rw [hEqU] at huF; rw [hEqV] at hvF
        have hfT : f.isPure = true := by
          cases lhsP
          · rw [hEqF] at hFcond; exact hFcond
          · exact hL rfl
        have hgT : g.isPure = true := by
          cases rhsP
          · rw [hEqG] at hGcond; exact hGcond
          · exact hR rfl
        have ⟨hy, _⟩ := hEndsF hfT
        have hFibF := mkFibObPure hy mkTopPure mkOmegaObPure hfT mkTruePure
        have hFibG := mkFibObPure hy mkTopPure mkOmegaObPure hgT mkTruePure
        have hP1L := mkCompPure hFibF hFibG hy (mkPi1Pure hy mkTopPure mkOmegaObPure hgT mkTruePure) huF
        have hP1R := mkPi1Pure hy mkTopPure mkOmegaObPure hfT mkTruePure
        have hP2L := mkCompPure hFibG hFibF hy (mkPi1Pure hy mkTopPure mkOmegaObPure hfT mkTruePure) hvF
        have hP2R := mkPi1Pure hy mkTopPure mkOmegaObPure hgT mkTruePure
        have ⟨hEqP1, _⟩ := fastPureProofSpec_spec hp1 true true (fun _ => hP1L) (fun _ => hP1R)
        have ⟨hEqP2, _⟩ := fastPureProofSpec_spec hp2 true true (fun _ => hP2L) (fun _ => hP2R)
        rw [hEqP1] at hp1F; rw [hEqP2] at hp2F
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' (bool_and_intro'' hy hfT) hgT) huF) hvF) hp1F) hp2F
      · intro h
        have ⟨h1, hp2T⟩ := bool_and_elim'' h
        have ⟨h2, hp1T⟩ := bool_and_elim'' h1
        have ⟨h3, hvT⟩ := bool_and_elim'' h2
        have ⟨h4, huT⟩ := bool_and_elim'' h3
        have ⟨h5, hgT⟩ := bool_and_elim'' h4
        have ⟨hy, hfT⟩ := bool_and_elim'' h5
        have hFibF := mkFibObPure hy mkTopPure mkOmegaObPure hfT mkTruePure
        have hFibG := mkFibObPure hy mkTopPure mkOmegaObPure hgT mkTruePure
        have hP1L := mkCompPure hFibF hFibG hy (mkPi1Pure hy mkTopPure mkOmegaObPure hgT mkTruePure) huT
        have hP1R := mkPi1Pure hy mkTopPure mkOmegaObPure hfT mkTruePure
        have hP2L := mkCompPure hFibG hFibF hy (mkPi1Pure hy mkTopPure mkOmegaObPure hfT mkTruePure) hvT
        have hP2R := mkPi1Pure hy mkTopPure mkOmegaObPure hgT mkTruePure
        have ⟨hEqP1, _⟩ := fastPureProofSpec_spec hp1 true true (fun _ => hP1L) (fun _ => hP1R)
        have ⟨hEqP2, _⟩ := fastPureProofSpec_spec hp2 true true (fun _ => hP2L) (fun _ => hP2R)
        have hFc : (if lhsP then true else fastPureMorSpec f) = true := by
          cases lhsP <;> first | rfl | (rw [hEqF]; exact hfT)
        have hGc : (if rhsP then true else fastPureMorSpec g) = true := by
          cases rhsP <;> first | rfl | (rw [hEqG]; exact hgT)
        rw [hEqU, hEqV, hEqP1, hEqP2]
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hFc hGc) huT) hvT) hp1T) hp2T
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, _⟩ := bool_and_elim'' h1
        have ⟨h3, _⟩ := bool_and_elim'' h2
        have ⟨h4, _⟩ := bool_and_elim'' h3
        have ⟨h5, hgT⟩ := bool_and_elim'' h4
        have ⟨hy, hfT⟩ := bool_and_elim'' h5
        exact ⟨hy, rfl, hfT, hgT⟩
    | .imIntro E B p, _, _, _, _, .imIntro hp, lhsP, _, hL, _ => by
      have ⟨hEqP, hEndsP⟩ := fastPureMorSpec_spec hp
      dsimp only [fastPureProofSpec, RawProof.isPure]
      have hOf : (if lhsP then true else fastPureMorSpec p) = true → p.isPure = true := by
        cases lhsP
        · intro h; rw [hEqP] at h; exact h
        · intro _; exact (bool_and_elim'' (hL rfl)).2
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have hpT := hOf h
        have ⟨he, hb⟩ := hEndsP hpT
        exact bool_and_intro'' (bool_and_intro'' he hb) hpT
      · intro h
        have ⟨_, hpT⟩ := bool_and_elim'' h
        cases lhsP <;> first | rfl | (rw [hEqP]; exact hpT)
      · intro h
        have ⟨h1, hpT⟩ := bool_and_elim'' h
        have ⟨he, hb⟩ := bool_and_elim'' h1
        exact ⟨he, rfl, mkCompPure he hb mkOmegaObPure (mkImPure he hb hpT) hpT,
          mkCompPure he mkTopPure mkOmegaObPure mkTruePure (mkBangPure he)⟩
    | .imElim E B p ψ hM, _, _, _, _, .imElim hp hpsi hh, lhsP, _, hL, _ => by
      have ⟨hEqP, hEndsP⟩ := fastPureMorSpec_spec hp
      have ⟨hEqPsi, _⟩ := fastPureMorSpec_spec hpsi
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hCond, hhF⟩ := bool_and_elim'' h
        have ⟨hpT, hpsiT⟩ : p.isPure = true ∧ ψ.isPure = true := by
          cases lhsP
          · have ⟨hpF, hpsiF⟩ := bool_and_elim'' hCond
            rw [hEqP] at hpF; rw [hEqPsi] at hpsiF
            exact ⟨hpF, hpsiF⟩
          · have hl := hL rfl
            have ⟨h1, hPi⟩ := bool_and_elim'' hl
            have ⟨_, hpsiT⟩ := bool_and_elim'' h1
            have ⟨h2, _⟩ := bool_and_elim'' hPi
            have ⟨_, hIm⟩ := bool_and_elim'' h2
            have ⟨_, hpT⟩ := bool_and_elim'' hIm
            exact ⟨hpT, hpsiT⟩
        have ⟨he, hb⟩ := hEndsP hpT
        have hHL := mkCompPure he hb mkOmegaObPure hpsiT hpT
        have hHR := mkCompPure he mkTopPure mkOmegaObPure mkTruePure (mkBangPure he)
        have ⟨hEqH, _⟩ := fastPureProofSpec_spec hh true true (fun _ => hHL) (fun _ => hHR)
        rw [hEqH] at hhF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' he hb) hpT) hpsiT) hhF
      · intro h
        have ⟨h1, hhT⟩ := bool_and_elim'' h
        have ⟨h2, hpsiT⟩ := bool_and_elim'' h1
        have ⟨h3, hpT⟩ := bool_and_elim'' h2
        have ⟨he, hb⟩ := bool_and_elim'' h3
        have hHL := mkCompPure he hb mkOmegaObPure hpsiT hpT
        have hHR := mkCompPure he mkTopPure mkOmegaObPure mkTruePure (mkBangPure he)
        have ⟨hEqH, _⟩ := fastPureProofSpec_spec hh true true (fun _ => hHL) (fun _ => hHR)
        have hC : (if lhsP then true else fastPureMorSpec p && fastPureMorSpec ψ) = true := by
          cases lhsP <;> first | rfl | (rw [hEqP, hEqPsi]; exact bool_and_intro'' hpT hpsiT)
        rw [hEqH]; exact bool_and_intro'' hC hhT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, hpsiT⟩ := bool_and_elim'' h1
        have ⟨h3, hpT⟩ := bool_and_elim'' h2
        have ⟨he, hb⟩ := bool_and_elim'' h3
        have hIm := mkImPure he hb hpT
        have hFib := mkFibObPure hb mkTopPure mkOmegaObPure hIm mkTruePure
        exact ⟨hFib, rfl, mkCompPure hFib hb mkOmegaObPure hpsiT (mkPi1Pure hb mkTopPure mkOmegaObPure hIm mkTruePure),
          mkCompPure hFib mkTopPure mkOmegaObPure mkTruePure (mkBangPure hFib)⟩
    | .imElimParam P E B p ρ hM, _, _, _, _, .imElimParam hP hp hrho hh, lhsP, _, hL, _ => by
      have hEqP := fastPureObSpec_spec hP
      have ⟨hEqPr, hEndsPr⟩ := fastPureMorSpec_spec hp
      have ⟨hEqRho, _⟩ := fastPureMorSpec_spec hrho
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨hCond, hhF⟩ := bool_and_elim'' h
        have ⟨hPT, hpT, hrhoT⟩ : P.isPure = true ∧ p.isPure = true ∧ ρ.isPure = true := by
          cases lhsP
          · have ⟨h1, hrF⟩ := bool_and_elim'' hCond
            have ⟨hPF, hpF⟩ := bool_and_elim'' h1
            rw [hEqP] at hPF; rw [hEqPr] at hpF; rw [hEqRho] at hrF
            exact ⟨hPF, hpF, hrF⟩
          · have hrhoT := hL rfl
            have ⟨hDom, _⟩ := (fastPureMorSpec_spec hrho).2 hrhoT
            have ⟨hPT, hIm⟩ := rawProd_isPure_iff.1 hDom
            have ⟨_, _, hpT⟩ := rawImComp_isPure_iff.1 hIm
            exact ⟨hPT, hpT, hrhoT⟩
        have ⟨he, hb⟩ := hEndsPr hpT
        have hDomPE := rawProd_isPure_iff.2 hPT he
        have hDomPI := rawProd_isPure_iff.2 hPT (rawImComp_isPure_iff.2 he hb hpT)
        have hPM := rawImParamMap_isPure_iff hPT he hb hpT
        have hHL := mkCompPure hDomPE hDomPI mkOmegaObPure hrhoT hPM
        have hHR := mkCompPure hDomPE mkTopPure mkOmegaObPure mkTruePure (mkBangPure hDomPE)
        have ⟨hEqH, _⟩ := fastPureProofSpec_spec hh true true (fun _ => hHL) (fun _ => hHR)
        rw [hEqH] at hhF
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' hPT he) hb) hpT) hrhoT) hhF
      · intro h
        have ⟨h1, hhT⟩ := bool_and_elim'' h
        have ⟨h2, hrhoT⟩ := bool_and_elim'' h1
        have ⟨h3, hpT⟩ := bool_and_elim'' h2
        have ⟨h4, hb⟩ := bool_and_elim'' h3
        have ⟨hPT, he⟩ := bool_and_elim'' h4
        have hDomPE := rawProd_isPure_iff.2 hPT he
        have hDomPI := rawProd_isPure_iff.2 hPT (rawImComp_isPure_iff.2 he hb hpT)
        have hPM := rawImParamMap_isPure_iff hPT he hb hpT
        have hHL := mkCompPure hDomPE hDomPI mkOmegaObPure hrhoT hPM
        have hHR := mkCompPure hDomPE mkTopPure mkOmegaObPure mkTruePure (mkBangPure hDomPE)
        have ⟨hEqH, _⟩ := fastPureProofSpec_spec hh true true (fun _ => hHL) (fun _ => hHR)
        have hC : (if lhsP then true else fastPureObSpec P && fastPureMorSpec p && fastPureMorSpec ρ) = true := by
          cases lhsP <;> first | rfl | (rw [hEqP, hEqPr, hEqRho]; exact bool_and_intro'' (bool_and_intro'' hPT hpT) hrhoT)
        rw [hEqH]; exact bool_and_intro'' hC hhT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, hrhoT⟩ := bool_and_elim'' h1
        have ⟨h3, hpT⟩ := bool_and_elim'' h2
        have ⟨h4, hb⟩ := bool_and_elim'' h3
        have ⟨hPT, he⟩ := bool_and_elim'' h4
        have hDomPI := rawProd_isPure_iff.2 hPT (rawImComp_isPure_iff.2 he hb hpT)
        exact ⟨hDomPI, rfl, hrhoT, mkCompPure hDomPI mkTopPure mkOmegaObPure mkTruePure (mkBangPure hDomPI)⟩
    | .imDescParamBeta P E B Z p f hResp, _, _, _, _, .imDescParamBeta hP hZ hp hf hRespWf, lhsP, rhsP, hL, hR => by
      have hEqP := fastPureObSpec_spec hP
      have hEqZ := fastPureObSpec_spec hZ
      have ⟨hEqPr, hEndsPr⟩ := fastPureMorSpec_spec hp
      have ⟨hEqF, hEndsF⟩ := fastPureMorSpec_spec hf
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        cases lhsP
        · have ⟨h1, hRespF⟩ := bool_and_elim'' h
          have ⟨h2, hFcond⟩ := bool_and_elim'' h1
          have ⟨hPF, hPrF⟩ := bool_and_elim'' h2
          rw [hEqP] at hPF; rw [hEqPr] at hPrF
          have hfT : f.isPure = true := by
            cases rhsP
            · rw [hEqF] at hFcond; exact hFcond
            · exact hR rfl
          have ⟨he, hb⟩ := hEndsPr hPrF
          have ⟨_, hz⟩ := hEndsF hfT
          have hFibEE := mkFibObPure he he hb hPrF hPrF
          have hPi1 := mkPi1Pure he he hb hPrF hPrF
          have hPi2 := mkPi2Pure he he hb hPrF hPrF
          have hPM1 := rawProdMap_isPure_iff hPF hFibEE hPF he (show (RawMor.id P).isPure = true from hPF) hPi1
          have hPM2 := rawProdMap_isPure_iff hPF hFibEE hPF he (show (RawMor.id P).isPure = true from hPF) hPi2
          have hDomR := rawProd_isPure_iff.2 hPF hFibEE
          have hMidR := rawProd_isPure_iff.2 hPF he
          have hEndL := mkCompPure hDomR hMidR hz hfT hPM1
          have hEndR := mkCompPure hDomR hMidR hz hfT hPM2
          have ⟨hEqR, _⟩ := fastPureProofSpec_spec hRespWf true true (fun _ => hEndL) (fun _ => hEndR)
          rw [hEqR] at hRespF
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
            (bool_and_intro'' (bool_and_intro'' hPF he) hb) hz) hPrF) hfT) hRespF
        · have hl := hL rfl
          have ⟨h1, _⟩ := bool_and_elim'' hl
          have ⟨_, hIDP⟩ := bool_and_elim'' h1
          exact hIDP
      · intro h
        have ⟨h1, hRespT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hpT⟩ := bool_and_elim'' h2
        have ⟨h4, hz⟩ := bool_and_elim'' h3
        have ⟨h5, hb⟩ := bool_and_elim'' h4
        have ⟨hPT, he⟩ := bool_and_elim'' h5
        have hFibEE := mkFibObPure he he hb hpT hpT
        have hPi1 := mkPi1Pure he he hb hpT hpT
        have hPi2 := mkPi2Pure he he hb hpT hpT
        have hPM1 := rawProdMap_isPure_iff hPT hFibEE hPT he (show (RawMor.id P).isPure = true from hPT) hPi1
        have hPM2 := rawProdMap_isPure_iff hPT hFibEE hPT he (show (RawMor.id P).isPure = true from hPT) hPi2
        have hDomR := rawProd_isPure_iff.2 hPT hFibEE
        have hMidR := rawProd_isPure_iff.2 hPT he
        have hEndL := mkCompPure hDomR hMidR hz hfT hPM1
        have hEndR := mkCompPure hDomR hMidR hz hfT hPM2
        have ⟨hEqR, _⟩ := fastPureProofSpec_spec hRespWf true true (fun _ => hEndL) (fun _ => hEndR)
        cases lhsP
        · have hFc : (if rhsP then true else fastPureMorSpec f) = true := by
            cases rhsP <;> first | rfl | (rw [hEqF]; exact hfT)
          rw [hEqP, hEqPr, hEqR]
          exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hPT hpT) hFc) hRespT
        · rfl
      · intro h
        have ⟨h1, hRespT⟩ := bool_and_elim'' h
        have ⟨h2, hfT⟩ := bool_and_elim'' h1
        have ⟨h3, hpT⟩ := bool_and_elim'' h2
        have ⟨h4, hz⟩ := bool_and_elim'' h3
        have ⟨h5, hb⟩ := bool_and_elim'' h4
        have ⟨hPT, he⟩ := bool_and_elim'' h5
        let _ := hEqZ
        have hDomPE := rawProd_isPure_iff.2 hPT he
        have hDomPI := rawProd_isPure_iff.2 hPT (rawImComp_isPure_iff.2 he hb hpT)
        have hIDP := mkImDescParamPure hPT he hb hz hpT hfT hRespT
        have hPM := rawImParamMap_isPure_iff hPT he hb hpT
        exact ⟨hDomPE, hz, mkCompPure hDomPE hDomPI hz hIDP hPM, hfT⟩
    | .diagElim Γ X mono t u hh, _, _, _, _, .diagElim hG hX hm ht hu hhWf, lhsP, rhsP, hL, hR => by
      have hEqG := fastPureObSpec_spec hG
      have hEqX := fastPureObSpec_spec hX
      have ⟨hEqT, hEndsT⟩ := fastPureMorSpec_spec ht
      have ⟨hEqU, hEndsU⟩ := fastPureMorSpec_spec hu
      dsimp only [fastPureProofSpec, RawProof.isPure]
      refine ⟨bool_eq_of_true_iff ?_ ?_, ?_⟩
      · intro h
        have ⟨h1, hhF⟩ := bool_and_elim'' h
        have ⟨h2, hmF⟩ := bool_and_elim'' h1
        have ⟨h3, hXF⟩ := bool_and_elim'' h2
        have ⟨hTcond, hUcond⟩ := bool_and_elim'' h3
        rw [hEqX] at hXF
        have htT : t.isPure = true := by
          cases lhsP
          · rw [hEqT] at hTcond; exact hTcond
          · exact hL rfl
        have huT : u.isPure = true := by
          cases rhsP
          · rw [hEqU] at hUcond; exact hUcond
          · exact hR rfl
        have ⟨hgT, _⟩ := hEndsT htT
        have hXX := rawProd_isPure_iff.2 hXF hXF
        have hDiag := rawDiag_isPure_iff.2 hXF
        have hPi1 := mkPi1Pure hXF hXF hXX hDiag hDiag
        have hPi2 := mkPi2Pure hXF hXF hXX hDiag hDiag
        have ⟨hEqM, hEndsM⟩ := fastPureProofSpec_spec hm true true (fun _ => hPi1) (fun _ => hPi2)
        rw [hEqM] at hmF
        have hHL := mkCompPure hgT hXX mkOmegaObPure (mkChiPure hXF hXX hDiag hmF)
          (rawPair_isPure_iff.2 hgT hXF hXF htT huT)
        have hHR := mkCompPure hgT mkTopPure mkOmegaObPure mkTruePure (mkBangPure hgT)
        have ⟨hEqH, _⟩ := fastPureProofSpec_spec hhWf true true (fun _ => hHL) (fun _ => hHR)
        rw [hEqH] at hhF
        let _ := hEndsM; let _ := hEndsU
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro''
          (bool_and_intro'' hgT hXF) hmF) htT) huT) hhF
      · intro h
        have ⟨h1, hhT⟩ := bool_and_elim'' h
        have ⟨h2, huT⟩ := bool_and_elim'' h1
        have ⟨h3, htT⟩ := bool_and_elim'' h2
        have ⟨h4, hmT⟩ := bool_and_elim'' h3
        have ⟨hgT, hxT⟩ := bool_and_elim'' h4
        have hXX := rawProd_isPure_iff.2 hxT hxT
        have hDiag := rawDiag_isPure_iff.2 hxT
        have hPi1 := mkPi1Pure hxT hxT hXX hDiag hDiag
        have hPi2 := mkPi2Pure hxT hxT hXX hDiag hDiag
        have ⟨hEqM, _⟩ := fastPureProofSpec_spec hm true true (fun _ => hPi1) (fun _ => hPi2)
        have hHL := mkCompPure hgT hXX mkOmegaObPure (mkChiPure hxT hXX hDiag hmT)
          (rawPair_isPure_iff.2 hgT hxT hxT htT huT)
        have hHR := mkCompPure hgT mkTopPure mkOmegaObPure mkTruePure (mkBangPure hgT)
        have ⟨hEqH, _⟩ := fastPureProofSpec_spec hhWf true true (fun _ => hHL) (fun _ => hHR)
        have hTc : (if lhsP then true else fastPureMorSpec t) = true := by
          cases lhsP <;> first | rfl | (rw [hEqT]; exact htT)
        have hUc : (if rhsP then true else fastPureMorSpec u) = true := by
          cases rhsP <;> first | rfl | (rw [hEqU]; exact huT)
        rw [hEqX, hEqM, hEqH]
        let _ := hEqG
        exact bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hTc hUc) hxT) hmT) hhT
      · intro h
        have ⟨h1, _⟩ := bool_and_elim'' h
        have ⟨h2, huT⟩ := bool_and_elim'' h1
        have ⟨h3, htT⟩ := bool_and_elim'' h2
        have ⟨h4, _⟩ := bool_and_elim'' h3
        have ⟨hgT, hxT⟩ := bool_and_elim'' h4
        exact ⟨hgT, hxT, htT, huT⟩
    | .acNat _ _ _ _, _, _, _, _, .acNat _ _, _, _, _, _ =>
      ⟨rfl, fun h => Bool.noConfusion h⟩
end

private theorem eqOb?_isSome_eq {a b : RawOb} (h : (eqOb? a b).isSome = true) : a = b := by
  cases hE : eqOb? a b with
  | none => rw [hE] at h; cases h
  | some p => exact p.down

private theorem eqMor?_isSome_eq {a b : RawMor} (h : (eqMor? a b).isSome = true) : a = b := by
  cases hE : eqMor? a b with
  | none => rw [hE] at h; cases h
  | some p => exact p.down

private theorem eqProof?_isSome_eq {a b : RawProof} (h : (eqProof? a b).isSome = true) : a = b := by
  cases hE : eqProof? a b with
  | none => rw [hE] at h; cases h
  | some p => exact p.down

private theorem eqOb?_self_isSome (a : RawOb) : (eqOb? a a).isSome = true := by
  rw [eqOb?_self]; rfl

private theorem eqMor?_self_isSome (a : RawMor) : (eqMor? a a).isSome = true := by
  rw [eqMor?_self]; rfl

private theorem eqProof?_self_isSome (a : RawProof) : (eqProof? a a).isSome = true := by
  rw [eqProof?_self]; rfl

private def ptrEqObBool (a b : RawOb) : Bool :=
  withPtrEq a b (fun () => (eqOb? a b).isSome) (fun h => by subst h; exact eqOb?_self_isSome a)

private def ptrEqMorBool (a b : RawMor) : Bool :=
  withPtrEq a b (fun () => (eqMor? a b).isSome) (fun h => by subst h; exact eqMor?_self_isSome a)

private def ptrEqProofBool (a b : RawProof) : Bool :=
  withPtrEq a b (fun () => (eqProof? a b).isSome) (fun h => by subst h; exact eqProof?_self_isSome a)

private def mkPureBucketsPow2 {α : Type} : Nat → Array (List α)
  | 0 => #[[]]
  | k + 1 =>
    let half := mkPureBucketsPow2 k
    half ++ half

private def pureArrGetD {α : Type} (a : Array α) (i : Nat) (d : α) : α :=
  if _ : i < a.size then a[i] else d

private def pureArrSetSafe {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if _ : i < a.size then a.set i v else a

private def eqBoolP : (a b : Bool) → Option (PLift (a = b))
  | true, true => some ⟨rfl⟩
  | false, false => some ⟨rfl⟩
  | true, false => none
  | false, true => none

private structure VisObEntry : Type where
  addr : USize
  ob   : RawOb
  h    : fastPureObSpec ob = true

private structure VisMorEntry : Type where
  addr : USize
  mor  : RawMor
  h    : fastPureMorSpec mor = true

private structure VisPrfEntry : Type where
  addr : USize
  lhsP : Bool
  rhsP : Bool
  prf  : RawProof
  h    : fastPureProofSpec lhsP rhsP prf = true

private structure VisPureCache : Type where
  obBuckets  : Array (List VisObEntry)
  morBuckets : Array (List VisMorEntry)
  prfBuckets : Array (List VisPrfEntry)

private def emptyVisPureCache : VisPureCache :=
  { obBuckets  := #[]
    morBuckets := #[]
    prfBuckets := #[] }

private def lookupVisOb (u : USize) (x : RawOb) :
    List VisObEntry → Option (PLift (fastPureObSpec x = true))
  | [] => none
  | e :: rest =>
    if e.addr == u then
      match hEq : ptrEqObBool x e.ob with
      | true => some ⟨(eqOb?_isSome_eq hEq) ▸ e.h⟩
      | false => lookupVisOb u x rest
    else lookupVisOb u x rest

private def lookupVisMor (u : USize) (m : RawMor) :
    List VisMorEntry → Option (PLift (fastPureMorSpec m = true))
  | [] => none
  | e :: rest =>
    if e.addr == u then
      match hEq : ptrEqMorBool m e.mor with
      | true => some ⟨(eqMor?_isSome_eq hEq) ▸ e.h⟩
      | false => lookupVisMor u m rest
    else lookupVisMor u m rest

private theorem visPrfHit {e : VisPrfEntry} {l r : Bool} {p : RawProof}
    (hl : e.lhsP = l) (hr : e.rhsP = r) (hp : p = e.prf) :
    fastPureProofSpec l r p = true := by
  cases hl; cases hr; cases hp; exact e.h

private def lookupVisPrf (u : USize) (l r : Bool) (p : RawProof) :
    List VisPrfEntry → Option (PLift (fastPureProofSpec l r p = true))
  | [] => none
  | e :: rest =>
    if e.addr == u then
      match eqBoolP e.lhsP l with
      | none => lookupVisPrf u l r p rest
      | some ⟨hl⟩ =>
        match eqBoolP e.rhsP r with
        | none => lookupVisPrf u l r p rest
        | some ⟨hr⟩ =>
          match hEq : ptrEqProofBool p e.prf with
          | true => some ⟨visPrfHit hl hr (eqProof?_isSome_eq hEq)⟩
          | false => lookupVisPrf u l r p rest
    else lookupVisPrf u l r p rest

private def insertVisOb (c : VisPureCache) (u : USize) (x : RawOb)
    (h : fastPureObSpec x = true) : VisPureCache :=
  let buckets := if c.obBuckets.size == 0 then mkPureBucketsPow2 10 else c.obBuckets
  let bSize := if buckets.size == 0 then 1 else buckets.size
  let bIdx := u.toNat % bSize
  { c with obBuckets := pureArrSetSafe buckets bIdx (⟨u, x, h⟩ :: pureArrGetD buckets bIdx []) }

private def insertVisMor (c : VisPureCache) (u : USize) (m : RawMor)
    (h : fastPureMorSpec m = true) : VisPureCache :=
  let buckets := if c.morBuckets.size == 0 then mkPureBucketsPow2 14 else c.morBuckets
  let bSize := if buckets.size == 0 then 1 else buckets.size
  let bIdx := u.toNat % bSize
  { c with morBuckets := pureArrSetSafe buckets bIdx (⟨u, m, h⟩ :: pureArrGetD buckets bIdx []) }

private def insertVisPrf (c : VisPureCache) (u : USize) (l r : Bool) (p : RawProof)
    (h : fastPureProofSpec l r p = true) : VisPureCache :=
  let buckets := if c.prfBuckets.size == 0 then mkPureBucketsPow2 14 else c.prfBuckets
  let bSize := if buckets.size == 0 then 1 else buckets.size
  let tag := u.toNat * 4 + (if l then 2 else 0) + (if r then 1 else 0)
  let bIdx := tag % bSize
  { c with prfBuckets := pureArrSetSafe buckets bIdx (⟨u, l, r, p, h⟩ :: pureArrGetD buckets bIdx []) }

private inductive PureWork : Type where
  | ob      : RawOb → PureWork
  | mor     : RawMor → PureWork
  | prf     : Bool → Bool → RawProof → PureWork
  | markOb  : USize → RawOb → PureWork
  | markMor : USize → RawMor → PureWork
  | markPrf : USize → Bool → Bool → RawProof → PureWork

private def workSpec : List PureWork → Bool
  | [] => true
  | .ob x :: rest => fastPureObSpec x && workSpec rest
  | .mor m :: rest => fastPureMorSpec m && workSpec rest
  | .prf l r p :: rest => fastPureProofSpec l r p && workSpec rest
  | .markOb _ _ :: rest => workSpec rest
  | .markMor _ _ :: rest => workSpec rest
  | .markPrf _ _ _ _ :: rest => workSpec rest

private def MarksValid : List PureWork → Prop
  | [] => True
  | .ob x :: rest => fastPureObSpec x = true → MarksValid rest
  | .mor m :: rest => fastPureMorSpec m = true → MarksValid rest
  | .prf l r p :: rest => fastPureProofSpec l r p = true → MarksValid rest
  | .markOb _ x :: rest => fastPureObSpec x = true ∧ MarksValid rest
  | .markMor _ m :: rest => fastPureMorSpec m = true ∧ MarksValid rest
  | .markPrf _ l r p :: rest => fastPureProofSpec l r p = true ∧ MarksValid rest

private theorem pureSubUnique {R : Bool → Prop} (hU : ∀ a b, R a → R b → a = b)
    (x y : { r : Bool // R r }) : x = y :=
  match x, y with
  | ⟨a, ha⟩, ⟨b, hb⟩ => by have h := hU a b ha hb; cases h; rfl

private theorem bool_and_assoc_eq (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_true_right (b : Bool) : (b && true) = b := by
  cases b <;> rfl

private theorem ite_false_eq {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

private def pushIfMor (cond : Bool) (m : RawMor) (rest : List PureWork) : List PureWork :=
  match cond with | true => rest | false => .mor m :: rest

private theorem pushIfMor_spec (cond : Bool) (m : RawMor) (rest : List PureWork) :
    workSpec (pushIfMor cond m rest) = ((if cond then true else fastPureMorSpec m) && workSpec rest) := by
  cases cond <;> rfl

private theorem pushIfMor_marks {cond : Bool} {m : RawMor} {rest : List PureWork}
    (h : (if cond then true else fastPureMorSpec m) = true → MarksValid rest) :
    MarksValid (pushIfMor cond m rest) := by
  cases cond with | true => exact h rfl | false => exact h

private def pushIfMor2 (cond : Bool) (m1 m2 : RawMor) (rest : List PureWork) : List PureWork :=
  match cond with | true => rest | false => .mor m1 :: .mor m2 :: rest

private theorem pushIfMor2_spec (cond : Bool) (m1 m2 : RawMor) (rest : List PureWork) :
    workSpec (pushIfMor2 cond m1 m2 rest) =
      ((if cond then true else fastPureMorSpec m1 && fastPureMorSpec m2) && workSpec rest) := by
  cases cond with
  | true => rfl
  | false => exact (bool_and_assoc_eq (fastPureMorSpec m1) (fastPureMorSpec m2) (workSpec rest)).symm

private theorem pushIfMor2_marks {cond : Bool} {m1 m2 : RawMor} {rest : List PureWork}
    (h : (if cond then true else fastPureMorSpec m1 && fastPureMorSpec m2) = true → MarksValid rest) :
    MarksValid (pushIfMor2 cond m1 m2 rest) := by
  cases cond with
  | true => exact h rfl
  | false => exact fun h1 h2 => h (bool_and_intro'' h1 h2)

private def stepOb (xOrig x : RawOb) (hEq : xOrig = x) (u : USize) (rest : List PureWork) :
    { ws : List PureWork // workSpec ws = workSpec (.ob x :: rest) ∧ (MarksValid (.ob x :: rest) → MarksValid ws) } :=
  match x, hEq with
  | .top, _ => ⟨rest, rfl, fun hM => hM rfl⟩
  | .nat, _ => ⟨rest, rfl, fun hM => hM rfl⟩
  | .omega, _ => ⟨rest, rfl, fun hM => hM rfl⟩
  | .exp Y X, hEq =>
    ⟨.ob Y :: .ob X :: .markOb u xOrig :: rest,
      (bool_and_assoc_eq (fastPureObSpec Y) (fastPureObSpec X) (workSpec rest)).symm,
      fun hM hY hX => ⟨hEq.symm ▸ bool_and_intro'' hY hX, hM (bool_and_intro'' hY hX)⟩⟩
  | .fib _ _ _ f g, hEq =>
    ⟨.mor f :: .mor g :: .markOb u xOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec f) (fastPureMorSpec g) (workSpec rest)).symm,
      fun hM hf hg => ⟨hEq.symm ▸ bool_and_intro'' hf hg, hM (bool_and_intro'' hf hg)⟩⟩

private def stepMor (mOrig m : RawMor) (hEq : mOrig = m) (u : USize) (rest : List PureWork) :
    { ws : List PureWork // workSpec ws = workSpec (.mor m :: rest) ∧ (MarksValid (.mor m :: rest) → MarksValid ws) } :=
  match m, hEq with
  | .zero, _ => ⟨rest, rfl, fun hM => hM rfl⟩
  | .suc, _ => ⟨rest, rfl, fun hM => hM rfl⟩
  | .true, _ => ⟨rest, rfl, fun hM => hM rfl⟩
  | .id X, hEq =>
    ⟨.ob X :: .markMor u mOrig :: rest, rfl, fun hM hx => ⟨hEq.symm ▸ hx, hM hx⟩⟩
  | .bang X, hEq =>
    ⟨.ob X :: .markMor u mOrig :: rest, rfl, fun hM hx => ⟨hEq.symm ▸ hx, hM hx⟩⟩
  | .comp _ _ _ f g, hEq =>
    ⟨.mor f :: .mor g :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec f) (fastPureMorSpec g) (workSpec rest)).symm,
      fun hM hf hg => ⟨hEq.symm ▸ bool_and_intro'' hf hg, hM (bool_and_intro'' hf hg)⟩⟩
  | .pi1 _ _ _ f g, hEq =>
    ⟨.mor f :: .mor g :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec f) (fastPureMorSpec g) (workSpec rest)).symm,
      fun hM hf hg => ⟨hEq.symm ▸ bool_and_intro'' hf hg, hM (bool_and_intro'' hf hg)⟩⟩
  | .pi2 _ _ _ f g, hEq =>
    ⟨.mor f :: .mor g :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec f) (fastPureMorSpec g) (workSpec rest)).symm,
      fun hM hf hg => ⟨hEq.symm ▸ bool_and_intro'' hf hg, hM (bool_and_intro'' hf hg)⟩⟩
  | .fib _ _ _ _ f g u' v p, hEq =>
    ⟨.mor f :: .mor g :: .mor u' :: .mor v :: .prf true true p :: .markMor u mOrig :: rest,
      by dsimp only [workSpec, fastPureMorSpec]; repeat rw [bool_and_assoc_eq],
      fun hM hf hg hu hv hp =>
        have hA := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hf hg) hu) hv) hp
        ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .eval X Y, hEq =>
    ⟨.ob X :: .ob Y :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureObSpec X) (fastPureObSpec Y) (workSpec rest)).symm,
      fun hM hx hy => ⟨hEq.symm ▸ bool_and_intro'' hx hy, hM (bool_and_intro'' hx hy)⟩⟩
  | .curry _ _ _ f, hEq =>
    ⟨.mor f :: .markMor u mOrig :: rest, rfl, fun hM hf => ⟨hEq.symm ▸ hf, hM hf⟩⟩
  | .natRec _ z s, hEq =>
    ⟨.mor z :: .mor s :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec z) (fastPureMorSpec s) (workSpec rest)).symm,
      fun hM hz hs => ⟨hEq.symm ▸ bool_and_intro'' hz hs, hM (bool_and_intro'' hz hs)⟩⟩
  | .chi _ _ f mo, hEq =>
    ⟨.mor f :: .prf true true mo :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec f) (fastPureProofSpec true true mo) (workSpec rest)).symm,
      fun hM hf hm => ⟨hEq.symm ▸ bool_and_intro'' hf hm, hM (bool_and_intro'' hf hm)⟩⟩
  | .omega _ _ f mo, hEq =>
    ⟨.mor f :: .prf true true mo :: .markMor u mOrig :: rest,
      (bool_and_assoc_eq (fastPureMorSpec f) (fastPureProofSpec true true mo) (workSpec rest)).symm,
      fun hM hf hm => ⟨hEq.symm ▸ bool_and_intro'' hf hm, hM (bool_and_intro'' hf hm)⟩⟩
  | .im _ _ p, hEq =>
    ⟨.mor p :: .markMor u mOrig :: rest, rfl, fun hM hp => ⟨hEq.symm ▸ hp, hM hp⟩⟩
  | .imDescParam P _ _ _ p f hResp, hEq =>
    ⟨.ob P :: .mor p :: .mor f :: .prf true true hResp :: .markMor u mOrig :: rest,
      by dsimp only [workSpec, fastPureMorSpec]; repeat rw [bool_and_assoc_eq],
      fun hM hP hp hf hr =>
        have hA := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hP hp) hf) hr
        ⟨hEq.symm ▸ hA, hM hA⟩⟩

private def stepPrf (l r : Bool) (prOrig pr : RawProof) (hEq : prOrig = pr) (u : USize) (rest : List PureWork) :
    Sum (PLift (fastPureProofSpec l r pr = false))
        { ws : List PureWork // workSpec ws = workSpec (.prf l r pr :: rest) ∧ (MarksValid (.prf l r pr :: rest) → MarksValid ws) } :=
  match pr, hEq with
  | .acNat _ _ _ _, _ => .inl ⟨rfl⟩
  | .refl _ _ f, hEq =>
    .inr ⟨pushIfMor (l || r) f (.markPrf u l r prOrig :: rest),
      by rw [pushIfMor_spec]; rfl,
      fun hM => pushIfMor_marks fun hf => ⟨hEq.symm ▸ hf, hM hf⟩⟩
  | .sym _ _ _ _ p, hEq =>
    .inr ⟨.prf r l p :: .markPrf u l r prOrig :: rest, rfl,
      fun hM hp => ⟨hEq.symm ▸ hp, hM hp⟩⟩
  | .trans _ _ _ _ _ p q, hEq =>
    .inr ⟨.prf l false p :: .prf true r q :: .markPrf u l r prOrig :: rest,
      (bool_and_assoc_eq _ _ _).symm,
      fun hM hp hq => ⟨hEq.symm ▸ bool_and_intro'' hp hq, hM (bool_and_intro'' hp hq)⟩⟩
  | .cong _ _ _ _ _ _ _ p q, hEq =>
    .inr ⟨.prf l r p :: .prf l r q :: .markPrf u l r prOrig :: rest,
      (bool_and_assoc_eq _ _ _).symm,
      fun hM hp hq => ⟨hEq.symm ▸ bool_and_intro'' hp hq, hM (bool_and_intro'' hp hq)⟩⟩
  | .ass _ _ _ _ f g h, hEq =>
    match hLR : (l || r) with
    | true => .inr ⟨rest, by dsimp only [workSpec, fastPureProofSpec]; rw [hLR]; rfl,
        fun hM => hM (by dsimp only [fastPureProofSpec]; rw [hLR]; rfl)⟩
    | false => .inr ⟨.mor f :: .mor g :: .mor h :: .markPrf u l r prOrig :: rest,
        by dsimp only [workSpec, fastPureProofSpec]; rw [hLR, ite_false_eq]; repeat rw [bool_and_assoc_eq],
        fun hM hf hg hh =>
          have hA : fastPureProofSpec l r (.ass _ _ _ _ f g h) = true := by
            dsimp only [fastPureProofSpec]; rw [hLR]; exact bool_and_intro'' (bool_and_intro'' hf hg) hh
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .leftId _ _ f, hEq =>
    .inr ⟨pushIfMor (l || r) f (.markPrf u l r prOrig :: rest),
      by rw [pushIfMor_spec]; rfl,
      fun hM => pushIfMor_marks fun hf => ⟨hEq.symm ▸ hf, hM hf⟩⟩
  | .rightId _ _ f, hEq =>
    .inr ⟨pushIfMor (l || r) f (.markPrf u l r prOrig :: rest),
      by rw [pushIfMor_spec]; rfl,
      fun hM => pushIfMor_marks fun hf => ⟨hEq.symm ▸ hf, hM hf⟩⟩
  | .term _ f g, hEq =>
    .inr ⟨pushIfMor l f (pushIfMor r g (.markPrf u l r prOrig :: rest)),
      by rw [pushIfMor_spec, pushIfMor_spec]; exact (bool_and_assoc_eq _ _ _).symm,
      fun hM => pushIfMor_marks fun hf => pushIfMor_marks fun hg =>
        ⟨hEq.symm ▸ bool_and_intro'' hf hg, hM (bool_and_intro'' hf hg)⟩⟩
  | .pi1Pi2 _ _ _ f g, hEq =>
    .inr ⟨pushIfMor2 (l || r) f g (.markPrf u l r prOrig :: rest),
      by rw [pushIfMor2_spec]; rfl,
      fun hM => pushIfMor2_marks fun hfg => ⟨hEq.symm ▸ hfg, hM hfg⟩⟩
  | .fib1 _ _ _ _ f g u' v p, hEq =>
    match l with
    | true => .inr ⟨rest, rfl, fun hM => hM rfl⟩
    | false => .inr ⟨.mor f :: .mor g :: pushIfMor r u' (.mor v :: .prf true true p :: .markPrf u false r prOrig :: rest),
        by dsimp only [workSpec, fastPureProofSpec]; rw [pushIfMor_spec, ite_false_eq]; dsimp only [workSpec]; repeat rw [bool_and_assoc_eq],
        fun hM hf hg => pushIfMor_marks fun hu hv hp =>
          have hA : fastPureProofSpec false r (.fib1 _ _ _ _ f g u' v p) = true :=
            bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hf hg) hu) hv) hp
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .fib2 _ _ _ _ f g u' v p, hEq =>
    match l with
    | true => .inr ⟨rest, rfl, fun hM => hM rfl⟩
    | false => .inr ⟨.mor f :: .mor g :: .mor u' :: pushIfMor r v (.prf true true p :: .markPrf u false r prOrig :: rest),
        by dsimp only [workSpec, fastPureProofSpec]; rw [pushIfMor_spec, ite_false_eq]; dsimp only [workSpec]; repeat rw [bool_and_assoc_eq],
        fun hM hf hg hu => pushIfMor_marks fun hv hp =>
          have hA : fastPureProofSpec false r (.fib2 _ _ _ _ f g u' v p) = true :=
            bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hf hg) hu) hv) hp
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .fibUnique _ _ _ _ _ _ _ _ p1 p2, hEq =>
    .inr ⟨.prf l r p1 :: .prf l r p2 :: .markPrf u l r prOrig :: rest,
      (bool_and_assoc_eq _ _ _).symm,
      fun hM h1 h2 => ⟨hEq.symm ▸ bool_and_intro'' h1 h2, hM (bool_and_intro'' h1 h2)⟩⟩
  | .curryEval _ _ _ f q, hEq =>
    match l with
    | true => .inr ⟨rest, rfl, fun hM => hM rfl⟩
    | false => .inr ⟨pushIfMor r f (.prf true true q :: .markPrf u false r prOrig :: rest),
        by rw [pushIfMor_spec]; dsimp only [workSpec, fastPureProofSpec]; rw [ite_false_eq]; exact (bool_and_assoc_eq _ _ _).symm,
        fun hM => pushIfMor_marks fun hf hq =>
          have hA : fastPureProofSpec false r (.curryEval _ _ _ f q) = true := bool_and_intro'' hf hq
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .curryUnique _ _ _ f g q p, hEq =>
    .inr ⟨pushIfMor l g (pushIfMor r f (.prf true true q :: .prf true true p :: .markPrf u l r prOrig :: rest)),
      by rw [pushIfMor_spec, pushIfMor_spec]; dsimp only [workSpec, fastPureProofSpec]; repeat rw [bool_and_assoc_eq],
      fun hM => pushIfMor_marks fun hg => pushIfMor_marks fun hf hq hp =>
        have hA := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hg hf) hq) hp
        ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .recZ _ z s, hEq =>
    match l with
    | true => .inr ⟨rest, rfl, fun hM => hM rfl⟩
    | false => .inr ⟨pushIfMor r z (.mor s :: .markPrf u false r prOrig :: rest),
        by rw [pushIfMor_spec]; dsimp only [workSpec, fastPureProofSpec]; rw [ite_false_eq]; exact (bool_and_assoc_eq _ _ _).symm,
        fun hM => pushIfMor_marks fun hz hs =>
          have hA : fastPureProofSpec false r (.recZ _ z s) = true := bool_and_intro'' hz hs
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .recS _ z s, hEq =>
    .inr ⟨pushIfMor2 (l || r) z s (.markPrf u l r prOrig :: rest),
      by rw [pushIfMor2_spec]; rfl,
      fun hM => pushIfMor2_marks fun hzs => ⟨hEq.symm ▸ hzs, hM hzs⟩⟩
  | .recUnique _ z s f pz ps, hEq =>
    .inr ⟨pushIfMor l f (pushIfMor2 r z s (.prf true true pz :: .prf true true ps :: .markPrf u l r prOrig :: rest)),
      by rw [pushIfMor_spec, pushIfMor2_spec]; dsimp only [workSpec, fastPureProofSpec]; repeat rw [bool_and_assoc_eq],
      fun hM => pushIfMor_marks fun hf => pushIfMor2_marks fun hzs hpz hps =>
        have hA := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hf hzs) hpz) hps
        ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .chiComm _ _ f mo, hEq =>
    match l with
    | true => .inr ⟨rest, rfl, fun hM => hM rfl⟩
    | false => .inr ⟨.mor f :: .prf true true mo :: .markPrf u false r prOrig :: rest,
        (bool_and_assoc_eq _ _ _).symm,
        fun hM hf hm => ⟨hEq.symm ▸ bool_and_intro'' hf hm, hM (bool_and_intro'' hf hm)⟩⟩
  | .omegaFactor _ _ f mo, hEq =>
    match hLR : (l || r) with
    | true => .inr ⟨rest, by dsimp only [workSpec, fastPureProofSpec]; rw [hLR]; rfl,
        fun hM => hM (by dsimp only [fastPureProofSpec]; rw [hLR]; rfl)⟩
    | false => .inr ⟨.mor f :: .prf true true mo :: .markPrf u l r prOrig :: rest,
        by dsimp only [workSpec, fastPureProofSpec]; rw [hLR, ite_false_eq]; exact (bool_and_assoc_eq _ _ _).symm,
        fun hM hf hm =>
          have hA : fastPureProofSpec l r (.omegaFactor _ _ f mo) = true := by
            dsimp only [fastPureProofSpec]; rw [hLR]; exact bool_and_intro'' hf hm
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .chiUnique _ f g u' v p1 p2, hEq =>
    .inr ⟨pushIfMor l f (pushIfMor r g (.mor u' :: .mor v :: .prf true true p1 :: .prf true true p2 :: .markPrf u l r prOrig :: rest)),
      by rw [pushIfMor_spec, pushIfMor_spec]; dsimp only [workSpec, fastPureProofSpec]; repeat rw [bool_and_assoc_eq],
      fun hM => pushIfMor_marks fun hf => pushIfMor_marks fun hg hu hv h1 h2 =>
        have hA := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hf hg) hu) hv) h1) h2
        ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .imIntro _ _ p, hEq =>
    .inr ⟨pushIfMor l p (.markPrf u l r prOrig :: rest),
      by rw [pushIfMor_spec]; rfl,
      fun hM => pushIfMor_marks fun hp => ⟨hEq.symm ▸ hp, hM hp⟩⟩
  | .imElim _ _ p psi h, hEq =>
    .inr ⟨pushIfMor2 l p psi (.prf true true h :: .markPrf u l r prOrig :: rest),
      by rw [pushIfMor2_spec]; dsimp only [workSpec, fastPureProofSpec]; exact (bool_and_assoc_eq _ _ _).symm,
      fun hM => pushIfMor2_marks fun hpp hh =>
        ⟨hEq.symm ▸ bool_and_intro'' hpp hh, hM (bool_and_intro'' hpp hh)⟩⟩
  | .imElimParam P _ _ p rho h, hEq =>
    match l with
    | true => .inr ⟨.prf true true h :: .markPrf u true r prOrig :: rest, rfl,
        fun hM hh => ⟨hEq.symm ▸ hh, hM hh⟩⟩
    | false => .inr ⟨.ob P :: .mor p :: .mor rho :: .prf true true h :: .markPrf u false r prOrig :: rest,
        by dsimp only [workSpec, fastPureProofSpec]; rw [ite_false_eq]; repeat rw [bool_and_assoc_eq],
        fun hM hP hp hrho hh =>
          have hA : fastPureProofSpec false r (.imElimParam P _ _ p rho h) = true :=
            bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hP hp) hrho) hh
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .imDescParamBeta P _ _ _ p f hResp, hEq =>
    match l with
    | true => .inr ⟨rest, rfl, fun hM => hM rfl⟩
    | false => .inr ⟨.ob P :: .mor p :: pushIfMor r f (.prf true true hResp :: .markPrf u false r prOrig :: rest),
        by dsimp only [workSpec, fastPureProofSpec]; rw [pushIfMor_spec, ite_false_eq]; dsimp only [workSpec]; repeat rw [bool_and_assoc_eq],
        fun hM hP hp => pushIfMor_marks fun hf hr =>
          have hA : fastPureProofSpec false r (.imDescParamBeta P _ _ _ p f hResp) = true :=
            bool_and_intro'' (bool_and_intro'' (bool_and_intro'' hP hp) hf) hr
          ⟨hEq.symm ▸ hA, hM hA⟩⟩
  | .diagElim _ X mo t u' h, hEq =>
    .inr ⟨pushIfMor l t (pushIfMor r u' (.ob X :: .prf true true mo :: .prf true true h :: .markPrf u l r prOrig :: rest)),
      by rw [pushIfMor_spec, pushIfMor_spec]; dsimp only [workSpec, fastPureProofSpec]; repeat rw [bool_and_assoc_eq],
      fun hM => pushIfMor_marks fun ht => pushIfMor_marks fun hu hX hmo hh =>
        have hA := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' ht hu) hX) hmo) hh
        ⟨hEq.symm ▸ hA, hM hA⟩⟩

private def pureLoop {R : Bool → Prop} (hU : ∀ a b, R a → R b → a = b) :
    Nat → VisPureCache → (ws : List PureWork) → R (workSpec ws) → MarksValid ws → { b : Bool // R b }
  | 0, _, ws, hR, _ => ⟨workSpec ws, hR⟩
  | _ + 1, _, [], hR, _ => ⟨true, hR⟩
  | fuel + 1, c, .markOb u x :: rest, hR, hM =>
    pureLoop hU fuel (insertVisOb c u x hM.1) rest hR hM.2
  | fuel + 1, c, .markMor u m :: rest, hR, hM =>
    pureLoop hU fuel (insertVisMor c u m hM.1) rest hR hM.2
  | fuel + 1, c, .markPrf u l r p :: rest, hR, hM =>
    pureLoop hU fuel (insertVisPrf c u l r p hM.1) rest hR hM.2
  | fuel + 1, c, .ob x :: rest, hR, hM =>
    withPtrAddr x (fun u =>
      let bSize := if c.obBuckets.size == 0 then 1 else c.obBuckets.size
      match lookupVisOb u x (pureArrGetD c.obBuckets (u.toNat % bSize) []) with
      | some ⟨hTrue⟩ =>
        pureLoop hU fuel c rest (by dsimp only [workSpec] at hR; rw [hTrue] at hR; exact hR) (hM hTrue)
      | none =>
        let ⟨ws', hEq, hM'⟩ := stepOb x x rfl u rest
        pureLoop hU fuel c ws' (hEq.symm ▸ hR) (hM' hM))
      (fun _ _ => pureSubUnique hU _ _)
  | fuel + 1, c, .mor m :: rest, hR, hM =>
    withPtrAddr m (fun u =>
      let bSize := if c.morBuckets.size == 0 then 1 else c.morBuckets.size
      match lookupVisMor u m (pureArrGetD c.morBuckets (u.toNat % bSize) []) with
      | some ⟨hTrue⟩ =>
        pureLoop hU fuel c rest (by dsimp only [workSpec] at hR; rw [hTrue] at hR; exact hR) (hM hTrue)
      | none =>
        let ⟨ws', hEq, hM'⟩ := stepMor m m rfl u rest
        pureLoop hU fuel c ws' (hEq.symm ▸ hR) (hM' hM))
      (fun _ _ => pureSubUnique hU _ _)
  | fuel + 1, c, .prf l r pr :: rest, hR, hM =>
    withPtrAddr pr (fun u =>
      let bSize := if c.prfBuckets.size == 0 then 1 else c.prfBuckets.size
      let tag := u.toNat * 4 + (if l then 2 else 0) + (if r then 1 else 0)
      match lookupVisPrf u l r pr (pureArrGetD c.prfBuckets (tag % bSize) []) with
      | some ⟨hTrue⟩ =>
        pureLoop hU fuel c rest (by dsimp only [workSpec] at hR; rw [hTrue] at hR; exact hR) (hM hTrue)
      | none =>
        match stepPrf l r pr pr rfl u rest with
        | .inl ⟨hFalse⟩ =>
          ⟨false, by dsimp only [workSpec] at hR; rw [hFalse] at hR; exact hR⟩
        | .inr ⟨ws', hEq, hM'⟩ =>
          pureLoop hU fuel c ws' (hEq.symm ▸ hR) (hM' hM))
      (fun _ _ => pureSubUnique hU _ _)

private def pureVal {R : Bool → Prop} (s : { b : Bool // R b }) : Bool := s.1

private theorem pureProp {R : Bool → Prop} (s : { b : Bool // R b }) : R (pureVal s) := s.2

-- The logical zero-address branch selects the structural specification (`fastPure*Spec`)
-- without constructing cache buckets during kernel reduction, while heap-allocated
-- runtime nodes (`u ≠ 0`) execute the pointer-cached worklist (`pureLoop`).
private def runPureOb (fuel : Nat) (c : VisPureCache) (x : RawOb) :
    { b : Bool // b = fastPureObSpec x } :=
  withPtrAddr x (fun u =>
    if u == 0 then
      ⟨fastPureObSpec x, rfl⟩
    else
      pureLoop (R := fun b => b = fastPureObSpec x) (fun _ _ ha hb => ha.trans hb.symm)
        fuel c [.ob x] (bool_and_true_right (fastPureObSpec x)) (fun _ => trivial))
    (fun _ _ => pureSubUnique (fun _ _ ha hb => ha.trans hb.symm) _ _)

private def runPureMor (fuel : Nat) (c : VisPureCache) (m : RawMor) :
    { b : Bool // b = fastPureMorSpec m } :=
  withPtrAddr m (fun u =>
    if u == 0 then
      ⟨fastPureMorSpec m, rfl⟩
    else
      pureLoop (R := fun b => b = fastPureMorSpec m) (fun _ _ ha hb => ha.trans hb.symm)
        fuel c [.mor m] (bool_and_true_right (fastPureMorSpec m)) (fun _ => trivial))
    (fun _ _ => pureSubUnique (fun _ _ ha hb => ha.trans hb.symm) _ _)

private def runPureProof (fuel : Nat) (c : VisPureCache) (lhsP rhsP : Bool) (p : RawProof) :
    { b : Bool // b = fastPureProofSpec lhsP rhsP p } :=
  withPtrAddr p (fun u =>
    if u == 0 then
      ⟨fastPureProofSpec lhsP rhsP p, rfl⟩
    else
      pureLoop (R := fun b => b = fastPureProofSpec lhsP rhsP p) (fun _ _ ha hb => ha.trans hb.symm)
        fuel c [.prf lhsP rhsP p] (bool_and_true_right (fastPureProofSpec lhsP rhsP p)) (fun _ => trivial))
    (fun _ _ => pureSubUnique (fun _ _ ha hb => ha.trans hb.symm) _ _)

/-- Endpoint-propagating purity checker for `RawOb` using a tail-recursive explicit worklist
    (`100_000_000`-step budget, falling back to `fastPureObSpec` on exhaustion) paired with safe
    zero-axiom `withPtrAddr` + `withPtrEq` fixed-bucket pointer caching (`1,024` object buckets). -/
def fastPureOb (x : RawOb) : Bool :=
  pureVal (runPureOb 100000000 emptyVisPureCache x)

/-- Endpoint-propagating purity checker for `RawMor` using a tail-recursive explicit worklist
    (`100_000_000`-step budget, falling back to `fastPureMorSpec` on exhaustion) paired with safe
    zero-axiom `withPtrAddr` + `withPtrEq` fixed-bucket pointer caching (`1,024` / `16,384` buckets). -/
def fastPureMor (m : RawMor) : Bool :=
  pureVal (runPureMor 100000000 emptyVisPureCache m)

/-- Endpoint-propagating purity checker for `RawProof` parameterized by caller-verified endpoint
    purity flags `lhsP` and `rhsP` (`lhsP = true → f.isPure = true` and
    `rhsP = true → g.isPure = true`), backed by a `100_000_000`-step tail-recursive worklist
    (falling back to `fastPureProofSpec` on exhaustion) with fixed-bucket `withPtrAddr` +
    `withPtrEq` pointer caching (`1,024` / `16,384` buckets). Pass `false false` unless endpoint
    purity is already established. -/
def fastPureProof (lhsP rhsP : Bool) (p : RawProof) : Bool :=
  pureVal (runPureProof 100000000 emptyVisPureCache lhsP rhsP p)

private theorem fastPureOb_eq_spec (x : RawOb) : fastPureOb x = fastPureObSpec x :=
  pureProp (runPureOb 100000000 emptyVisPureCache x)

private theorem fastPureMor_eq_spec (m : RawMor) : fastPureMor m = fastPureMorSpec m :=
  pureProp (runPureMor 100000000 emptyVisPureCache m)

private theorem fastPureProof_eq_spec (lhsP rhsP : Bool) (p : RawProof) :
    fastPureProof lhsP rhsP p = fastPureProofSpec lhsP rhsP p :=
  pureProp (runPureProof 100000000 emptyVisPureCache lhsP rhsP p)

theorem fastPureOb_spec {X : RawOb} (hX : WfOb X) : fastPureOb X = X.isPure :=
  (fastPureOb_eq_spec X).trans (fastPureObSpec_spec hX)

theorem fastPureMor_spec {f : RawMor} {X Y : RawOb} (hf : WfMor f X Y) :
    fastPureMor f = f.isPure ∧ (f.isPure = true → X.isPure = true ∧ Y.isPure = true) := by
  rw [fastPureMor_eq_spec]
  exact fastPureMorSpec_spec hf

theorem fastPureProof_spec {p : RawProof} {X Y : RawOb} {f g : RawMor}
    (hp : WfProof p X Y f g) (lhsP rhsP : Bool)
    (hL : lhsP = true → f.isPure = true) (hR : rhsP = true → g.isPure = true) :
    fastPureProof lhsP rhsP p = p.isPure ∧
      (p.isPure = true → X.isPure = true ∧ Y.isPure = true ∧ f.isPure = true ∧ g.isPure = true) := by
  rw [fastPureProof_eq_spec]
  exact fastPureProofSpec_spec hp lhsP rhsP hL hR

theorem fastPureMor_eq_isPure {f : RawMor} {X Y : RawOb} (wf : WfMor f X Y) :
    fastPureMor f = f.isPure :=
  (fastPureMor_spec wf).1

def checkPureMorFastAux {X Y : RawOb} (f : RawMor) (hf : WfMor f X Y) :
    (b : Bool) → fastPureMor f = b → Option (PLift (f.isPure = true))
  | true, h => some ⟨(fastPureMor_eq_isPure hf).symm.trans h⟩
  | false, _ => none

def checkPureMorFast {X Y : RawOb} (f : RawMor) (hf : WfMor f X Y) :
    Option (PLift (f.isPure = true)) :=
  checkPureMorFastAux f hf (fastPureMor f) rfl

private theorem checkPureMorFastAux_true {X Y : RawOb} (f : RawMor) (hf : WfMor f X Y)
    (h : f.isPure = true) :
    (b : Bool) → (heq : fastPureMor f = b) → checkPureMorFastAux f hf b heq = some ⟨h⟩
  | true, _ => rfl
  | false, heq =>
    have hF : f.isPure = false := (fastPureMor_eq_isPure hf).symm.trans heq
    Bool.noConfusion (h.symm.trans hF)

private theorem checkPureMorFastAux_false {X Y : RawOb} (f : RawMor) (hf : WfMor f X Y)
    (h : f.isPure = false) :
    (b : Bool) → (heq : fastPureMor f = b) → checkPureMorFastAux f hf b heq = none
  | false, _ => rfl
  | true, heq =>
    have hT : f.isPure = true := (fastPureMor_eq_isPure hf).symm.trans heq
    Bool.noConfusion (hT.symm.trans h)

theorem checkPureMorFast_true {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) (h : f.isPure = true) :
    checkPureMorFast f hf = some ⟨h⟩ := by
  unfold checkPureMorFast
  exact checkPureMorFastAux_true f hf h (fastPureMor f) rfl

theorem checkPureMorFast_false {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) (h : f.isPure = false) :
    checkPureMorFast f hf = none := by
  unfold checkPureMorFast
  exact checkPureMorFastAux_false f hf h (fastPureMor f) rfl

attribute [irreducible] fastPureOb fastPureMor fastPureProof checkPureMorFast

-- ============================================================
-- Section 2: Annotation-Skipping Structural Equality (Zero Axioms)
-- ============================================================

private theorem skb2 {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true :=
  bool_and_intro'' ha hb

private theorem skb3 {a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true) :
    ((a && b) && c) = true :=
  bool_and_intro'' (bool_and_intro'' ha hb) hc

private theorem skb4 {a b c d : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) :
    (((a && b) && c) && d) = true :=
  bool_and_intro'' (skb3 ha hb hc) hd

private theorem skb5 {a b c d e : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) (he : e = true) :
    ((((a && b) && c) && d) && e) = true :=
  bool_and_intro'' (skb4 ha hb hc hd) he

private theorem skb6 {a b c d e f : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) (he : e = true) (hf : f = true) :
    (((((a && b) && c) && d) && e) && f) = true :=
  bool_and_intro'' (skb5 ha hb hc hd he) hf

private theorem skbIf {c : Bool} {b : Bool} (hb : b = true) : (if c then true else b) = true := by
  cases c
  · exact hb
  · rfl

private theorem wfMor_unique_fast : ∀ {f : RawMor} {X₁ Y₁ X₂ Y₂ : RawOb},
    WfMor f X₁ Y₁ → WfMor f X₂ Y₂ → X₁ = X₂ ∧ Y₁ = Y₂
  | _, _, _, _, _, h₁, h₂ => by cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl⟩

mutual
  /-- Skeleton syntactic equality on `RawOb`, omitting redundant index annotations on `.fib`. -/
  private def skelObEqSpec : RawOb → RawOb → Bool
    | .top, b => rawObCase b false (onTop := true)
    | .fib _ _ _ f₁ g₁, b =>
      rawObCase b false (onFib := fun _ _ _ f₂ g₂ => skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂)
    | .exp Y₁ X₁, b =>
      rawObCase b false (onExp := fun Y₂ X₂ => skelObEqSpec Y₁ Y₂ && skelObEqSpec X₁ X₂)
    | .nat, b => rawObCase b false (onNat := true)
    | .omega, b => rawObCase b false (onOmega := true)

  /-- Skeleton syntactic equality on `RawMor`, omitting redundant domain/codomain/object
      annotations that are uniquely determined by well-formedness (`WfMor`). -/
  private def skelMorEqSpec : RawMor → RawMor → Bool
    | .id X₁, b => rawMorCase b false (onId := fun X₂ => skelObEqSpec X₁ X₂)
    | .comp _ _ _ f₁ g₁, b =>
      rawMorCase b false (onComp := fun _ _ _ f₂ g₂ => skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂)
    | .bang X₁, b => rawMorCase b false (onBang := fun X₂ => skelObEqSpec X₁ X₂)
    | .pi1 _ _ _ f₁ g₁, b =>
      rawMorCase b false (onPi1 := fun _ _ _ f₂ g₂ => skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂)
    | .pi2 _ _ _ f₁ g₁, b =>
      rawMorCase b false (onPi2 := fun _ _ _ f₂ g₂ => skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂)
    | .fib _ _ _ _ f₁ g₁ u₁ v₁ p₁, b =>
      rawMorCase b false (onFib := fun _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
        skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂ && skelMorEqSpec u₁ u₂ && skelMorEqSpec v₁ v₂ &&
          skelProofEqSpec true true p₁ p₂)
    | .eval X₁ Y₁, b =>
      rawMorCase b false (onEval := fun X₂ Y₂ => skelObEqSpec X₁ X₂ && skelObEqSpec Y₁ Y₂)
    | .curry _ _ _ f₁, b =>
      rawMorCase b false (onCurry := fun _ _ _ f₂ => skelMorEqSpec f₁ f₂)
    | .zero, b => rawMorCase b false (onZero := true)
    | .suc, b => rawMorCase b false (onSuc := true)
    | .natRec _ z₁ s₁, b =>
      rawMorCase b false (onNatRec := fun _ z₂ s₂ => skelMorEqSpec z₁ z₂ && skelMorEqSpec s₁ s₂)
    | .true, b => rawMorCase b false (onTrue := true)
    | .chi _ _ f₁ m₁, b =>
      rawMorCase b false (onChi := fun _ _ f₂ m₂ => skelMorEqSpec f₁ f₂ && skelProofEqSpec true true m₁ m₂)
    | .omega _ _ f₁ m₁, b =>
      rawMorCase b false (onOmega := fun _ _ f₂ m₂ => skelMorEqSpec f₁ f₂ && skelProofEqSpec true true m₁ m₂)
    | .im _ _ p₁, b =>
      rawMorCase b false (onIm := fun _ _ p₂ => skelMorEqSpec p₁ p₂)
    | .imDescParam _ _ _ _ p₁ f₁ r₁, b =>
      rawMorCase b false (onImDescParam := fun _ _ _ _ p₂ f₂ r₂ =>
        skelMorEqSpec p₁ p₂ && skelMorEqSpec f₁ f₂ && skelProofEqSpec true true r₁ r₂)

  /-- Endpoint-propagating skeleton syntactic equality on `RawProof`.
      Preconditions: `lhsEq = true` asserts `lhs₁ = lhs₂`, and `rhsEq = true` asserts
      `rhs₁ = rhs₂` (for the outer well-formed endpoints of the two proofs). Use `wfEqProof?`
      for the unguarded certified entry point (`lhsEq = false`, `rhsEq = false`). -/
  private def skelProofEqSpec (lhsEq rhsEq : Bool) : RawProof → RawProof → Bool
    | .refl _ _ f₁, b =>
      rawProofCase b false (onRefl := fun _ _ f₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec f₁ f₂)
    | .sym _ _ _ _ p₁, b =>
      rawProofCase b false (onSym := fun _ _ _ _ p₂ => skelProofEqSpec rhsEq lhsEq p₁ p₂)
    | .trans _ _ _ _ _ p₁ q₁, b =>
      rawProofCase b false (onTrans := fun _ _ _ _ _ p₂ q₂ =>
        if !lhsEq && rhsEq then
          skelProofEqSpec false true q₁ q₂ && skelProofEqSpec false true p₁ p₂
        else
          skelProofEqSpec lhsEq false p₁ p₂ && skelProofEqSpec true rhsEq q₁ q₂)
    | .cong _ _ _ _ _ _ _ p₁ q₁, b =>
      rawProofCase b false (onCong := fun _ _ _ _ _ _ _ p₂ q₂ =>
        skelProofEqSpec lhsEq rhsEq p₁ p₂ && skelProofEqSpec lhsEq rhsEq q₁ q₂)
    | .ass _ _ _ _ f₁ g₁ h₁, b =>
      rawProofCase b false (onAss := fun _ _ _ _ f₂ g₂ h₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂ && skelMorEqSpec h₁ h₂)
    | .leftId _ _ f₁, b =>
      rawProofCase b false (onLeftId := fun _ _ f₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec f₁ f₂)
    | .rightId _ _ f₁, b =>
      rawProofCase b false (onRightId := fun _ _ f₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec f₁ f₂)
    | .term _ f₁ g₁, b =>
      rawProofCase b false (onTerm := fun _ f₂ g₂ =>
        (if lhsEq then true else skelMorEqSpec f₁ f₂) && (if rhsEq then true else skelMorEqSpec g₁ g₂))
    | .pi1Pi2 _ _ _ f₁ g₁, b =>
      rawProofCase b false (onPi1Pi2 := fun _ _ _ f₂ g₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂)
    | .fib1 _ _ _ _ f₁ g₁ u₁ v₁ p₁, b =>
      rawProofCase b false (onFib1 := fun _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
        if lhsEq then true
        else
          skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂ &&
            (if rhsEq then true else skelMorEqSpec u₁ u₂) && skelMorEqSpec v₁ v₂ &&
            skelProofEqSpec true true p₁ p₂)
    | .fib2 _ _ _ _ f₁ g₁ u₁ v₁ p₁, b =>
      rawProofCase b false (onFib2 := fun _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
        if lhsEq then true
        else
          skelMorEqSpec f₁ f₂ && skelMorEqSpec g₁ g₂ &&
            skelMorEqSpec u₁ u₂ && (if rhsEq then true else skelMorEqSpec v₁ v₂) &&
            skelProofEqSpec true true p₁ p₂)
    | .fibUnique _ _ _ _ _ _ a₁ b₁ p₁ q₁, b =>
      rawProofCase b false (onFibUnique := fun _ _ _ _ _ _ a₂ b₂ p₂ q₂ =>
        (if lhsEq then true else skelMorEqSpec a₁ a₂) &&
          (if rhsEq then true else skelMorEqSpec b₁ b₂) &&
          skelProofEqSpec true true p₁ p₂ && skelProofEqSpec true true q₁ q₂)
    | .curryEval _ _ _ f₁ q₁, b =>
      rawProofCase b false (onCurryEval := fun _ _ _ f₂ q₂ =>
        if lhsEq then true
        else (if rhsEq then true else skelMorEqSpec f₁ f₂) && skelProofEqSpec true true q₁ q₂)
    | .curryUnique _ _ _ f₁ g₁ q₁ p₁, b =>
      rawProofCase b false (onCurryUnique := fun _ _ _ f₂ g₂ q₂ p₂ =>
        (if rhsEq then true else skelMorEqSpec f₁ f₂) &&
          (if lhsEq then true else skelMorEqSpec g₁ g₂) &&
          skelProofEqSpec true true q₁ q₂ && skelProofEqSpec true true p₁ p₂)
    | .recZ _ z₁ s₁, b =>
      rawProofCase b false (onRecZ := fun _ z₂ s₂ =>
        if lhsEq then true
        else (if rhsEq then true else skelMorEqSpec z₁ z₂) && skelMorEqSpec s₁ s₂)
    | .recS _ z₁ s₁, b =>
      rawProofCase b false (onRecS := fun _ z₂ s₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec z₁ z₂ && skelMorEqSpec s₁ s₂)
    | .recUnique _ z₁ s₁ f₁ pz₁ ps₁, b =>
      rawProofCase b false (onRecUnique := fun _ z₂ s₂ f₂ pz₂ ps₂ =>
        (if rhsEq then true else skelMorEqSpec z₁ z₂ && skelMorEqSpec s₁ s₂) &&
          (if lhsEq then true else skelMorEqSpec f₁ f₂) &&
          skelProofEqSpec true true pz₁ pz₂ && skelProofEqSpec true true ps₁ ps₂)
    | .chiComm _ _ f₁ m₁, b =>
      rawProofCase b false (onChiComm := fun _ _ f₂ m₂ =>
        if lhsEq then true else skelMorEqSpec f₁ f₂ && skelProofEqSpec true true m₁ m₂)
    | .omegaFactor _ _ f₁ m₁, b =>
      rawProofCase b false (onOmegaFactor := fun _ _ f₂ m₂ =>
        if lhsEq || rhsEq then true else skelMorEqSpec f₁ f₂ && skelProofEqSpec true true m₁ m₂)
    | .chiUnique _ f₁ g₁ u₁ v₁ p₁ q₁, b =>
      rawProofCase b false (onChiUnique := fun _ f₂ g₂ u₂ v₂ p₂ q₂ =>
        (if lhsEq then true else skelMorEqSpec f₁ f₂) &&
          (if rhsEq then true else skelMorEqSpec g₁ g₂) &&
          skelMorEqSpec u₁ u₂ && skelMorEqSpec v₁ v₂ &&
          skelProofEqSpec true true p₁ p₂ && skelProofEqSpec true true q₁ q₂)
    | .imIntro _ _ p₁, b =>
      rawProofCase b false (onImIntro := fun _ _ p₂ =>
        if lhsEq then true else skelMorEqSpec p₁ p₂)
    | .imElim _ _ p₁ ψ₁ h₁, b =>
      rawProofCase b false (onImElim := fun _ _ p₂ ψ₂ h₂ =>
        (if lhsEq || rhsEq then true else skelMorEqSpec p₁ p₂) &&
          (if lhsEq then true else skelMorEqSpec ψ₁ ψ₂) && skelProofEqSpec true true h₁ h₂)
    | .imElimParam _ _ _ _ ρ₁ h₁, b =>
      rawProofCase b false (onImElimParam := fun _ _ _ _ ρ₂ h₂ =>
        (if lhsEq then true else skelMorEqSpec ρ₁ ρ₂) && skelProofEqSpec true true h₁ h₂)
    | .imDescParamBeta _ _ _ _ p₁ f₁ r₁, b =>
      rawProofCase b false (onImDescParamBeta := fun _ _ _ _ p₂ f₂ r₂ =>
        if lhsEq then true
        else skelMorEqSpec p₁ p₂ && (if rhsEq then true else skelMorEqSpec f₁ f₂) && skelProofEqSpec true true r₁ r₂)
    | .diagElim _ _ m₁ t₁ u₁ h₁, b =>
      rawProofCase b false (onDiagElim := fun _ _ m₂ t₂ u₂ h₂ =>
        (if lhsEq then true else skelMorEqSpec t₁ t₂) &&
          (if rhsEq then true else skelMorEqSpec u₁ u₂) &&
          skelProofEqSpec true true m₁ m₂ && skelProofEqSpec true true h₁ h₂)
    | .acNat _ _ p₁ h₁, b =>
      rawProofCase b false (onAcNat := fun _ _ p₂ h₂ =>
        skelMorEqSpec p₁ p₂ && skelProofEqSpec true true h₁ h₂)
end

private theorem skelMor_of_flag {c : Bool} {a b : RawMor} {Xa Ya Xb Yb : RawOb}
    (ha : WfMor a Xa Ya) (hb : WfMor b Xb Yb)
    (hFlag : c = true → a = b)
    (hCheck : (if c then true else skelMorEqSpec a b) = true)
    (hSound : skelMorEqSpec a b = true → a = b ∧ Xa = Xb ∧ Ya = Yb) :
    a = b ∧ Xa = Xb ∧ Ya = Yb := by
  cases c
  · exact hSound hCheck
  · have hEq := hFlag rfl
    subst hEq
    have ⟨hX, hY⟩ := wfMor_unique_fast ha hb
    exact ⟨rfl, hX, hY⟩

mutual
  private theorem skelObEqSpec_refl : (a : RawOb) → skelObEqSpec a a = true
    | .top => rfl
    | .fib _ _ _ f g => skb2 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g)
    | .exp Y X => skb2 (skelObEqSpec_refl Y) (skelObEqSpec_refl X)
    | .nat => rfl
    | .omega => rfl

  private theorem skelMorEqSpec_refl : (f : RawMor) → skelMorEqSpec f f = true
    | .id X => skelObEqSpec_refl X
    | .comp _ _ _ f g => skb2 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g)
    | .bang X => skelObEqSpec_refl X
    | .pi1 _ _ _ f g => skb2 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g)
    | .pi2 _ _ _ f g => skb2 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g)
    | .fib _ _ _ _ f g u v p =>
      skb5 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g) (skelMorEqSpec_refl u) (skelMorEqSpec_refl v) (skelProofEqSpec_refl p true true)
    | .eval X Y => skb2 (skelObEqSpec_refl X) (skelObEqSpec_refl Y)
    | .curry _ _ _ f => skelMorEqSpec_refl f
    | .zero => rfl
    | .suc => rfl
    | .natRec _ z s => skb2 (skelMorEqSpec_refl z) (skelMorEqSpec_refl s)
    | .true => rfl
    | .chi _ _ f m => skb2 (skelMorEqSpec_refl f) (skelProofEqSpec_refl m true true)
    | .omega _ _ f m => skb2 (skelMorEqSpec_refl f) (skelProofEqSpec_refl m true true)
    | .im _ _ p => skelMorEqSpec_refl p
    | .imDescParam _ _ _ _ p f r => skb3 (skelMorEqSpec_refl p) (skelMorEqSpec_refl f) (skelProofEqSpec_refl r true true)

  private theorem skelProofEqSpec_refl : (p : RawProof) → (l r : Bool) → skelProofEqSpec l r p p = true
    | .refl _ _ f, _, _ => skbIf (skelMorEqSpec_refl f)
    | .sym _ _ _ _ p, l, r => skelProofEqSpec_refl p r l
    | .trans _ _ _ _ _ p q, l, r => by
      dsimp only [skelProofEqSpec, rawProofCase]
      cases l <;> cases r
      · exact skb2 (skelProofEqSpec_refl p false false) (skelProofEqSpec_refl q true false)
      · exact skb2 (skelProofEqSpec_refl q false true) (skelProofEqSpec_refl p false true)
      · exact skb2 (skelProofEqSpec_refl p true false) (skelProofEqSpec_refl q true false)
      · exact skb2 (skelProofEqSpec_refl p true false) (skelProofEqSpec_refl q true true)
    | .cong _ _ _ _ _ _ _ p q, l, r => skb2 (skelProofEqSpec_refl p l r) (skelProofEqSpec_refl q l r)
    | .ass _ _ _ _ f g h, _, _ =>
      skbIf (skb3 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g) (skelMorEqSpec_refl h))
    | .leftId _ _ f, _, _ => skbIf (skelMorEqSpec_refl f)
    | .rightId _ _ f, _, _ => skbIf (skelMorEqSpec_refl f)
    | .term _ f g, _, _ => skb2 (skbIf (skelMorEqSpec_refl f)) (skbIf (skelMorEqSpec_refl g))
    | .pi1Pi2 _ _ _ f g, _, _ => skbIf (skb2 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g))
    | .fib1 _ _ _ _ f g u v p, _, _ =>
      skbIf (skb5 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g) (skbIf (skelMorEqSpec_refl u))
        (skelMorEqSpec_refl v) (skelProofEqSpec_refl p true true))
    | .fib2 _ _ _ _ f g u v p, _, _ =>
      skbIf (skb5 (skelMorEqSpec_refl f) (skelMorEqSpec_refl g) (skelMorEqSpec_refl u)
        (skbIf (skelMorEqSpec_refl v)) (skelProofEqSpec_refl p true true))
    | .fibUnique _ _ _ _ _ _ a b p q, _, _ =>
      skb4 (skbIf (skelMorEqSpec_refl a)) (skbIf (skelMorEqSpec_refl b))
        (skelProofEqSpec_refl p true true) (skelProofEqSpec_refl q true true)
    | .curryEval _ _ _ f q, _, _ =>
      skbIf (skb2 (skbIf (skelMorEqSpec_refl f)) (skelProofEqSpec_refl q true true))
    | .curryUnique _ _ _ f g q p, _, _ =>
      skb4 (skbIf (skelMorEqSpec_refl f)) (skbIf (skelMorEqSpec_refl g))
        (skelProofEqSpec_refl q true true) (skelProofEqSpec_refl p true true)
    | .recZ _ z s, _, _ => skbIf (skb2 (skbIf (skelMorEqSpec_refl z)) (skelMorEqSpec_refl s))
    | .recS _ z s, _, _ => skbIf (skb2 (skelMorEqSpec_refl z) (skelMorEqSpec_refl s))
    | .recUnique _ z s f pz ps, _, _ =>
      skb4 (skbIf (skb2 (skelMorEqSpec_refl z) (skelMorEqSpec_refl s)))
        (skbIf (skelMorEqSpec_refl f))
        (skelProofEqSpec_refl pz true true) (skelProofEqSpec_refl ps true true)
    | .chiComm _ _ f m, _, _ => skbIf (skb2 (skelMorEqSpec_refl f) (skelProofEqSpec_refl m true true))
    | .omegaFactor _ _ f m, _, _ => skbIf (skb2 (skelMorEqSpec_refl f) (skelProofEqSpec_refl m true true))
    | .chiUnique _ f g u v p q, _, _ =>
      skb6 (skbIf (skelMorEqSpec_refl f)) (skbIf (skelMorEqSpec_refl g))
        (skelMorEqSpec_refl u) (skelMorEqSpec_refl v)
        (skelProofEqSpec_refl p true true) (skelProofEqSpec_refl q true true)
    | .imIntro _ _ p, _, _ => skbIf (skelMorEqSpec_refl p)
    | .imElim _ _ p ψ h, _, _ =>
      skb3 (skbIf (skelMorEqSpec_refl p)) (skbIf (skelMorEqSpec_refl ψ)) (skelProofEqSpec_refl h true true)
    | .imElimParam _ _ _ _ ρ h, _, _ =>
      skb2 (skbIf (skelMorEqSpec_refl ρ)) (skelProofEqSpec_refl h true true)
    | .imDescParamBeta _ _ _ _ p f r, _, _ =>
      skbIf (skb3 (skelMorEqSpec_refl p) (skbIf (skelMorEqSpec_refl f)) (skelProofEqSpec_refl r true true))
    | .diagElim _ _ m t u h, _, _ =>
      skb4 (skbIf (skelMorEqSpec_refl t)) (skbIf (skelMorEqSpec_refl u))
        (skelProofEqSpec_refl m true true) (skelProofEqSpec_refl h true true)
    | .acNat _ _ p h, _, _ => skb2 (skelMorEqSpec_refl p) (skelProofEqSpec_refl h true true)
end

mutual
  private theorem skelObEqSpec_sound : {a : RawOb} → WfOb a → ∀ {b : RawOb}, WfOb b → skelObEqSpec a b = true → a = b
    | .top, .top => fun hb h => by
      cases hb with
      | top => rfl
      | _ => exact Bool.noConfusion h
    | _, .fib _ _ _ hf₁ hg₁ => fun hb h => by
      cases hb with
      | fib _ _ _ hf₂ hg₂ =>
        have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
        have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ (bool_and_elim'' h).2
        subst hX; subst hY; subst hS; subst hfEq; subst hgEq; rfl
      | _ => exact Bool.noConfusion h
    | _, .exp hY₁ hX₁ => fun hb h => by
      cases hb with
      | exp hY₂ hX₂ =>
        have hY := skelObEqSpec_sound hY₁ hY₂ (bool_and_elim'' h).1
        have hX := skelObEqSpec_sound hX₁ hX₂ (bool_and_elim'' h).2
        subst hY; subst hX; rfl
      | _ => exact Bool.noConfusion h
    | .nat, .nat => fun hb h => by
      cases hb with
      | nat => rfl
      | _ => exact Bool.noConfusion h
    | .omega, .omega => fun hb h => by
      cases hb with
      | omega => rfl
      | _ => exact Bool.noConfusion h

  private theorem skelMorEqSpec_sound : {a : RawMor} → {Xa Ya : RawOb} → WfMor a Xa Ya →
      ∀ {b : RawMor} {Xb Yb : RawOb}, WfMor b Xb Yb → skelMorEqSpec a b = true → a = b ∧ Xa = Xb ∧ Ya = Yb
    | _, _, _, .id hX₁ => fun hb h => by
      cases hb with
      | id hX₂ =>
        have hX := skelObEqSpec_sound hX₁ hX₂ h
        subst hX; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .comp hf₁ hg₁ => fun hb h => by
      cases hb with
      | comp hf₂ hg₂ =>
        have ⟨hfEq, hY, hZ⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
        have ⟨hgEq, hX, _⟩ := skelMorEqSpec_sound hg₁ hg₂ (bool_and_elim'' h).2
        subst hX; subst hY; subst hZ; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .bang hX₁ => fun hb h => by
      cases hb with
      | bang hX₂ =>
        have hX := skelObEqSpec_sound hX₁ hX₂ h
        subst hX; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .pi1 hf₁ hg₁ => fun hb h => by
      cases hb with
      | pi1 hf₂ hg₂ =>
        have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
        have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ (bool_and_elim'' h).2
        subst hX; subst hY; subst hS; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .pi2 hf₁ hg₁ => fun hb h => by
      cases hb with
      | pi2 hf₂ hg₂ =>
        have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
        have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ (bool_and_elim'' h).2
        subst hX; subst hY; subst hS; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .fib hf₁ hg₁ hu₁ hv₁ hp₁ => fun hb h => by
      cases hb with
      | fib hf₂ hg₂ hu₂ hv₂ hp₂ =>
        have ⟨h4, hp⟩ := bool_and_elim'' h
        have ⟨h3, hv⟩ := bool_and_elim'' h4
        have ⟨h2, hu⟩ := bool_and_elim'' h3
        have ⟨hf, hg⟩ := bool_and_elim'' h2
        have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ hf
        have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ hg
        have ⟨huEq, hZ, _⟩ := skelMorEqSpec_sound hu₁ hu₂ hu
        have ⟨hvEq, _, _⟩ := skelMorEqSpec_sound hv₁ hv₂ hv
        subst hX; subst hY; subst hS; subst hZ; subst hfEq; subst hgEq; subst huEq; subst hvEq
        have ⟨hpEq, _, _, _, _⟩ := skelProofEqSpec_sound hp₁ hp₂ true true (fun _ => rfl) (fun _ => rfl) hp
        subst hpEq
        exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .eval hX₁ hY₁ => fun hb h => by
      cases hb with
      | eval hX₂ hY₂ =>
        have hX := skelObEqSpec_sound hX₁ hX₂ (bool_and_elim'' h).1
        have hY := skelObEqSpec_sound hY₁ hY₂ (bool_and_elim'' h).2
        subst hX; subst hY; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .curry _ _ _ hf₁ => fun hb h => by
      cases hb with
      | curry _ _ _ hf₂ =>
        have ⟨hfEq, hDom, hY⟩ := skelMorEqSpec_sound hf₁ hf₂ h
        injection hDom with hZ hX
        subst hX; subst hY; subst hZ; subst hfEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .zero => fun hb h => by
      cases hb with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .suc => fun hb h => by
      cases hb with
      | suc => exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .natRec hz₁ hs₁ => fun hb h => by
      cases hb with
      | natRec hz₂ hs₂ =>
        have ⟨hzEq, _, hX⟩ := skelMorEqSpec_sound hz₁ hz₂ (bool_and_elim'' h).1
        have ⟨hsEq, _, _⟩ := skelMorEqSpec_sound hs₁ hs₂ (bool_and_elim'' h).2
        subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .true => fun hb h => by
      cases hb with
      | «true» => exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .chi hf₁ hm₁ => fun hb h => by
      cases hb with
      | chi hf₂ hm₂ =>
        have ⟨hfEq, hX, hY⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
        subst hX; subst hY; subst hfEq
        have ⟨hmEq, _, _, _, _⟩ :=
          skelProofEqSpec_sound hm₁ hm₂ true true (fun _ => rfl) (fun _ => rfl) (bool_and_elim'' h).2
        subst hmEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .omega hf₁ hm₁ => fun hb h => by
      cases hb with
      | omega hf₂ hm₂ =>
        have ⟨hfEq, hX, hY⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
        subst hX; subst hY; subst hfEq
        have ⟨hmEq, _, _, _, _⟩ :=
          skelProofEqSpec_sound hm₁ hm₂ true true (fun _ => rfl) (fun _ => rfl) (bool_and_elim'' h).2
        subst hmEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .im hp₁ => fun hb h => by
      cases hb with
      | im hp₂ =>
        have ⟨hpEq, hE, hB⟩ := skelMorEqSpec_sound hp₁ hp₂ h
        subst hE; subst hB; subst hpEq; exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, .imDescParam _ _ hp₁ hf₁ hr₁ => fun hb h => by
      cases hb with
      | imDescParam _ _ hp₂ hf₂ hr₂ =>
        have ⟨h1, hr⟩ := bool_and_elim'' h
        have ⟨hp, hf⟩ := bool_and_elim'' h1
        have ⟨hpEq, hE, hB⟩ := skelMorEqSpec_sound hp₁ hp₂ hp
        have ⟨hfEq, hDomF, hZ⟩ := skelMorEqSpec_sound hf₁ hf₂ hf
        dsimp only [rawProd] at hDomF
        injection hDomF with hP
        subst hP; subst hE; subst hB; subst hZ; subst hpEq; subst hfEq
        have ⟨hrEq, _, _, _, _⟩ := skelProofEqSpec_sound hr₁ hr₂ true true (fun _ => rfl) (fun _ => rfl) hr
        subst hrEq
        exact ⟨rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h

  private theorem skelProofEqSpec_sound : {a : RawProof} → {Xa Ya : RawOb} → {fa ga : RawMor} →
      WfProof a Xa Ya fa ga → ∀ {b : RawProof} {Xb Yb : RawOb} {fb gb : RawMor},
      WfProof b Xb Yb fb gb → ∀ (lhsEq rhsEq : Bool),
      (lhsEq = true → fa = fb) → (rhsEq = true → ga = gb) →
      skelProofEqSpec lhsEq rhsEq a b = true →
      a = b ∧ Xa = Xb ∧ Ya = Yb ∧ fa = fb ∧ ga = gb
    | _, _, _, _, _, .refl hf₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | refl hf₂ =>
        have ⟨hfEq, hX, hY⟩ := skelMor_of_flag hf₁ hf₂
          (fun hc => by
            cases lhsEq <;> cases rhsEq
            · exact Bool.noConfusion hc
            · exact hR rfl
            · exact hL rfl
            · exact hL rfl)
          h (skelMorEqSpec_sound hf₁ hf₂)
        subst hX; subst hY; subst hfEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .sym hp₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | sym hp₂ =>
        have ⟨hpEq, hX, hY, hf, hg⟩ := skelProofEqSpec_sound hp₁ hp₂ rhsEq lhsEq hR hL h
        subst hX; subst hY; subst hf; subst hg; subst hpEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .trans hp₁ hq₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | trans hp₂ hq₂ =>
        cases lhsEq <;> cases rhsEq
        · have ⟨hp, hq⟩ := bool_and_elim'' h
          have ⟨hpEq, hX, hY, hf, hg⟩ :=
            skelProofEqSpec_sound hp₁ hp₂ false false (fun hc => Bool.noConfusion hc) (fun hc => Bool.noConfusion hc) hp
          have ⟨hqEq, _, _, _, hh⟩ :=
            skelProofEqSpec_sound hq₁ hq₂ true false (fun _ => hg) (fun hc => Bool.noConfusion hc) hq
          subst hX; subst hY; subst hf; subst hg; subst hh; subst hpEq; subst hqEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · dsimp only [skelProofEqSpec, rawProofCase] at h
          have ⟨hq, hp⟩ := bool_and_elim'' h
          have ⟨hqEq, hX, hY, hg, hh⟩ :=
            skelProofEqSpec_sound hq₁ hq₂ false true (fun hc => Bool.noConfusion hc) hR hq
          have ⟨hpEq, _, _, hf, _⟩ :=
            skelProofEqSpec_sound hp₁ hp₂ false true (fun hc => Bool.noConfusion hc) (fun _ => hg) hp
          subst hX; subst hY; subst hf; subst hg; subst hh; subst hpEq; subst hqEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · dsimp only [skelProofEqSpec, rawProofCase] at h
          have ⟨hp, hq⟩ := bool_and_elim'' h
          have ⟨hpEq, hX, hY, hf, hg⟩ :=
            skelProofEqSpec_sound hp₁ hp₂ true false hL (fun hc => Bool.noConfusion hc) hp
          have ⟨hqEq, _, _, _, hh⟩ :=
            skelProofEqSpec_sound hq₁ hq₂ true false (fun _ => hg) (fun hc => Bool.noConfusion hc) hq
          subst hX; subst hY; subst hf; subst hg; subst hh; subst hpEq; subst hqEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · dsimp only [skelProofEqSpec, rawProofCase] at h
          have ⟨hp, hq⟩ := bool_and_elim'' h
          have ⟨hpEq, hX, hY, hf, hg⟩ :=
            skelProofEqSpec_sound hp₁ hp₂ true false hL (fun hc => Bool.noConfusion hc) hp
          have ⟨hqEq, _, _, _, hh⟩ :=
            skelProofEqSpec_sound hq₁ hq₂ true true (fun _ => hg) hR hq
          subst hX; subst hY; subst hf; subst hg; subst hh; subst hpEq; subst hqEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .cong hp₁ hq₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | cong hp₂ hq₂ =>
        have hL1 : lhsEq = true → _ := fun hc => (RawMor.comp.inj (hL hc)).2.2.2.1
        have hL2 : lhsEq = true → _ := fun hc => (RawMor.comp.inj (hL hc)).2.2.2.2
        have hR1 : rhsEq = true → _ := fun hc => (RawMor.comp.inj (hR hc)).2.2.2.1
        have hR2 : rhsEq = true → _ := fun hc => (RawMor.comp.inj (hR hc)).2.2.2.2
        have ⟨hpEq, hY, hZ, hf₁, hf₂⟩ := skelProofEqSpec_sound hp₁ hp₂ lhsEq rhsEq hL1 hR1 (bool_and_elim'' h).1
        have ⟨hqEq, hX, _, hg₁, hg₂⟩ := skelProofEqSpec_sound hq₁ hq₂ lhsEq rhsEq hL2 hR2 (bool_and_elim'' h).2
        subst hX; subst hY; subst hZ; subst hf₁; subst hf₂; subst hg₁; subst hg₂; subst hpEq; subst hqEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .ass hf₁ hg₁ hh₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | ass hf₂ hg₂ hh₂ =>
        cases lhsEq <;> cases rhsEq
        · have ⟨h1, hh⟩ := bool_and_elim'' h
          have ⟨hf, hg⟩ := bool_and_elim'' h1
          have ⟨hfEq, hZ, hU⟩ := skelMorEqSpec_sound hf₁ hf₂ hf
          have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ hg
          have ⟨hhEq, hX, _⟩ := skelMorEqSpec_sound hh₁ hh₂ hh
          subst hX; subst hY; subst hZ; subst hU; subst hfEq; subst hgEq; subst hhEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hR rfl
          injection hEq with _ _ _ hfEq hgh
          injection hgh with _ _ _ hgEq hhEq
          subst hfEq; subst hgEq; subst hhEq
          have ⟨hZ, hU⟩ := wfMor_unique_fast hf₁ hf₂
          have ⟨hY, _⟩ := wfMor_unique_fast hg₁ hg₂
          have ⟨hX, _⟩ := wfMor_unique_fast hh₁ hh₂
          subst hX; subst hY; subst hZ; subst hU
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hfg hhEq
          injection hfg with _ _ _ hfEq hgEq
          subst hfEq; subst hgEq; subst hhEq
          have ⟨hZ, hU⟩ := wfMor_unique_fast hf₁ hf₂
          have ⟨hY, _⟩ := wfMor_unique_fast hg₁ hg₂
          have ⟨hX, _⟩ := wfMor_unique_fast hh₁ hh₂
          subst hX; subst hY; subst hZ; subst hU
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hfg hhEq
          injection hfg with _ _ _ hfEq hgEq
          subst hfEq; subst hgEq; subst hhEq
          have ⟨hZ, hU⟩ := wfMor_unique_fast hf₁ hf₂
          have ⟨hY, _⟩ := wfMor_unique_fast hg₁ hg₂
          have ⟨hX, _⟩ := wfMor_unique_fast hh₁ hh₂
          subst hX; subst hY; subst hZ; subst hU
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .leftId hf₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | leftId hf₂ =>
        have ⟨hfEq, hX, hY⟩ := skelMor_of_flag hf₁ hf₂
          (fun hc => by
            cases lhsEq <;> cases rhsEq
            · exact Bool.noConfusion hc
            · exact hR rfl
            · exact (RawMor.comp.inj (hL rfl)).2.2.2.2
            · exact hR rfl)
          h (skelMorEqSpec_sound hf₁ hf₂)
        subst hX; subst hY; subst hfEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .rightId hf₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | rightId hf₂ =>
        have ⟨hfEq, hX, hY⟩ := skelMor_of_flag hf₁ hf₂
          (fun hc => by
            cases lhsEq <;> cases rhsEq
            · exact Bool.noConfusion hc
            · exact hR rfl
            · exact (RawMor.comp.inj (hL rfl)).2.2.2.1
            · exact hR rfl)
          h (skelMorEqSpec_sound hf₁ hf₂)
        subst hX; subst hY; subst hfEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .term hf₁ hg₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | term hf₂ hg₂ =>
        have ⟨hF, hG⟩ := bool_and_elim'' h
        have ⟨hfEq, hX, _⟩ := skelMor_of_flag hf₁ hf₂ hL hF (skelMorEqSpec_sound hf₁ hf₂)
        have ⟨hgEq, _, _⟩ := skelMor_of_flag hg₁ hg₂ hR hG (skelMorEqSpec_sound hg₁ hg₂)
        subst hX; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .pi1Pi2 hf₁ hg₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | pi1Pi2 hf₂ hg₂ =>
        cases lhsEq <;> cases rhsEq
        · have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
          have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ (bool_and_elim'' h).2
          subst hX; subst hY; subst hS; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hR rfl
          injection hEq with _ _ _ hgEq hPi2
          injection hPi2 with hX hY hS hfEq _
          subst hX; subst hY; subst hS; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hfEq hPi1
          injection hPi1 with hX hY hS _ hgEq
          subst hX; subst hY; subst hS; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hfEq hPi1
          injection hPi1 with hX hY hS _ hgEq
          subst hX; subst hY; subst hS; subst hfEq; subst hgEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .fib1 hf₁ hg₁ hu₁ hv₁ hp₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | fib1 hf₂ hg₂ hu₂ hv₂ hp₂ =>
        cases lhsEq
        · have ⟨h4, hp⟩ := bool_and_elim'' h
          have ⟨h3, hv⟩ := bool_and_elim'' h4
          have ⟨h2, hu⟩ := bool_and_elim'' h3
          have ⟨hf, hg⟩ := bool_and_elim'' h2
          have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ hf
          have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ hg
          have ⟨huEq, hZ, _⟩ := skelMor_of_flag hu₁ hu₂ hR hu (skelMorEqSpec_sound hu₁ hu₂)
          have ⟨hvEq, _, _⟩ := skelMorEqSpec_sound hv₁ hv₂ hv
          subst hX; subst hY; subst hS; subst hZ; subst hfEq; subst hgEq; subst huEq; subst hvEq
          have ⟨hpEq, _, _, _, _⟩ := skelProofEqSpec_sound hp₁ hp₂ true true (fun _ => rfl) (fun _ => rfl) hp
          subst hpEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ _ hFib
          injection hFib with hX hY hS hZ hfEq hgEq huEq hvEq hpEq
          subst hX; subst hY; subst hS; subst hZ; subst hfEq; subst hgEq; subst huEq; subst hvEq; subst hpEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .fib2 hf₁ hg₁ hu₁ hv₁ hp₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | fib2 hf₂ hg₂ hu₂ hv₂ hp₂ =>
        cases lhsEq
        · have ⟨h4, hp⟩ := bool_and_elim'' h
          have ⟨h3, hv⟩ := bool_and_elim'' h4
          have ⟨h2, hu⟩ := bool_and_elim'' h3
          have ⟨hf, hg⟩ := bool_and_elim'' h2
          have ⟨hfEq, hX, hS⟩ := skelMorEqSpec_sound hf₁ hf₂ hf
          have ⟨hgEq, hY, _⟩ := skelMorEqSpec_sound hg₁ hg₂ hg
          have ⟨huEq, hZ, _⟩ := skelMorEqSpec_sound hu₁ hu₂ hu
          have ⟨hvEq, _, _⟩ := skelMor_of_flag hv₁ hv₂ hR hv (skelMorEqSpec_sound hv₁ hv₂)
          subst hX; subst hY; subst hS; subst hZ; subst hfEq; subst hgEq; subst huEq; subst hvEq
          have ⟨hpEq, _, _, _, _⟩ := skelProofEqSpec_sound hp₁ hp₂ true true (fun _ => rfl) (fun _ => rfl) hp
          subst hpEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ _ hFib
          injection hFib with hX hY hS hZ hfEq hgEq huEq hvEq hpEq
          subst hX; subst hY; subst hS; subst hZ; subst hfEq; subst hgEq; subst huEq; subst hvEq; subst hpEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .fibUnique _ _ ha₁ hb₁ hp₁ hq₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | fibUnique _ _ ha₂ hb₂ hp₂ hq₂ =>
        have ⟨h3, hq⟩ := bool_and_elim'' h
        have ⟨h2, hp⟩ := bool_and_elim'' h3
        have ⟨haa, hbb⟩ := bool_and_elim'' h2
        have ⟨haEq, hZ, hCodA⟩ := skelMor_of_flag ha₁ ha₂ hL haa (skelMorEqSpec_sound ha₁ ha₂)
        have ⟨hbEq, _, _⟩ := skelMor_of_flag hb₁ hb₂ hR hbb (skelMorEqSpec_sound hb₁ hb₂)
        injection hCodA with hX hY hS hfEq hgEq
        subst hX; subst hY; subst hS; subst hZ; subst hfEq; subst hgEq; subst haEq; subst hbEq
        have ⟨hpEq, _, _, _, _⟩ := skelProofEqSpec_sound hp₁ hp₂ true true (fun _ => rfl) (fun _ => rfl) hp
        have ⟨hqEq, _, _, _, _⟩ := skelProofEqSpec_sound hq₁ hq₂ true true (fun _ => rfl) (fun _ => rfl) hq
        subst hpEq; subst hqEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .curryEval _ _ _ hf₁ hq₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | curryEval _ _ _ hf₂ hq₂ =>
        cases lhsEq
        · have ⟨hf, hq⟩ := bool_and_elim'' h
          have ⟨hfEq, hDom, hY⟩ := skelMor_of_flag hf₁ hf₂ hR hf (skelMorEqSpec_sound hf₁ hf₂)
          injection hDom with hZ hX
          subst hX; subst hY; subst hZ; subst hfEq
          have ⟨hqEq, _, _, _, _⟩ := skelProofEqSpec_sound hq₁ hq₂ true true (fun _ => rfl) (fun _ => rfl) hq
          subst hqEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ _ hFib
          injection hFib with _ _ _ _ _ _ hComp _ hqEq
          injection hComp with _ _ _ hCur _
          injection hCur with hX hY hZ hfEq
          subst hX; subst hY; subst hZ; subst hfEq; subst hqEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .curryUnique _ _ _ hf₁ hg₁ hq₁ hp₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | curryUnique _ _ _ hf₂ hg₂ hq₂ hp₂ =>
        have ⟨h3, hp⟩ := bool_and_elim'' h
        have ⟨h2, hq⟩ := bool_and_elim'' h3
        have ⟨hf, hg⟩ := bool_and_elim'' h2
        have hR' : rhsEq = true → _ = _ := fun hc => (RawMor.curry.inj (hR hc)).2.2.2
        have ⟨hfEq, hDom, hY⟩ := skelMor_of_flag hf₁ hf₂ hR' hf (skelMorEqSpec_sound hf₁ hf₂)
        have ⟨hgEq, _, _⟩ := skelMor_of_flag hg₁ hg₂ hL hg (skelMorEqSpec_sound hg₁ hg₂)
        injection hDom with hZ hX
        subst hX; subst hY; subst hZ; subst hfEq; subst hgEq
        have ⟨hqEq, _, _, _, _⟩ := skelProofEqSpec_sound hq₁ hq₂ true true (fun _ => rfl) (fun _ => rfl) hq
        subst hqEq
        have ⟨hpEq, _, _, _, _⟩ := skelProofEqSpec_sound hp₁ hp₂ true true (fun _ => rfl) (fun _ => rfl) hp
        subst hpEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .recZ hz₁ hs₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | recZ hz₂ hs₂ =>
        cases lhsEq
        · have ⟨hz, hs⟩ := bool_and_elim'' h
          have ⟨hzEq, _, hX⟩ := skelMor_of_flag hz₁ hz₂ hR hz (skelMorEqSpec_sound hz₁ hz₂)
          have ⟨hsEq, _, _⟩ := skelMorEqSpec_sound hs₁ hs₂ hs
          subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hRec _
          injection hRec with hX hzEq hsEq
          subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .recS hz₁ hs₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | recS hz₂ hs₂ =>
        cases lhsEq <;> cases rhsEq
        · have ⟨hzEq, _, hX⟩ := skelMorEqSpec_sound hz₁ hz₂ (bool_and_elim'' h).1
          have ⟨hsEq, _, _⟩ := skelMorEqSpec_sound hs₁ hs₂ (bool_and_elim'' h).2
          subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hR rfl
          injection hEq with _ _ _ hsEq hRec
          injection hRec with hX hzEq _
          subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hRec _
          injection hRec with hX hzEq hsEq
          subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hRec _
          injection hRec with hX hzEq hsEq
          subst hX; subst hzEq; subst hsEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .recUnique hz₁ hs₁ hf₁ hpz₁ hps₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | recUnique hz₂ hs₂ hf₂ hpz₂ hps₂ =>
        have ⟨h4, hps⟩ := bool_and_elim'' h
        have ⟨h3, hpz⟩ := bool_and_elim'' h4
        have ⟨hzs, hf⟩ := bool_and_elim'' h3
        cases rhsEq
        · have ⟨hz, hs⟩ := bool_and_elim'' hzs
          have ⟨hzEq, _, hX⟩ := skelMorEqSpec_sound hz₁ hz₂ hz
          have ⟨hsEq, _, _⟩ := skelMorEqSpec_sound hs₁ hs₂ hs
          have ⟨hfEq, _, _⟩ := skelMor_of_flag hf₁ hf₂ hL hf (skelMorEqSpec_sound hf₁ hf₂)
          subst hX; subst hzEq; subst hsEq; subst hfEq
          have ⟨hpzEq, _, _, _, _⟩ := skelProofEqSpec_sound hpz₁ hpz₂ true true (fun _ => rfl) (fun _ => rfl) hpz
          have ⟨hpsEq, _, _, _, _⟩ := skelProofEqSpec_sound hps₁ hps₂ true true (fun _ => rfl) (fun _ => rfl) hps
          subst hpzEq; subst hpsEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hR rfl
          injection hEq with hX hzEq hsEq
          have ⟨hfEq, _, _⟩ := skelMor_of_flag hf₁ hf₂ hL hf (skelMorEqSpec_sound hf₁ hf₂)
          subst hX; subst hzEq; subst hsEq; subst hfEq
          have ⟨hpzEq, _, _, _, _⟩ := skelProofEqSpec_sound hpz₁ hpz₂ true true (fun _ => rfl) (fun _ => rfl) hpz
          have ⟨hpsEq, _, _, _, _⟩ := skelProofEqSpec_sound hps₁ hps₂ true true (fun _ => rfl) (fun _ => rfl) hps
          subst hpzEq; subst hpsEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .chiComm hf₁ hm₁ => fun hb lhsEq _ hL _ h => by
      cases hb with
      | chiComm hf₂ hm₂ =>
        cases lhsEq
        · have ⟨hfEq, hX, hY⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
          subst hX; subst hY; subst hfEq
          have ⟨hmEq, _, _, _, _⟩ :=
            skelProofEqSpec_sound hm₁ hm₂ true true (fun _ => rfl) (fun _ => rfl) (bool_and_elim'' h).2
          subst hmEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with hX hY _ hChi hfEq
          injection hChi with _ _ _ hmEq
          subst hX; subst hY; subst hfEq; subst hmEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .omegaFactor hf₁ hm₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | omegaFactor hf₂ hm₂ =>
        cases lhsEq <;> cases rhsEq
        · have ⟨hfEq, hX, hY⟩ := skelMorEqSpec_sound hf₁ hf₂ (bool_and_elim'' h).1
          subst hX; subst hY; subst hfEq
          have ⟨hmEq, _, _, _, _⟩ :=
            skelProofEqSpec_sound hm₁ hm₂ true true (fun _ => rfl) (fun _ => rfl) (bool_and_elim'' h).2
          subst hmEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hR rfl
          injection hEq with _ _ _ hChi _
          injection hChi with hX hY hfEq hmEq
          subst hX; subst hY; subst hfEq; subst hmEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ hX _ hfEq hOm
          injection hOm with _ hY _ hmEq
          subst hX; subst hY; subst hfEq; subst hmEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ hX _ hfEq hOm
          injection hOm with _ hY _ hmEq
          subst hX; subst hY; subst hfEq; subst hmEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .chiUnique hf₁ hg₁ hu₁ hv₁ hp₁ hq₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | chiUnique hf₂ hg₂ hu₂ hv₂ hp₂ hq₂ =>
        have ⟨h5, hq⟩ := bool_and_elim'' h
        have ⟨h4, hp⟩ := bool_and_elim'' h5
        have ⟨h3, hv⟩ := bool_and_elim'' h4
        have ⟨h2, hu⟩ := bool_and_elim'' h3
        have ⟨hf, hg⟩ := bool_and_elim'' h2
        have ⟨hfEq, hY, _⟩ := skelMor_of_flag hf₁ hf₂ hL hf (skelMorEqSpec_sound hf₁ hf₂)
        have ⟨hgEq, _, _⟩ := skelMor_of_flag hg₁ hg₂ hR hg (skelMorEqSpec_sound hg₁ hg₂)
        have ⟨huEq, _, _⟩ := skelMorEqSpec_sound hu₁ hu₂ hu
        have ⟨hvEq, _, _⟩ := skelMorEqSpec_sound hv₁ hv₂ hv
        subst hY; subst hfEq; subst hgEq; subst huEq; subst hvEq
        have ⟨hpEq, _, _, _, _⟩ := skelProofEqSpec_sound hp₁ hp₂ true true (fun _ => rfl) (fun _ => rfl) hp
        have ⟨hqEq, _, _, _, _⟩ := skelProofEqSpec_sound hq₁ hq₂ true true (fun _ => rfl) (fun _ => rfl) hq
        subst hpEq; subst hqEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .imIntro hp₁ => fun hb lhsEq _ hL _ h => by
      cases hb with
      | imIntro hp₂ =>
        have hL' : lhsEq = true → _ = _ := fun hc => (RawMor.comp.inj (hL hc)).2.2.2.2
        have ⟨hpEq, hE, hB⟩ := skelMor_of_flag hp₁ hp₂ hL' h (skelMorEqSpec_sound hp₁ hp₂)
        subst hE; subst hB; subst hpEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .imElim hp₁ hpsi₁ hh₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | imElim hp₂ hpsi₂ hh₂ =>
        have ⟨h1, hh⟩ := bool_and_elim'' h
        have ⟨hp, hpsi⟩ := bool_and_elim'' h1
        have ⟨hpEq, hE, hB⟩ := skelMor_of_flag hp₁ hp₂
          (fun hc => by
            cases lhsEq <;> cases rhsEq
            · exact Bool.noConfusion hc
            · have hEq := hR rfl
              have hB := (RawMor.comp.inj hEq).2.2.2.2
              have hFib := RawMor.bang.inj hB
              have hIm := (RawOb.fib.inj hFib).2.2.2.1
              exact (RawMor.im.inj hIm).2.2
            · have hEq := hL rfl
              have hPi1 := (RawMor.comp.inj hEq).2.2.2.2
              have hIm := (RawMor.pi1.inj hPi1).2.2.2.1
              exact (RawMor.im.inj hIm).2.2
            · have hEq := hL rfl
              have hPi1 := (RawMor.comp.inj hEq).2.2.2.2
              have hIm := (RawMor.pi1.inj hPi1).2.2.2.1
              exact (RawMor.im.inj hIm).2.2)
          hp (skelMorEqSpec_sound hp₁ hp₂)
        have ⟨hpsiEq, _, _⟩ := skelMor_of_flag hpsi₁ hpsi₂
          (fun hc => (RawMor.comp.inj (hL hc)).2.2.2.1)
          hpsi (skelMorEqSpec_sound hpsi₁ hpsi₂)
        subst hE; subst hB; subst hpEq; subst hpsiEq
        have ⟨hhEq, _, _, _, _⟩ := skelProofEqSpec_sound hh₁ hh₂ true true (fun _ => rfl) (fun _ => rfl) hh
        subst hhEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .imElimParam _ hp₁ hrho₁ hh₁ => fun hb lhsEq _ hL _ h => by
      cases hb with
      | imElimParam _ hp₂ hrho₂ hh₂ =>
        have ⟨hrho, hh⟩ := bool_and_elim'' h
        have ⟨hrhoEq, hDomR, _⟩ := skelMor_of_flag hrho₁ hrho₂ hL hrho (skelMorEqSpec_sound hrho₁ hrho₂)
        dsimp only [rawProd, rawImComp] at hDomR
        injection hDomR with hP hFibIm
        injection hFibIm with hB _ _ hIm
        injection hIm with hE _ hpEq
        subst hP; subst hE; subst hB; subst hpEq; subst hrhoEq
        have ⟨hhEq, _, _, _, _⟩ := skelProofEqSpec_sound hh₁ hh₂ true true (fun _ => rfl) (fun _ => rfl) hh
        subst hhEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .imDescParamBeta _ _ hp₁ hf₁ hr₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | imDescParamBeta _ _ hp₂ hf₂ hr₂ =>
        cases lhsEq
        · have ⟨h1, hr⟩ := bool_and_elim'' h
          have ⟨hp, hf⟩ := bool_and_elim'' h1
          have ⟨hpEq, hE, hB⟩ := skelMorEqSpec_sound hp₁ hp₂ hp
          have ⟨hfEq, hDomF, hZ⟩ := skelMor_of_flag hf₁ hf₂ hR hf (skelMorEqSpec_sound hf₁ hf₂)
          dsimp only [rawProd] at hDomF
          injection hDomF with hP
          subst hP; subst hE; subst hB; subst hZ; subst hpEq; subst hfEq
          have ⟨hrEq, _, _, _, _⟩ := skelProofEqSpec_sound hr₁ hr₂ true true (fun _ => rfl) (fun _ => rfl) hr
          subst hrEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hEq := hL rfl
          injection hEq with _ _ _ hIdp _
          injection hIdp with hP hE hB hZ hpEq hfEq hrEq
          subst hP; subst hE; subst hB; subst hZ; subst hpEq; subst hfEq; subst hrEq
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .diagElim _ _ hm₁ ht₁ hu₁ hh₁ => fun hb lhsEq rhsEq hL hR h => by
      cases hb with
      | diagElim _ _ hm₂ ht₂ hu₂ hh₂ =>
        have ⟨h3, hh⟩ := bool_and_elim'' h
        have ⟨h2, hm⟩ := bool_and_elim'' h3
        have ⟨ht, hu⟩ := bool_and_elim'' h2
        have ⟨htEq, hG, hX⟩ := skelMor_of_flag ht₁ ht₂ hL ht (skelMorEqSpec_sound ht₁ ht₂)
        have ⟨huEq, _, _⟩ := skelMor_of_flag hu₁ hu₂ hR hu (skelMorEqSpec_sound hu₁ hu₂)
        subst hG; subst hX; subst htEq; subst huEq
        have ⟨hmEq, _, _, _, _⟩ := skelProofEqSpec_sound hm₁ hm₂ true true (fun _ => rfl) (fun _ => rfl) hm
        subst hmEq
        have ⟨hhEq, _, _, _, _⟩ := skelProofEqSpec_sound hh₁ hh₂ true true (fun _ => rfl) (fun _ => rfl) hh
        subst hhEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
    | _, _, _, _, _, .acNat hp₁ hs₁ => fun hb _ _ _ _ h => by
      cases hb with
      | acNat hp₂ hs₂ =>
        have ⟨hpEq, hE, hCod⟩ := skelMorEqSpec_sound hp₁ hp₂ (bool_and_elim'' h).1
        dsimp only [rawProd] at hCod
        injection hCod with hG
        subst hE; subst hG; subst hpEq
        have ⟨hsEq, _, _, _, _⟩ :=
          skelProofEqSpec_sound hs₁ hs₂ true true (fun _ => rfl) (fun _ => rfl) (bool_and_elim'' h).2
        subst hsEq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact Bool.noConfusion h
end

private def ptrObAt {a aPat : RawOb} (hA : a = aPat) (b : RawOb)
    (k : Unit → { res : Bool // res = skelObEqSpec aPat b }) :
    { res : Bool // res = skelObEqSpec aPat b } :=
  ⟨withPtrEq a b (fun _ => (k ()).val) (fun h => by
      rw [(k ()).property, ← hA, h]; exact skelObEqSpec_refl b),
   (k ()).property⟩

private def ptrMorAt {a aPat : RawMor} (hA : a = aPat) (b : RawMor)
    (k : Unit → { res : Bool // res = skelMorEqSpec aPat b }) :
    { res : Bool // res = skelMorEqSpec aPat b } :=
  ⟨withPtrEq a b (fun _ => (k ()).val) (fun h => by
      rw [(k ()).property, ← hA, h]; exact skelMorEqSpec_refl b),
   (k ()).property⟩

private def ptrProofAt (l r : Bool) {a aPat : RawProof} (hA : a = aPat) (b : RawProof)
    (k : Unit → { res : Bool // res = skelProofEqSpec l r aPat b }) :
    { res : Bool // res = skelProofEqSpec l r aPat b } :=
  ⟨withPtrEq a b (fun _ => (k ()).val) (fun h => by
      rw [(k ()).property, ← hA, h]; exact skelProofEqSpec_refl b l r),
   (k ()).property⟩

mutual
  private def ptrSkelObEqCore (a b : RawOb) : { res : Bool // res = skelObEqSpec a b } :=
    match hA : a with
    | .top => ⟨rawObCase b false (onTop := true), rfl⟩
    | .fib _ _ _ f₁ g₁ =>
      ptrObAt hA b fun _ =>
        ⟨rawObCase b false (onFib := fun _ _ _ f₂ g₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val),
         by
           cases b with
           | fib _ _ _ f₂ g₂ =>
             dsimp only [skelObEqSpec, rawObCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property]
           | _ => rfl⟩
    | .exp Y₁ X₁ =>
      ptrObAt hA b fun _ =>
        ⟨rawObCase b false (onExp := fun Y₂ X₂ =>
            (ptrSkelObEqCore Y₁ Y₂).val && (ptrSkelObEqCore X₁ X₂).val),
         by
           cases b with
           | exp Y₂ X₂ =>
             dsimp only [skelObEqSpec, rawObCase]
             rw [(ptrSkelObEqCore Y₁ Y₂).property, (ptrSkelObEqCore X₁ X₂).property]
           | _ => rfl⟩
    | .nat => ⟨rawObCase b false (onNat := true), rfl⟩
    | .omega => ⟨rawObCase b false (onOmega := true), rfl⟩

  private def ptrSkelMorEqCore (a b : RawMor) : { res : Bool // res = skelMorEqSpec a b } :=
    match hA : a with
    | .id X₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onId := fun X₂ => (ptrSkelObEqCore X₁ X₂).val),
         by
           cases b with
           | id X₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             exact (ptrSkelObEqCore X₁ X₂).property
           | _ => rfl⟩
    | .comp _ _ _ f₁ g₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onComp := fun _ _ _ f₂ g₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val),
         by
           cases b with
           | comp _ _ _ f₂ g₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property]
           | _ => rfl⟩
    | .bang X₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onBang := fun X₂ => (ptrSkelObEqCore X₁ X₂).val),
         by
           cases b with
           | bang X₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             exact (ptrSkelObEqCore X₁ X₂).property
           | _ => rfl⟩
    | .pi1 _ _ _ f₁ g₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onPi1 := fun _ _ _ f₂ g₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val),
         by
           cases b with
           | pi1 _ _ _ f₂ g₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property]
           | _ => rfl⟩
    | .pi2 _ _ _ f₁ g₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onPi2 := fun _ _ _ f₂ g₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val),
         by
           cases b with
           | pi2 _ _ _ f₂ g₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property]
           | _ => rfl⟩
    | .fib _ _ _ _ f₁ g₁ u₁ v₁ p₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onFib := fun _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val &&
              (ptrSkelMorEqCore u₁ u₂).val && (ptrSkelMorEqCore v₁ v₂).val &&
              (ptrSkelProofEqCore true true p₁ p₂).val),
         by
           cases b with
           | fib _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property,
                 (ptrSkelMorEqCore u₁ u₂).property, (ptrSkelMorEqCore v₁ v₂).property,
                 (ptrSkelProofEqCore true true p₁ p₂).property]
           | _ => rfl⟩
    | .eval X₁ Y₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onEval := fun X₂ Y₂ =>
            (ptrSkelObEqCore X₁ X₂).val && (ptrSkelObEqCore Y₁ Y₂).val),
         by
           cases b with
           | eval X₂ Y₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelObEqCore X₁ X₂).property, (ptrSkelObEqCore Y₁ Y₂).property]
           | _ => rfl⟩
    | .curry _ _ _ f₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onCurry := fun _ _ _ f₂ => (ptrSkelMorEqCore f₁ f₂).val),
         by
           cases b with
           | curry _ _ _ f₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             exact (ptrSkelMorEqCore f₁ f₂).property
           | _ => rfl⟩
    | .zero => ⟨rawMorCase b false (onZero := true), rfl⟩
    | .suc => ⟨rawMorCase b false (onSuc := true), rfl⟩
    | .natRec _ z₁ s₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onNatRec := fun _ z₂ s₂ =>
            (ptrSkelMorEqCore z₁ z₂).val && (ptrSkelMorEqCore s₁ s₂).val),
         by
           cases b with
           | natRec _ z₂ s₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore z₁ z₂).property, (ptrSkelMorEqCore s₁ s₂).property]
           | _ => rfl⟩
    | .true => ⟨rawMorCase b false (onTrue := true), rfl⟩
    | .chi _ _ f₁ m₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onChi := fun _ _ f₂ m₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelProofEqCore true true m₁ m₂).val),
         by
           cases b with
           | chi _ _ f₂ m₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelProofEqCore true true m₁ m₂).property]
           | _ => rfl⟩
    | .omega _ _ f₁ m₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onOmega := fun _ _ f₂ m₂ =>
            (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelProofEqCore true true m₁ m₂).val),
         by
           cases b with
           | omega _ _ f₂ m₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelProofEqCore true true m₁ m₂).property]
           | _ => rfl⟩
    | .im _ _ p₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onIm := fun _ _ p₂ => (ptrSkelMorEqCore p₁ p₂).val),
         by
           cases b with
           | im _ _ p₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             exact (ptrSkelMorEqCore p₁ p₂).property
           | _ => rfl⟩
    | .imDescParam _ _ _ _ p₁ f₁ r₁ =>
      ptrMorAt hA b fun _ =>
        ⟨rawMorCase b false (onImDescParam := fun _ _ _ _ p₂ f₂ r₂ =>
            (ptrSkelMorEqCore p₁ p₂).val && (ptrSkelMorEqCore f₁ f₂).val &&
              (ptrSkelProofEqCore true true r₁ r₂).val),
         by
           cases b with
           | imDescParam _ _ _ _ p₂ f₂ r₂ =>
             dsimp only [skelMorEqSpec, rawMorCase]
             rw [(ptrSkelMorEqCore p₁ p₂).property, (ptrSkelMorEqCore f₁ f₂).property,
                 (ptrSkelProofEqCore true true r₁ r₂).property]
           | _ => rfl⟩

  private def ptrSkelProofEqCore (lhsEq rhsEq : Bool) (a b : RawProof) :
      { res : Bool // res = skelProofEqSpec lhsEq rhsEq a b } :=
    match hA : a with
    | .refl _ _ f₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onRefl := fun _ _ f₂ =>
            if lhsEq || rhsEq then true else (ptrSkelMorEqCore f₁ f₂).val),
         by
           cases b with
           | refl _ _ f₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property]
           | _ => rfl⟩
    | .sym _ _ _ _ p₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onSym := fun _ _ _ _ p₂ =>
            (ptrSkelProofEqCore rhsEq lhsEq p₁ p₂).val),
         by
           cases b with
           | sym _ _ _ _ p₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             exact (ptrSkelProofEqCore rhsEq lhsEq p₁ p₂).property
           | _ => rfl⟩
    | .trans _ _ _ _ _ p₁ q₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onTrans := fun _ _ _ _ _ p₂ q₂ =>
            if !lhsEq && rhsEq then
              (ptrSkelProofEqCore false true q₁ q₂).val && (ptrSkelProofEqCore false true p₁ p₂).val
            else
              (ptrSkelProofEqCore lhsEq false p₁ p₂).val && (ptrSkelProofEqCore true rhsEq q₁ q₂).val),
         by
           cases b with
           | trans _ _ _ _ _ p₂ q₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             cases lhsEq <;> cases rhsEq
             · dsimp
               rw [(ptrSkelProofEqCore false false p₁ p₂).property,
                   (ptrSkelProofEqCore true false q₁ q₂).property]
             · dsimp
               rw [(ptrSkelProofEqCore false true q₁ q₂).property,
                   (ptrSkelProofEqCore false true p₁ p₂).property]
             · dsimp
               rw [(ptrSkelProofEqCore true false p₁ p₂).property,
                   (ptrSkelProofEqCore true false q₁ q₂).property]
             · dsimp
               rw [(ptrSkelProofEqCore true false p₁ p₂).property,
                   (ptrSkelProofEqCore true true q₁ q₂).property]
           | _ => rfl⟩
    | .cong _ _ _ _ _ _ _ p₁ q₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onCong := fun _ _ _ _ _ _ _ p₂ q₂ =>
            (ptrSkelProofEqCore lhsEq rhsEq p₁ p₂).val && (ptrSkelProofEqCore lhsEq rhsEq q₁ q₂).val),
         by
           cases b with
           | cong _ _ _ _ _ _ _ p₂ q₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelProofEqCore lhsEq rhsEq p₁ p₂).property,
                 (ptrSkelProofEqCore lhsEq rhsEq q₁ q₂).property]
           | _ => rfl⟩
    | .ass _ _ _ _ f₁ g₁ h₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onAss := fun _ _ _ _ f₂ g₂ h₂ =>
            if lhsEq || rhsEq then true
            else (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val &&
              (ptrSkelMorEqCore h₁ h₂).val),
         by
           cases b with
           | ass _ _ _ _ f₂ g₂ h₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property,
                 (ptrSkelMorEqCore h₁ h₂).property]
           | _ => rfl⟩
    | .leftId _ _ f₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onLeftId := fun _ _ f₂ =>
            if lhsEq || rhsEq then true else (ptrSkelMorEqCore f₁ f₂).val),
         by
           cases b with
           | leftId _ _ f₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property]
           | _ => rfl⟩
    | .rightId _ _ f₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onRightId := fun _ _ f₂ =>
            if lhsEq || rhsEq then true else (ptrSkelMorEqCore f₁ f₂).val),
         by
           cases b with
           | rightId _ _ f₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property]
           | _ => rfl⟩
    | .term _ f₁ g₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onTerm := fun _ f₂ g₂ =>
            (if lhsEq then true else (ptrSkelMorEqCore f₁ f₂).val) &&
              (if rhsEq then true else (ptrSkelMorEqCore g₁ g₂).val)),
         by
           cases b with
           | term _ f₂ g₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property]
           | _ => rfl⟩
    | .pi1Pi2 _ _ _ f₁ g₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onPi1Pi2 := fun _ _ _ f₂ g₂ =>
            if lhsEq || rhsEq then true
            else (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val),
         by
           cases b with
           | pi1Pi2 _ _ _ f₂ g₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property]
           | _ => rfl⟩
    | .fib1 _ _ _ _ f₁ g₁ u₁ v₁ p₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onFib1 := fun _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
            if lhsEq then true
            else
              (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val &&
                (if rhsEq then true else (ptrSkelMorEqCore u₁ u₂).val) &&
                (ptrSkelMorEqCore v₁ v₂).val && (ptrSkelProofEqCore true true p₁ p₂).val),
         by
           cases b with
           | fib1 _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property,
                 (ptrSkelMorEqCore u₁ u₂).property, (ptrSkelMorEqCore v₁ v₂).property,
                 (ptrSkelProofEqCore true true p₁ p₂).property]
           | _ => rfl⟩
    | .fib2 _ _ _ _ f₁ g₁ u₁ v₁ p₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onFib2 := fun _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
            if lhsEq then true
            else
              (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelMorEqCore g₁ g₂).val &&
                (ptrSkelMorEqCore u₁ u₂).val &&
                (if rhsEq then true else (ptrSkelMorEqCore v₁ v₂).val) &&
                (ptrSkelProofEqCore true true p₁ p₂).val),
         by
           cases b with
           | fib2 _ _ _ _ f₂ g₂ u₂ v₂ p₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property,
                 (ptrSkelMorEqCore u₁ u₂).property, (ptrSkelMorEqCore v₁ v₂).property,
                 (ptrSkelProofEqCore true true p₁ p₂).property]
           | _ => rfl⟩
    | .fibUnique _ _ _ _ _ _ a₁ b₁ p₁ q₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onFibUnique := fun _ _ _ _ _ _ a₂ b₂ p₂ q₂ =>
            (if lhsEq then true else (ptrSkelMorEqCore a₁ a₂).val) &&
              (if rhsEq then true else (ptrSkelMorEqCore b₁ b₂).val) &&
              (ptrSkelProofEqCore true true p₁ p₂).val && (ptrSkelProofEqCore true true q₁ q₂).val),
         by
           cases b with
           | fibUnique _ _ _ _ _ _ a₂ b₂ p₂ q₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore a₁ a₂).property, (ptrSkelMorEqCore b₁ b₂).property,
                 (ptrSkelProofEqCore true true p₁ p₂).property,
                 (ptrSkelProofEqCore true true q₁ q₂).property]
           | _ => rfl⟩
    | .curryEval _ _ _ f₁ q₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onCurryEval := fun _ _ _ f₂ q₂ =>
            if lhsEq then true
            else (if rhsEq then true else (ptrSkelMorEqCore f₁ f₂).val) &&
              (ptrSkelProofEqCore true true q₁ q₂).val),
         by
           cases b with
           | curryEval _ _ _ f₂ q₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelProofEqCore true true q₁ q₂).property]
           | _ => rfl⟩
    | .curryUnique _ _ _ f₁ g₁ q₁ p₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onCurryUnique := fun _ _ _ f₂ g₂ q₂ p₂ =>
            (if rhsEq then true else (ptrSkelMorEqCore f₁ f₂).val) &&
              (if lhsEq then true else (ptrSkelMorEqCore g₁ g₂).val) &&
              (ptrSkelProofEqCore true true q₁ q₂).val && (ptrSkelProofEqCore true true p₁ p₂).val),
         by
           cases b with
           | curryUnique _ _ _ f₂ g₂ q₂ p₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property,
                 (ptrSkelProofEqCore true true q₁ q₂).property,
                 (ptrSkelProofEqCore true true p₁ p₂).property]
           | _ => rfl⟩
    | .recZ _ z₁ s₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onRecZ := fun _ z₂ s₂ =>
            if lhsEq then true
            else (if rhsEq then true else (ptrSkelMorEqCore z₁ z₂).val) &&
              (ptrSkelMorEqCore s₁ s₂).val),
         by
           cases b with
           | recZ _ z₂ s₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore z₁ z₂).property, (ptrSkelMorEqCore s₁ s₂).property]
           | _ => rfl⟩
    | .recS _ z₁ s₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onRecS := fun _ z₂ s₂ =>
            if lhsEq || rhsEq then true
            else (ptrSkelMorEqCore z₁ z₂).val && (ptrSkelMorEqCore s₁ s₂).val),
         by
           cases b with
           | recS _ z₂ s₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore z₁ z₂).property, (ptrSkelMorEqCore s₁ s₂).property]
           | _ => rfl⟩
    | .recUnique _ z₁ s₁ f₁ pz₁ ps₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onRecUnique := fun _ z₂ s₂ f₂ pz₂ ps₂ =>
            (if rhsEq then true else (ptrSkelMorEqCore z₁ z₂).val && (ptrSkelMorEqCore s₁ s₂).val) &&
              (if lhsEq then true else (ptrSkelMorEqCore f₁ f₂).val) &&
              (ptrSkelProofEqCore true true pz₁ pz₂).val && (ptrSkelProofEqCore true true ps₁ ps₂).val),
         by
           cases b with
           | recUnique _ z₂ s₂ f₂ pz₂ ps₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore z₁ z₂).property, (ptrSkelMorEqCore s₁ s₂).property,
                 (ptrSkelMorEqCore f₁ f₂).property,
                 (ptrSkelProofEqCore true true pz₁ pz₂).property,
                 (ptrSkelProofEqCore true true ps₁ ps₂).property]
           | _ => rfl⟩
    | .chiComm _ _ f₁ m₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onChiComm := fun _ _ f₂ m₂ =>
            if lhsEq then true
            else (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelProofEqCore true true m₁ m₂).val),
         by
           cases b with
           | chiComm _ _ f₂ m₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelProofEqCore true true m₁ m₂).property]
           | _ => rfl⟩
    | .omegaFactor _ _ f₁ m₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onOmegaFactor := fun _ _ f₂ m₂ =>
            if lhsEq || rhsEq then true
            else (ptrSkelMorEqCore f₁ f₂).val && (ptrSkelProofEqCore true true m₁ m₂).val),
         by
           cases b with
           | omegaFactor _ _ f₂ m₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelProofEqCore true true m₁ m₂).property]
           | _ => rfl⟩
    | .chiUnique _ f₁ g₁ u₁ v₁ p₁ q₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onChiUnique := fun _ f₂ g₂ u₂ v₂ p₂ q₂ =>
            (if lhsEq then true else (ptrSkelMorEqCore f₁ f₂).val) &&
              (if rhsEq then true else (ptrSkelMorEqCore g₁ g₂).val) &&
              (ptrSkelMorEqCore u₁ u₂).val && (ptrSkelMorEqCore v₁ v₂).val &&
              (ptrSkelProofEqCore true true p₁ p₂).val && (ptrSkelProofEqCore true true q₁ q₂).val),
         by
           cases b with
           | chiUnique _ f₂ g₂ u₂ v₂ p₂ q₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore f₁ f₂).property, (ptrSkelMorEqCore g₁ g₂).property,
                 (ptrSkelMorEqCore u₁ u₂).property, (ptrSkelMorEqCore v₁ v₂).property,
                 (ptrSkelProofEqCore true true p₁ p₂).property,
                 (ptrSkelProofEqCore true true q₁ q₂).property]
           | _ => rfl⟩
    | .imIntro _ _ p₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onImIntro := fun _ _ p₂ =>
            if lhsEq then true else (ptrSkelMorEqCore p₁ p₂).val),
         by
           cases b with
           | imIntro _ _ p₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore p₁ p₂).property]
           | _ => rfl⟩
    | .imElim _ _ p₁ ψ₁ h₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onImElim := fun _ _ p₂ ψ₂ h₂ =>
            (if lhsEq || rhsEq then true else (ptrSkelMorEqCore p₁ p₂).val) &&
              (if lhsEq then true else (ptrSkelMorEqCore ψ₁ ψ₂).val) &&
              (ptrSkelProofEqCore true true h₁ h₂).val),
         by
           cases b with
           | imElim _ _ p₂ ψ₂ h₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore p₁ p₂).property, (ptrSkelMorEqCore ψ₁ ψ₂).property,
                 (ptrSkelProofEqCore true true h₁ h₂).property]
           | _ => rfl⟩
    | .imElimParam _ _ _ _ ρ₁ h₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onImElimParam := fun _ _ _ _ ρ₂ h₂ =>
            (if lhsEq then true else (ptrSkelMorEqCore ρ₁ ρ₂).val) &&
              (ptrSkelProofEqCore true true h₁ h₂).val),
         by
           cases b with
           | imElimParam _ _ _ _ ρ₂ h₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore ρ₁ ρ₂).property, (ptrSkelProofEqCore true true h₁ h₂).property]
           | _ => rfl⟩
    | .imDescParamBeta _ _ _ _ p₁ f₁ r₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onImDescParamBeta := fun _ _ _ _ p₂ f₂ r₂ =>
            if lhsEq then true
            else (ptrSkelMorEqCore p₁ p₂).val &&
              (if rhsEq then true else (ptrSkelMorEqCore f₁ f₂).val) &&
              (ptrSkelProofEqCore true true r₁ r₂).val),
         by
           cases b with
           | imDescParamBeta _ _ _ _ p₂ f₂ r₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore p₁ p₂).property, (ptrSkelMorEqCore f₁ f₂).property,
                 (ptrSkelProofEqCore true true r₁ r₂).property]
           | _ => rfl⟩
    | .diagElim _ _ m₁ t₁ u₁ h₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onDiagElim := fun _ _ m₂ t₂ u₂ h₂ =>
            (if lhsEq then true else (ptrSkelMorEqCore t₁ t₂).val) &&
              (if rhsEq then true else (ptrSkelMorEqCore u₁ u₂).val) &&
              (ptrSkelProofEqCore true true m₁ m₂).val &&
              (ptrSkelProofEqCore true true h₁ h₂).val),
         by
           cases b with
           | diagElim _ _ m₂ t₂ u₂ h₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore t₁ t₂).property, (ptrSkelMorEqCore u₁ u₂).property,
                 (ptrSkelProofEqCore true true m₁ m₂).property,
                 (ptrSkelProofEqCore true true h₁ h₂).property]
           | _ => rfl⟩
    | .acNat _ _ p₁ h₁ =>
      ptrProofAt lhsEq rhsEq hA b fun _ =>
        ⟨rawProofCase b false (onAcNat := fun _ _ p₂ h₂ =>
            (ptrSkelMorEqCore p₁ p₂).val && (ptrSkelProofEqCore true true h₁ h₂).val),
         by
           cases b with
           | acNat _ _ p₂ h₂ =>
             dsimp only [skelProofEqSpec, rawProofCase]
             rw [(ptrSkelMorEqCore p₁ p₂).property, (ptrSkelProofEqCore true true h₁ h₂).property]
           | _ => rfl⟩
end

/-- Skeleton syntactic equality on `RawOb`, omitting redundant index annotations on `.fib`
    and using Lean's safe zero-axiom `withPtrEq` pointer-equality fast path on identical heap
    allocations (no pair memo table; distinct allocations recurse structurally). -/
def skelObEq (a b : RawOb) : Bool :=
  (ptrSkelObEqCore a b).val

/-- Skeleton syntactic equality on `RawMor`, omitting redundant domain/codomain/object
    annotations uniquely determined by `WfMor`, with `withPtrEq` pointer-equality short-circuiting
    on identical heap allocations (no pair memo table; distinct allocations recurse structurally). -/
def skelMorEq (a b : RawMor) : Bool :=
  (ptrSkelMorEqCore a b).val

/-- Endpoint-propagating skeleton syntactic equality on `RawProof` with `withPtrEq`
    pointer-equality short-circuiting on identical heap allocations (no pair memo table; distinct
    allocations recurse structurally). Preconditions: `lhsEq = true` asserts `lhs₁ = lhs₂`, and
    `rhsEq = true` asserts `rhs₁ = rhs₂` as literal raw syntax across the two proofs (endpoint purity
    alone does *not* satisfy this). Use `wfEqProof?` when exact raw endpoint equalities have not
    already been established (`lhsEq = false`, `rhsEq = false`). -/
def skelProofEq (lhsEq rhsEq : Bool) (a b : RawProof) : Bool :=
  (ptrSkelProofEqCore lhsEq rhsEq a b).val

theorem skelObEq_refl (a : RawOb) : skelObEq a a = true :=
  (ptrSkelObEqCore a a).property.trans (skelObEqSpec_refl a)

theorem skelMorEq_refl (f : RawMor) : skelMorEq f f = true :=
  (ptrSkelMorEqCore f f).property.trans (skelMorEqSpec_refl f)

theorem skelProofEq_refl (p : RawProof) (l r : Bool) : skelProofEq l r p p = true :=
  (ptrSkelProofEqCore l r p p).property.trans (skelProofEqSpec_refl p l r)

theorem skelObEq_sound {a b : RawOb} (ha : WfOb a) (hb : WfOb b) (h : skelObEq a b = true) :
    a = b :=
  skelObEqSpec_sound ha hb ((ptrSkelObEqCore a b).property.symm.trans h)

theorem skelMorEq_sound {Xa Ya Xb Yb : RawOb} {a b : RawMor}
    (ha : WfMor a Xa Ya) (hb : WfMor b Xb Yb) (h : skelMorEq a b = true) :
    a = b ∧ Xa = Xb ∧ Ya = Yb :=
  skelMorEqSpec_sound ha hb ((ptrSkelMorEqCore a b).property.symm.trans h)

theorem skelProofEq_sound {Xa Ya Xb Yb : RawOb} {fa ga fb gb : RawMor} {a b : RawProof}
    (ha : WfProof a Xa Ya fa ga) (hb : WfProof b Xb Yb fb gb) (lhsEq rhsEq : Bool)
    (hL : lhsEq = true → fa = fb) (hR : rhsEq = true → ga = gb)
    (h : skelProofEq lhsEq rhsEq a b = true) :
    a = b ∧ Xa = Xb ∧ Ya = Yb ∧ fa = fb ∧ ga = gb :=
  skelProofEqSpec_sound ha hb lhsEq rhsEq hL hR
    ((ptrSkelProofEqCore lhsEq rhsEq a b).property.symm.trans h)

private def wfEqObAux (a b : RawOb) (ha : WfOb a) (hb : WfOb b) :
    (v : Bool) → skelObEq a b = v → Option (PLift (a = b))
  | true, h => some ⟨skelObEq_sound ha hb h⟩
  | false, _ => none

/-- Certified annotation-skipping exact syntactic equality check on well-formed objects
    (sound & complete on both pure and impure `WfOb`). -/
def wfEqOb? {a b : RawOb} (ha : WfOb a) (hb : WfOb b) : Option (PLift (a = b)) :=
  wfEqObAux a b ha hb (skelObEq a b) rfl

private theorem wfEqObAux_true {a b : RawOb} (ha : WfOb a) (hb : WfOb b)
    {v : Bool} (hv : v = true) (h : skelObEq a b = v) :
    wfEqObAux a b ha hb v h = some ⟨skelObEq_sound ha hb (h.trans hv)⟩ := by
  subst hv; rfl

theorem wfEqOb?_self {a : RawOb} (ha₁ ha₂ : WfOb a) :
    wfEqOb? ha₁ ha₂ = some ⟨rfl⟩ :=
  wfEqObAux_true ha₁ ha₂ (skelObEq_refl a) rfl

theorem wfEqOb?_eq {a b : RawOb} (ha : WfOb a) (hb : WfOb b) :
    wfEqOb? ha hb = eqOb? a b := by
  cases hE : eqOb? a b with
  | some p =>
    rcases p with ⟨h⟩
    subst h
    rw [wfEqOb?_self]
  | none =>
    cases hW : wfEqOb? ha hb with
    | none => rfl
    | some p =>
      rcases p with ⟨h⟩
      subst h
      rw [eqOb?_self] at hE
      cases hE

private def wfEqMorFullAux {Xa Ya Xb Yb : RawOb} (a b : RawMor)
    (ha : WfMor a Xa Ya) (hb : WfMor b Xb Yb) :
    (v : Bool) → skelMorEq a b = v → Option (PLift (a = b ∧ Xa = Xb ∧ Ya = Yb))
  | true, h => some ⟨skelMorEq_sound ha hb h⟩
  | false, _ => none

/-- Certified annotation-skipping exact syntactic equality check on well-formed morphisms
    returning both morphism equality and domain/codomain object equalities in one pass
    (sound & complete on both pure and impure `WfMor`). -/
def wfEqMorFull? {Xa Ya Xb Yb : RawOb} {a b : RawMor}
    (ha : WfMor a Xa Ya) (hb : WfMor b Xb Yb) : Option (PLift (a = b ∧ Xa = Xb ∧ Ya = Yb)) :=
  wfEqMorFullAux a b ha hb (skelMorEq a b) rfl

private theorem wfEqMorFullAux_true {Xa Ya Xb Yb : RawOb} (a b : RawMor)
    (ha : WfMor a Xa Ya) (hb : WfMor b Xb Yb)
    {v : Bool} (hv : v = true) (h : skelMorEq a b = v) :
    wfEqMorFullAux a b ha hb v h = some ⟨skelMorEq_sound ha hb (h.trans hv)⟩ := by
  subst hv; rfl

theorem wfEqMorFull?_self {Xa Ya : RawOb} {a : RawMor}
    (ha₁ ha₂ : WfMor a Xa Ya) :
    wfEqMorFull? ha₁ ha₂ = some ⟨⟨rfl, rfl, rfl⟩⟩ :=
  wfEqMorFullAux_true a a ha₁ ha₂ (skelMorEq_refl a) rfl

theorem wfEqMorFull?_eq_isSome {Xa Ya Xb Yb : RawOb} {a b : RawMor}
    (ha : WfMor a Xa Ya) (hb : WfMor b Xb Yb) :
    (wfEqMorFull? ha hb).isSome = (eqMor? a b).isSome := by
  cases hE : eqMor? a b with
  | some p =>
    rcases p with ⟨h⟩
    subst h
    have ⟨_, hDom, hCod⟩ := skelMorEq_sound ha hb (skelMorEq_refl a)
    subst hDom; subst hCod
    rw [wfEqMorFull?_self]
    rfl
  | none =>
    cases hW : wfEqMorFull? ha hb with
    | none => rfl
    | some p =>
      rcases p with ⟨h, _, _⟩
      subst h
      rw [eqMor?_self] at hE
      cases hE

/-- Certified annotation-skipping exact syntactic equality check on well-formed morphisms
    sharing domain `X` and codomain `Y` (sound & complete on pure and impure `WfMor`). -/
def wfEqMor? {X Y : RawOb} {a b : RawMor}
    (ha : WfMor a X Y) (hb : WfMor b X Y) : Option (PLift (a = b)) :=
  match wfEqMorFull? ha hb with
  | some ⟨⟨h, _, _⟩⟩ => some ⟨h⟩
  | none => none

theorem wfEqMor?_self {X Y : RawOb} {a : RawMor} (ha₁ ha₂ : WfMor a X Y) :
    wfEqMor? ha₁ ha₂ = some ⟨rfl⟩ := by
  unfold wfEqMor?
  rw [wfEqMorFull?_self]

theorem wfEqMor?_eq {X Y : RawOb} {a b : RawMor}
    (ha : WfMor a X Y) (hb : WfMor b X Y) :
    wfEqMor? ha hb = eqMor? a b := by
  cases hE : eqMor? a b with
  | some p =>
    rcases p with ⟨h⟩
    subst h
    rw [wfEqMor?_self]
  | none =>
    cases hW : wfEqMor? ha hb with
    | none => rfl
    | some p =>
      rcases p with ⟨h⟩
      subst h
      rw [eqMor?_self] at hE
      cases hE

private def wfEqProofAux {Xa Ya Xb Yb : RawOb} {fa ga fb gb : RawMor} (a b : RawProof)
    (ha : WfProof a Xa Ya fa ga) (hb : WfProof b Xb Yb fb gb) :
    (v : Bool) → skelProofEq false false a b = v →
    Option (PLift (a = b ∧ Xa = Xb ∧ Ya = Yb ∧ fa = fb ∧ ga = gb))
  | true, h =>
    some ⟨skelProofEq_sound ha hb false false
      (fun hc => Bool.noConfusion hc) (fun hc => Bool.noConfusion hc) h⟩
  | false, _ => none

/-- Certified annotation-skipping exact syntactic equality check on well-formed proofs
    (sound & complete on both pure and impure `WfProof`). -/
def wfEqProof? {Xa Ya Xb Yb : RawOb} {fa ga fb gb : RawMor} {a b : RawProof}
    (ha : WfProof a Xa Ya fa ga) (hb : WfProof b Xb Yb fb gb) :
    Option (PLift (a = b ∧ Xa = Xb ∧ Ya = Yb ∧ fa = fb ∧ ga = gb)) :=
  wfEqProofAux a b ha hb (skelProofEq false false a b) rfl

private theorem wfEqProofAux_true {Xa Ya Xb Yb : RawOb} {fa ga fb gb : RawMor} (a b : RawProof)
    (ha : WfProof a Xa Ya fa ga) (hb : WfProof b Xb Yb fb gb)
    {v : Bool} (hv : v = true) (h : skelProofEq false false a b = v) :
    wfEqProofAux a b ha hb v h =
      some ⟨skelProofEq_sound ha hb false false
        (fun hc => Bool.noConfusion hc) (fun hc => Bool.noConfusion hc) (h.trans hv)⟩ := by
  subst hv; rfl

theorem wfEqProof?_self {X Y : RawOb} {f g : RawMor} {a : RawProof}
    (ha₁ ha₂ : WfProof a X Y f g) :
    wfEqProof? ha₁ ha₂ = some ⟨⟨rfl, rfl, rfl, rfl, rfl⟩⟩ :=
  wfEqProofAux_true a a ha₁ ha₂ (skelProofEq_refl a false false) rfl

theorem wfEqProof?_eq_isSome {Xa Ya Xb Yb : RawOb} {fa ga fb gb : RawMor} {a b : RawProof}
    (ha : WfProof a Xa Ya fa ga) (hb : WfProof b Xb Yb fb gb) :
    (wfEqProof? ha hb).isSome = (eqProof? a b).isSome := by
  cases hE : eqProof? a b with
  | some p =>
    rcases p with ⟨h⟩
    subst h
    have ⟨_, hDom, hCod, hF, hG⟩ :=
      skelProofEq_sound ha hb false false
        (fun hc => Bool.noConfusion hc) (fun hc => Bool.noConfusion hc)
        (skelProofEq_refl a false false)
    subst hDom; subst hCod; subst hF; subst hG
    rw [wfEqProof?_self]
    rfl
  | none =>
    cases hW : wfEqProof? ha hb with
    | none => rfl
    | some p =>
      rcases p with ⟨h, _, _, _, _⟩
      subst h
      rw [eqProof?_self] at hE
      cases hE

/-- Certified exact raw-syntax equality check on well-formed morphisms (pure or impure);
    complete for `eqMor?` (`fastEqMor_eq`) without DAG memoization. -/
def fastEqMor {X Y : RawOb} {a b : RawMor} (ha : WfMor a X Y) (hb : WfMor b X Y) :
    Option (PLift (a = b)) :=
  wfEqMor? ha hb

/-- Certified exact raw-syntax equality check on well-formed objects (pure or impure);
    complete for `eqOb?` (`fastEqOb_eq`) without DAG memoization. -/
def fastEqOb {A B : RawOb} (hA : WfOb A) (hB : WfOb B) : Option (PLift (A = B)) :=
  wfEqOb? hA hB

theorem fastEqMor_eq {X Y : RawOb} {a b : RawMor} (ha : WfMor a X Y) (hb : WfMor b X Y) :
    fastEqMor ha hb = eqMor? a b :=
  wfEqMor?_eq ha hb

theorem fastEqOb_eq {A B : RawOb} (hA : WfOb A) (hB : WfOb B) :
    fastEqOb hA hB = eqOb? A B :=
  wfEqOb?_eq hA hB

end Protop.Canonicity
