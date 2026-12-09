import Protop.Pure.Core
import Protop.Internal.Core
import Protop.Internal.Colimits
import Protop.Canonicity.Freyd
import Protop.Canonicity.NormalForms
import Protop.FreeTopos.SyntacticTopos

set_option relaxedAutoImplicit false

/-!
Uniform structured representation theorem for every pure syntactic Protop object `X : PureOb`:

  `Quotient (representation X).setoid ≃ PureHom Ob.top X.1` (`pointRepresentationEquiv X`)

following the five-shape contract:
1. `Ob.top` (`topPure`): `Unit` modulo ordinary equality.
2. `Ob.nat` (`natPure`): literal `Nat` modulo ordinary equality (unconditional across all pure
   points via `pure_canonicity_nat` / `pureHomTopNatEquiv`, with no `isCoreReadbackMor` guard).
3. `Ob.fib f g`: compatible component pairs `(a, b, compat)` where `f ∘ decode a = g ∘ decode b`
   in `PureHom`, modulo componentwise equivalence (ignoring compatibility witnesses).
4. `Ob.exp Y X`: open pure syntactic arrows `PureMor X.1 Y.1` modulo `PureEq`, without
   normalizing open function bodies.
5. `Ob.omega` (`omegaPure`): syntactic subterminal objects `U : PureOb` with full categorical
   monicity `IsMono (bangPure U)`, modulo pure isomorphism over `1`.

Derived finite products (`prodPresentation`, compared to the pullback presentation via
`prodRepEquivPullback`) and tagged finite coproducts (`coprodPresentation`) are also provided.

This module intentionally separates mathematical quotient-equivalence existence and
noncomputable inverse selection (`pointRepresentationEquiv`, `Classical.choose`) from both
VM numeral evaluation (`Eff.adequacy_nat`, `pure_eval_reflects`, `natPresentation_decode_of_evalNat`)
and executable raw proof-certificate extraction (`Protop/Canonicity/Readback.lean`).
It does not modify `Protop/FreeTopos/` or affect Track C isolation.
-/

namespace Protop.Canonicity

open Protop
open Protop.Internal
open Protop.FreeTopos
open scoped Protop Protop.Internal

-- ============================================================
-- 1. Point Presentation Bundle & Generic Quotient Equivalence
-- ============================================================

/-- Global points of a pure syntactic object `X`. -/
abbrev Point (X : PureOb) : Type :=
  pureCat.Hom topPure X

/-- Packaged structured representation for all global points of `X : PureOb`,
with an independently specified structural `Setoid` relation on `Rep`. -/
structure PointPresentation (X : PureOb) : Type 1 where
  Rep : Type
  setoid : Setoid Rep
  decode : Rep → Point X
  decode_eq_iff : ∀ a b : Rep, decode a = decode b ↔ setoid.r a b
  covers : ∀ p : Point X, ∃ a : Rep, decode a = p

namespace PointPresentation

def transport {X Y : PureOb} (h : X = Y) (P : PointPresentation X) :
    PointPresentation Y where
  Rep := P.Rep
  setoid := P.setoid
  decode := fun r => h ▸ P.decode r
  decode_eq_iff := fun a b => by
    cases h
    exact P.decode_eq_iff a b
  covers := fun p => by
    cases h
    exact P.covers p

theorem transport_rfl {X : PureOb} (P : PointPresentation X) :
    P.transport rfl = P := by
  cases P
  rfl

theorem transport_trans {X Y Z : PureOb} (h₁ : X = Y) (h₂ : Y = Z) (P : PointPresentation X) :
    (P.transport h₁).transport h₂ = P.transport (h₁.trans h₂) := by
  cases h₁
  cases h₂
  rfl

theorem transport_heq {X Y : PureOb} (h : X = Y) (P : PointPresentation X) :
    HEq P (P.transport h) := by
  cases h
  exact HEq.rfl

/-- Quotient-lifted decoding map `Quotient P.setoid → Point X`. -/
def toPoint {X : PureOb} (P : PointPresentation X) :
    Quotient P.setoid → Point X :=
  Quotient.lift P.decode fun a b hab => (P.decode_eq_iff a b).mpr hab

@[simp] theorem toPoint_mk {X : PureOb} (P : PointPresentation X) (a : P.Rep) :
    P.toPoint (Quotient.mk P.setoid a) = P.decode a :=
  rfl

theorem decode_sound {X : PureOb} (P : PointPresentation X) {a b : P.Rep}
    (h : P.setoid.r a b) : P.decode a = P.decode b :=
  (P.decode_eq_iff a b).mpr h

theorem decode_reflect {X : PureOb} (P : PointPresentation X) {a b : P.Rep}
    (h : P.decode a = P.decode b) : P.setoid.r a b :=
  (P.decode_eq_iff a b).mp h

theorem toPoint_injective {X : PureOb} (P : PointPresentation X)
    {q₁ q₂ : Quotient P.setoid} (h : P.toPoint q₁ = P.toPoint q₂) : q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) h
  exact Quotient.sound ((P.decode_eq_iff a b).mp hab)

theorem toPoint_surjective {X : PureOb} (P : PointPresentation X) :
    ∀ p : Point X, ∃ q : Quotient P.setoid, P.toPoint q = p := by
  intro p
  rcases P.covers p with ⟨a, ha⟩
  exact ⟨Quotient.mk P.setoid a, ha⟩

theorem covers_mor {X : PureOb} (P : PointPresentation X) (p : PureMor Ob.top X.1) :
    ∃ a : P.Rep, P.decode a = Quotient.mk (pureMorSetoid Ob.top X.1) p :=
  P.covers (Quotient.mk (pureMorSetoid Ob.top X.1) p)

/-- Generic quotient equivalence constructed from an injective and surjective
decoding map `Quotient P.setoid → Point X`. -/
noncomputable def equiv {X : PureOb} (P : PointPresentation X) :
    Equiv (Quotient P.setoid) (Point X) where
  toFun := P.toPoint
  invFun p := Quotient.mk P.setoid (Classical.choose (P.covers p))
  left_inv q := by
    apply P.toPoint_injective
    simp only [toPoint_mk]
    exact Classical.choose_spec (P.covers (P.toPoint q))
  right_inv p := by
    simp only [toPoint_mk]
    exact Classical.choose_spec (P.covers p)

end PointPresentation

-- ============================================================
-- 2. Terminal (`1`) and Natural Numbers (`ℕ`) Presentations
-- ============================================================

/-- Structured representation of points of `1` (`topPure`) by `Unit` modulo `=`. -/
def terminalPresentation : PointPresentation topPure where
  Rep := Unit
  setoid := ⟨fun a b => a = b, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
  decode _ := bangPure topPure
  decode_eq_iff a b := by
    constructor
    · intro _
      cases a; cases b; rfl
    · intro _; rfl
  covers p := by
    rcases terminal_isTerminal topPure with ⟨t, ht⟩
    exact ⟨(), (ht (bangPure topPure)).trans (ht p).symm⟩

/-- Structured representation of points of `ℕ` (`natPure`) by literal `Nat` modulo `=`.
Covers every well-typed pure global Nat point without any core-fragment guard. -/
def natPresentation : PointPresentation natPure where
  Rep := Nat
  setoid := ⟨fun n m => n = m, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
  decode n := Quotient.mk (pureMorSetoid Ob.top Ob.nat) ⟨Mor.numeral n, Mor.numeral_isPure n⟩
  decode_eq_iff n m := by
    change pureHomTopNatEquiv.invFun n = pureHomTopNatEquiv.invFun m ↔ n = m
    constructor
    · intro h
      have h' := congrArg pureHomTopNatEquiv.toFun h
      rwa [pureHomTopNatEquiv.right_inv n, pureHomTopNatEquiv.right_inv m] at h'
    · intro h
      subst h
      rfl
  covers p := ⟨pureHomTopNatEquiv.toFun p, pureHomTopNatEquiv.left_inv p⟩

/-- Bridge from executable VM evaluation (`evalNat`) to `natPresentation.decode`:
whenever `evalNat` returns `n` on a pure point `pt`, `pure_eval_reflects` guarantees
existence of a pure syntactic equality derivation connecting `natPresentation.decode n`
with `pt` in `PureHom Ob.top Ob.nat` (distinct from emitting that derivation as data). -/
theorem natPresentation_decode_of_evalNat
    {pt : PureMor Ob.top Ob.nat} {fuel n : Nat}
    (heval : Protop.VM.evalNat fuel pt.1 = .ok n) :
    natPresentation.decode n = Quotient.mk (pureMorSetoid Ob.top Ob.nat) pt :=
  Quotient.sound (pureEq_symm (pure_eval_reflects pt.2 heval))

-- ============================================================
-- 3. Exponential Presentation (`B^A`)
-- ============================================================

section ZeroAxiomExpHelpers

/-- Syntactically transpose a pure open arrow `u : X ⟶ Y` to a pure point `1 ⟶ Y^X`. -/
def expDecodeMor {X Y : PureOb} (u : PureMor X.1 Y.1) : PureMor Ob.top (expPure Y X).1 :=
  ⟨Mor.curry (u.1 ∘ Mor.snd (X := Ob.top) (Y := X.1)),
    Mor.curry_isPure (Mor.comp_isPure u.2 (Mor.snd_isPure Ob.top_isPure X.2))⟩

/-- Syntactically evaluate a pure point `p : 1 ⟶ Y^X` to a pure open arrow `X ⟶ Y`. -/
def expEncodeMor {X Y : PureOb} (p : PureMor Ob.top (expPure Y X).1) : PureMor X.1 Y.1 :=
  ⟨Mor.eval ∘ Mor.pair (p.1 ∘ Mor.bang X.1) (Mor.id (X := X.1)),
    Mor.comp_isPure (Mor.eval_isPure X.2 Y.2)
      (Mor.pair_isPure (Mor.comp_isPure p.2 (Mor.bang_isPure X.2)) (Mor.id_isPure X.2))⟩

/-- Zero-axiom syntactic β-law `expEncodeMor (expDecodeMor u) ≅ u` with `isPure = true`. -/
theorem exp_beta_pure {X Y : PureOb} (u : PureMor X.1 Y.1) :
    PureEq (expEncodeMor (expDecodeMor u)).1 u.1 := by
  let body := u.1 ∘ Mor.snd (X := Ob.top) (Y := X.1)
  have hBody : body.isPure = Bool.true := Mor.comp_isPure u.2 (Mor.snd_isPure Ob.top_isPure X.2)
  let b := Mor.bang X.1
  have hb : b.isPure = Bool.true := Mor.bang_isPure X.2
  let i := Mor.id (X := X.1)
  have hi : i.isPure = Bool.true := Mor.id_isPure X.2
  let p1 : (Mor.eval ∘ Mor.pair (Mor.curry body ∘ b) i) ≅ (body ∘ Mor.pair b i) :=
    Protop.Proof.betaExp body b i
  have hp1 : p1.isPure = Bool.true := Proof.betaExp_isPure hBody hb hi
  let p2 : (body ∘ Mor.pair b i) ≅ (u.1 ∘ (Mor.snd ∘ Mor.pair b i)) :=
    Protop.Proof.ass u.1 Mor.snd (Mor.pair b i)
  have hp2 : p2.isPure = Bool.true :=
    Proof.ass_isPure u.2 (Mor.snd_isPure Ob.top_isPure X.2) (Mor.pair_isPure hb hi)
  let p3 : (u.1 ∘ (Mor.snd ∘ Mor.pair b i)) ≅ (u.1 ∘ i) :=
    Internal.Proof.compCongR u.1 (Protop.Proof.pair2 b i)
  have hp3 : p3.isPure = Bool.true :=
    Internal.Proof.compCongR_isPure u.2 (Proof.pair2_isPure hb hi)
  let p4 : (u.1 ∘ i) ≅ u.1 := Protop.Proof.rightId u.1
  have hp4 : p4.isPure = Bool.true := Proof.rightId_isPure u.2
  exact ⟨p1 ⟫ p2 ⟫ p3 ⟫ p4,
    Proof.trans_isPure hp1 (Proof.trans_isPure hp2 (Proof.trans_isPure hp3 hp4))⟩

/-- Zero-axiom syntactic η-law `expDecodeMor (expEncodeMor p) ≅ p` with `isPure = true`. -/
theorem exp_eta_pure {X Y : PureOb} (p : PureMor Ob.top (expPure Y X).1) :
    PureEq (expDecodeMor (expEncodeMor p)).1 p.1 := by
  let eMor := (expEncodeMor p).1
  have heMor : eMor.isPure = Bool.true := (expEncodeMor p).2
  let body := eMor ∘ Mor.snd (X := Ob.top) (Y := X.1)
  have hBody : body.isPure = Bool.true := Mor.comp_isPure heMor (Mor.snd_isPure Ob.top_isPure X.2)
  let sndM := Mor.snd (X := Ob.top) (Y := X.1)
  have hSndM : sndM.isPure = Bool.true := Mor.snd_isPure Ob.top_isPure X.2
  let fstM := Mor.fst (X := Ob.top) (Y := X.1)
  have hFstM : fstM.isPure = Bool.true := Mor.fst_isPure Ob.top_isPure X.2
  let pb := p.1 ∘ Mor.bang X.1
  have hpb : pb.isPure = Bool.true := Mor.comp_isPure p.2 (Mor.bang_isPure X.2)
  let idX := Mor.id (X := X.1)
  have hIdX : idX.isPure = Bool.true := Mor.id_isPure X.2
  let pairM := Mor.pair pb idX
  have hPairM : pairM.isPure = Bool.true := Mor.pair_isPure hpb hIdX
  let q1 : Mor.uncurry (Mor.curry body) ≅ body :=
    Internal.Proof.uncurryCurry body
  have hq1 : q1.isPure = Bool.true := Internal.Proof.uncurryCurry_isPure hBody
  let q2 : body ≅ (Mor.eval ∘ (pairM ∘ sndM)) :=
    Protop.Proof.ass Mor.eval pairM sndM
  have hq2 : q2.isPure = Bool.true :=
    Proof.ass_isPure (Mor.eval_isPure X.2 Y.2) hPairM hSndM
  let qTerm : (Mor.bang X.1 ∘ sndM) ≅ fstM :=
    Protop.Proof.term (Mor.bang X.1 ∘ sndM) fstM
  have hqTerm : qTerm.isPure = Bool.true :=
    Proof.term_isPure (Mor.comp_isPure (Mor.bang_isPure X.2) hSndM) hFstM
  let qFst : (pb ∘ sndM) ≅ (p.1 ∘ fstM) :=
    Protop.Proof.ass p.1 (Mor.bang X.1) sndM ⟫ Internal.Proof.compCongR p.1 qTerm
  have hqFst : qFst.isPure = Bool.true :=
    Proof.trans_isPure (Proof.ass_isPure p.2 (Mor.bang_isPure X.2) hSndM)
      (Internal.Proof.compCongR_isPure p.2 hqTerm)
  let qSnd : (idX ∘ sndM) ≅ sndM := Protop.Proof.leftId sndM
  have hqSnd : qSnd.isPure = Bool.true := Proof.leftId_isPure hSndM
  let q3 : (Mor.eval ∘ (pairM ∘ sndM)) ≅ Mor.uncurry p.1 :=
    Internal.Proof.compCongR Mor.eval
      (Protop.Proof.pairComp pb idX sndM ⟫ Protop.Proof.pairCong qFst qSnd)
  have hq3 : q3.isPure = Bool.true :=
    Internal.Proof.compCongR_isPure (Mor.eval_isPure X.2 Y.2)
      (Proof.trans_isPure (Proof.pairComp_isPure hpb hIdX hSndM) (Proof.pairCong_isPure hqFst hqSnd))
  let qAll : Mor.uncurry (expDecodeMor (expEncodeMor p)).1 ≅ Mor.uncurry p.1 :=
    q1 ⟫ q2 ⟫ q3
  have hqAll : qAll.isPure = Bool.true :=
    Proof.trans_isPure hq1 (Proof.trans_isPure hq2 hq3)
  exact ⟨Internal.Proof.curryExt qAll, Internal.Proof.curryExt_isPure hqAll⟩

end ZeroAxiomExpHelpers

/-- Decoding `PureMor X.1 Y.1 → Point (expPure Y X)` by currying. -/
def expDecode {X Y : PureOb} (u : PureMor X.1 Y.1) : Point (expPure Y X) :=
  Quotient.mk (pureMorSetoid Ob.top (expPure Y X).1) (expDecodeMor u)

/-- Structured representation of points of `Y^X` (`expPure Y X`) by open pure syntactic
arrows `PureMor X.1 Y.1` modulo `PureEq`, with no open-body normalization condition. -/
def expPresentation (X Y : PureOb) : PointPresentation (expPure Y X) where
  Rep := PureMor X.1 Y.1
  setoid := pureMorSetoid X.1 Y.1
  decode := expDecode
  decode_eq_iff u v := by
    dsimp only [expDecode]
    constructor
    · intro h
      rcases Quotient.exact h with ⟨p, hp⟩
      let hComp : PureEq (expEncodeMor (expDecodeMor u)).1 (expEncodeMor (expDecodeMor v)).1 := by
        let q : (Mor.eval ∘ Mor.pair ((expDecodeMor u).1 ∘ Mor.bang X.1) (Mor.id (X := X.1))) ≅
                (Mor.eval ∘ Mor.pair ((expDecodeMor v).1 ∘ Mor.bang X.1) (Mor.id (X := X.1))) :=
          Internal.Proof.compCongR Mor.eval
            (Protop.Proof.pairCong
              (Internal.Proof.compCongL p (Mor.bang X.1))
              (Protop.Proof.refl (Mor.id (X := X.1))))
        have hq : q.isPure = Bool.true :=
          Internal.Proof.compCongR_isPure (Mor.eval_isPure X.2 Y.2)
            (Proof.pairCong_isPure
              (Internal.Proof.compCongL_isPure hp (Mor.bang_isPure X.2))
              (Proof.refl_isPure (Mor.id_isPure X.2)))
        exact ⟨q, hq⟩
      exact pureEq_trans (pureEq_symm (exp_beta_pure u)) (pureEq_trans hComp (exp_beta_pure v))
    · intro h
      rcases h with ⟨p, hp⟩
      let pBody : (u.1 ∘ Mor.snd (X := Ob.top) (Y := X.1)) ≅ (v.1 ∘ Mor.snd (X := Ob.top) (Y := X.1)) :=
        Internal.Proof.compCongL p (Mor.snd (X := Ob.top) (Y := X.1))
      have hpBody : pBody.isPure = Bool.true :=
        Internal.Proof.compCongL_isPure hp (Mor.snd_isPure Ob.top_isPure X.2)
      let pCurry := Internal.Proof.curryCong pBody
      have hpCurry := Internal.Proof.curryCong_isPure hpBody
      exact pureEq_sound (X := topPure) (Y := expPure Y X)
        (f := expDecodeMor u) (g := expDecodeMor v) pCurry hpCurry
  covers p := by
    dsimp only [expDecode]
    refine Quotient.inductionOn p fun p₀ => ?_
    exact ⟨expEncodeMor p₀, Quotient.sound (exp_eta_pure p₀)⟩

-- ============================================================
-- 4. Truth Values / Subterminal Presentation (`Ω`)
-- ============================================================

/-- Pure syntactic subterminal representative: an object `U : PureOb` whose
unique terminal arrow `U → 1` satisfies full categorical monicity `IsMono`. -/
structure SubterminalRep : Type where
  obj : PureOb
  mono : IsMono (C := pureCat) (bangPure obj)

/-- Independently specified equivalence relation on subterminal representatives:
existence of a pure isomorphism over `1`. -/
def SubterminalRel (r s : SubterminalRep) : Prop :=
  ∃ e : Iso (C := pureCat) r.obj s.obj,
    pureCat.comp (bangPure s.obj) e.hom = bangPure r.obj

instance SubterminalRep.setoid : Setoid SubterminalRep where
  r := SubterminalRel
  iseqv :=
    { refl := fun r => ⟨Iso.refl (C := pureCat) r.obj, pureCat.comp_id (bangPure r.obj)⟩
      symm := fun {r s} ⟨e, he⟩ => by
        refine ⟨Iso.symm e, ?_⟩
        calc
          pureCat.comp (bangPure r.obj) e.inv
            = pureCat.comp (pureCat.comp (bangPure s.obj) e.hom) e.inv := by rw [he]
          _ = pureCat.comp (bangPure s.obj) (pureCat.comp e.hom e.inv) := pureCat.assoc _ _ _
          _ = bangPure s.obj := by rw [e.inv_hom, pureCat.comp_id]
      trans := fun {r s t} ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ => by
        refine ⟨Iso.trans e₁ e₂, ?_⟩
        calc
          pureCat.comp (bangPure t.obj) (pureCat.comp e₂.hom e₁.hom)
            = pureCat.comp (pureCat.comp (bangPure t.obj) e₂.hom) e₁.hom :=
              (pureCat.assoc _ _ _).symm
          _ = pureCat.comp (bangPure s.obj) e₁.hom := by rw [he₂]
          _ = bangPure r.obj := he₁ }

/-- Full subterminality (`IsMono (bangPure U)`) is equivalent to all parallel
pure arrows `Z ⟶ U` agreeing for every domain `Z`. -/
theorem subterminal_iff_parallel_eq (U : PureOb) :
    IsMono (C := pureCat) (bangPure U) ↔
      ∀ {Z : PureOb} (a b : pureCat.Hom Z U), a = b := by
  constructor
  · intro hm Z a b
    rcases terminal_isTerminal Z with ⟨_, ht⟩
    have hCompEq : pureCat.comp (bangPure U) a = pureCat.comp (bangPure U) b :=
      (ht _).trans (ht _).symm
    exact hm hCompEq
  · intro hPar Z a b _
    exact hPar a b

/-- Negative check: `ℕ` (`natPure`) is not subterminal, since `0 ≠ 1` gives two
distinct global points `1 ⟶ ℕ`. -/
theorem natPure_not_subterminal : ¬ IsMono (C := pureCat) (bangPure natPure) := by
  intro hm
  have hEq := (subterminal_iff_parallel_eq natPure).mp hm
    (natPresentation.decode (0 : Nat)) (natPresentation.decode (1 : Nat))
  have hNum : (0 : Nat) = 1 := (natPresentation.decode_eq_iff (0 : Nat) (1 : Nat)).mp hEq
  exact Nat.zero_ne_one hNum

/-- Characteristic global point `1 ⟶ Ω` classifying a subterminal representative `r`. -/
noncomputable def subterminalChar (r : SubterminalRep) : Point omegaPure :=
  Classical.choose (classifier_isSubobjectClassifier.2 (bangPure r.obj) r.mono)

theorem subterminalChar_isPullback (r : SubterminalRep) :
    IsPullback (C := pureCat)
      (subterminalChar r) truePure (bangPure r.obj) (bangPure r.obj) := by
  rcases (Classical.choose_spec (classifier_isSubobjectClassifier.2 (bangPure r.obj) r.mono)).1 with
    ⟨b, hpb⟩
  rcases terminal_isTerminal r.obj with ⟨_, ht⟩
  have hb : b = bangPure r.obj := (ht b).trans (ht (bangPure r.obj)).symm
  simpa [hb] using hpb

theorem subterminalChar_unique {r : SubterminalRep}
    {χ' : Point omegaPure} {bang' : pureCat.Hom r.obj topPure}
    (hpb : IsPullback (C := pureCat) χ' truePure (bangPure r.obj) bang') :
    χ' = subterminalChar r :=
  (Classical.choose_spec (classifier_isSubobjectClassifier.2 (bangPure r.obj) r.mono)).2 χ' bang' hpb

/-- Zero-axiom syntactic truth fiber `1 ×_Ω 1 = Comp φ` of a pure truth point `φ₀`. -/
def truthFiberObj (φ₀ : PureMor Ob.top Ob.omega) : PureOb :=
  ⟨Comp φ₀.1, Comp_isPure φ₀.2⟩

theorem truthFiber_isPullback (φ₀ : PureMor Ob.top Ob.omega) :
    IsPullback (C := pureCat)
      (Quotient.mk (pureMorSetoid topPure.1 omegaPure.1) (φ₀ : PureMor topPure.1 omegaPure.1))
      truePure
      (bangPure (truthFiberObj φ₀))
      (bangPure (truthFiberObj φ₀)) := by
  let φPure : PureMor topPure.1 omegaPure.1 := φ₀
  let trueMor : PureMor topPure.1 omegaPure.1 := ⟨Mor.true, Mor.true_isPure⟩
  have hpb := pullback_of_rep_isPullback (X := topPure) (Y := topPure) (S := omegaPure)
    φPure trueMor
  rcases terminal_isTerminal (truthFiberObj φ₀) with ⟨_, ht⟩
  have h1 : pi1Pure (X := topPure) (Y := topPure) (S := omegaPure) φPure trueMor =
      bangPure (truthFiberObj φ₀) :=
    (ht _).trans (ht _).symm
  have h2 : pi2Pure (X := topPure) (Y := topPure) (S := omegaPure) φPure trueMor =
      bangPure (truthFiberObj φ₀) :=
    (ht _).trans (ht _).symm
  change IsPullback (C := pureCat)
    (Quotient.mk (pureMorSetoid topPure.1 omegaPure.1) φPure) truePure
    (pi1Pure (X := topPure) (Y := topPure) (S := omegaPure) φPure trueMor)
    (pi2Pure (X := topPure) (Y := topPure) (S := omegaPure) φPure trueMor) at hpb
  rwa [h1, h2] at hpb

theorem truthFiber_mono (φ₀ : PureMor Ob.top Ob.omega) :
    IsMono (C := pureCat) (bangPure (truthFiberObj φ₀)) :=
  isPullback_mono_left (truthFiber_isPullback φ₀)
    (isMono_of_terminal_dom terminal_isTerminal truePure)

/-- Encode a pure truth point `φ₀ : 1 ⟶ Ω` as its syntactic truth-fiber subterminal. -/
def truthFiberRep (φ₀ : PureMor Ob.top Ob.omega) : SubterminalRep where
  obj := truthFiberObj φ₀
  mono := truthFiber_mono φ₀

/-- First inverse law for `Ω`: classifying the truth fiber of `φ` recovers `φ`. -/
theorem subterminalChar_truthFiber (φ₀ : PureMor Ob.top Ob.omega) :
    subterminalChar (truthFiberRep φ₀) = Quotient.mk (pureMorSetoid Ob.top Ob.omega) φ₀ :=
  (subterminalChar_unique (r := truthFiberRep φ₀) (truthFiber_isPullback φ₀)).symm

/-- Exactness of subterminal isomorphism over `1`: two subterminal objects have the same
characteristic point iff they are isomorphic over `1`. -/
theorem subterminalChar_eq_iff (r s : SubterminalRep) :
    subterminalChar r = subterminalChar s ↔ SubterminalRel r s := by
  constructor
  · intro hEq
    have hpbR := subterminalChar_isPullback r
    rw [hEq] at hpbR
    rcases isPullback_unique_iso (C := pureCat) hpbR (subterminalChar_isPullback s) with
      ⟨e, he1, _, _⟩
    exact ⟨e, he1⟩
  · intro ⟨e, he⟩
    have hpbIso := isPullback_of_iso (subterminalChar_isPullback s) e.symm
    change IsPullback (C := pureCat) (subterminalChar s) truePure
      (pureCat.comp (bangPure s.obj) e.hom) (pureCat.comp (bangPure s.obj) e.hom) at hpbIso
    rw [he] at hpbIso
    exact (subterminalChar_unique (r := r) hpbIso).symm

/-- Second inverse law for `Ω`: the truth fiber of `subterminalChar r` is purely
isomorphic to `r` over `1`. -/
theorem truthFiber_subterminalChar_rel (r : SubterminalRep)
    (φ₀ : PureMor Ob.top Ob.omega)
    (hφ : Quotient.mk (pureMorSetoid Ob.top Ob.omega) φ₀ = subterminalChar r) :
    SubterminalRel r (truthFiberRep φ₀) :=
  (subterminalChar_eq_iff r (truthFiberRep φ₀)).mp
    (hφ.symm.trans (subterminalChar_truthFiber φ₀).symm)

/-- Structured representation of points of `Ω` (`omegaPure`) by categorical subterminal
pure objects modulo pure isomorphism over `1` (`SubterminalRel`). -/
noncomputable def omegaPresentation : PointPresentation omegaPure where
  Rep := SubterminalRep
  setoid := SubterminalRep.setoid
  decode := subterminalChar
  decode_eq_iff := fun a b => by exact subterminalChar_eq_iff a b
  covers p := by
    refine Quotient.inductionOn p fun φ₀ => ?_
    exact ⟨truthFiberRep φ₀, subterminalChar_truthFiber φ₀⟩

-- ============================================================
-- 5. Pullback Presentation (`A ×_S B`)
-- ============================================================

/-- Structured representative for a point of a pullback `f : X → S`, `g : Y → S`:
component representatives `fst : PA.Rep`, `snd : PB.Rep` plus compatibility `f ∘ decode fst = g ∘ decode snd`
in the pure syntax quotient `PureHom` (requiring no presentation of `S`). -/
structure PullbackRep {X Y S : PureOb}
    (f : pureCat.Hom X S) (g : pureCat.Hom Y S)
    (PA : PointPresentation X) (PB : PointPresentation Y) : Type where
  fst : PA.Rep
  snd : PB.Rep
  compat : pureCat.comp f (PA.decode fst) = pureCat.comp g (PB.decode snd)

/-- Componentwise equivalence on `PullbackRep`, strictly ignoring `compat` witnesses. -/
def PullbackRep.setoid {X Y S : PureOb}
    (f : pureCat.Hom X S) (g : pureCat.Hom Y S)
    (PA : PointPresentation X) (PB : PointPresentation Y) :
    Setoid (PullbackRep f g PA PB) where
  r a b := PA.setoid.r a.fst b.fst ∧ PB.setoid.r a.snd b.snd
  iseqv :=
    { refl := fun a => ⟨PA.setoid.iseqv.refl a.fst, PB.setoid.iseqv.refl a.snd⟩
      symm := fun h => ⟨PA.setoid.iseqv.symm h.1, PB.setoid.iseqv.symm h.2⟩
      trans := fun h₁ h₂ => ⟨PA.setoid.iseqv.trans h₁.1 h₂.1, PB.setoid.iseqv.trans h₁.2 h₂.2⟩ }

noncomputable def pullbackDecode {X Y S P : PureOb}
    {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P X} {π₂ : pureCat.Hom P Y}
    (hpb : IsPullback (C := pureCat) f g π₁ π₂)
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : PullbackRep f g PA PB) : Point P :=
  Classical.choose (hpb.2 (PA.decode r.fst) (PB.decode r.snd) r.compat)

theorem pullbackDecode_proj1 {X Y S P : PureOb}
    {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P X} {π₂ : pureCat.Hom P Y}
    (hpb : IsPullback (C := pureCat) f g π₁ π₂)
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : PullbackRep f g PA PB) :
    pureCat.comp π₁ (pullbackDecode hpb PA PB r) = PA.decode r.fst :=
  (Classical.choose_spec (hpb.2 (PA.decode r.fst) (PB.decode r.snd) r.compat)).1.1

theorem pullbackDecode_proj2 {X Y S P : PureOb}
    {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P X} {π₂ : pureCat.Hom P Y}
    (hpb : IsPullback (C := pureCat) f g π₁ π₂)
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : PullbackRep f g PA PB) :
    pureCat.comp π₂ (pullbackDecode hpb PA PB r) = PB.decode r.snd :=
  (Classical.choose_spec (hpb.2 (PA.decode r.fst) (PB.decode r.snd) r.compat)).1.2

theorem pullbackDecode_unique {X Y S P : PureOb}
    {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P X} {π₂ : pureCat.Hom P Y}
    (hpb : IsPullback (C := pureCat) f g π₁ π₂)
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : PullbackRep f g PA PB) (h' : Point P)
    (h1 : pureCat.comp π₁ h' = PA.decode r.fst)
    (h2 : pureCat.comp π₂ h' = PB.decode r.snd) :
    h' = pullbackDecode hpb PA PB r :=
  (Classical.choose_spec (hpb.2 (PA.decode r.fst) (PB.decode r.snd) r.compat)).2 h' h1 h2

/-- Generic pullback `PointPresentation` constructor for any pullback cone `(P, π₁, π₂)` of `f, g`
from component presentations `PA` and `PB`. -/
noncomputable def pullbackPresentation {X Y S P : PureOb}
    {f : pureCat.Hom X S} {g : pureCat.Hom Y S}
    {π₁ : pureCat.Hom P X} {π₂ : pureCat.Hom P Y}
    (hpb : IsPullback (C := pureCat) f g π₁ π₂)
    (PA : PointPresentation X) (PB : PointPresentation Y) : PointPresentation P where
  Rep := PullbackRep f g PA PB
  setoid := PullbackRep.setoid f g PA PB
  decode := pullbackDecode hpb PA PB
  decode_eq_iff a b := by
    constructor
    · intro hEq
      have h1 : PA.decode a.fst = PA.decode b.fst := by
        calc
          PA.decode a.fst = pureCat.comp π₁ (pullbackDecode hpb PA PB a) :=
            (pullbackDecode_proj1 hpb PA PB a).symm
          _ = pureCat.comp π₁ (pullbackDecode hpb PA PB b) := by rw [hEq]
          _ = PA.decode b.fst := pullbackDecode_proj1 hpb PA PB b
      have h2 : PB.decode a.snd = PB.decode b.snd := by
        calc
          PB.decode a.snd = pureCat.comp π₂ (pullbackDecode hpb PA PB a) :=
            (pullbackDecode_proj2 hpb PA PB a).symm
          _ = pureCat.comp π₂ (pullbackDecode hpb PA PB b) := by rw [hEq]
          _ = PB.decode b.snd := pullbackDecode_proj2 hpb PA PB b
      exact ⟨(PA.decode_eq_iff a.fst b.fst).mp h1, (PB.decode_eq_iff a.snd b.snd).mp h2⟩
    · intro ⟨h1, h2⟩
      have hD1 : PA.decode b.fst = PA.decode a.fst := ((PA.decode_eq_iff a.fst b.fst).mpr h1).symm
      have hD2 : PB.decode b.snd = PB.decode a.snd := ((PB.decode_eq_iff a.snd b.snd).mpr h2).symm
      exact (pullbackDecode_unique hpb PA PB a (pullbackDecode hpb PA PB b)
        ((pullbackDecode_proj1 hpb PA PB b).trans hD1)
        ((pullbackDecode_proj2 hpb PA PB b).trans hD2)).symm
  covers p := by
    rcases PA.covers (pureCat.comp π₁ p) with ⟨a, ha⟩
    rcases PB.covers (pureCat.comp π₂ p) with ⟨b, hb⟩
    have hCompat : pureCat.comp f (PA.decode a) = pureCat.comp g (PB.decode b) := by
      calc
        pureCat.comp f (PA.decode a) = pureCat.comp f (pureCat.comp π₁ p) := by rw [ha]
        _ = pureCat.comp (pureCat.comp f π₁) p := (pureCat.assoc f π₁ p).symm
        _ = pureCat.comp (pureCat.comp g π₂) p := by rw [hpb.1]
        _ = pureCat.comp g (pureCat.comp π₂ p) := pureCat.assoc g π₂ p
        _ = pureCat.comp g (PB.decode b) := by rw [hb]
    let r : PullbackRep f g PA PB := ⟨a, b, hCompat⟩
    exact ⟨r, (pullbackDecode_unique hpb PA PB r p ha.symm hb.symm).symm⟩

-- ============================================================
-- 6. Target-Syntax Recursion & Uniform Representation Theorem
-- ============================================================

private theorem wfOb_fib_inv {X Y S : RawOb} {f g : RawMor} (h : WfOb (.fib X Y S f g)) :
    WfOb X ∧ WfOb Y ∧ WfOb S ∧ WfMor f X S ∧ WfMor g Y S := by
  cases h with
  | fib hX hY hS hf hg => exact ⟨hX, hY, hS, hf, hg⟩

private theorem wfOb_exp_inv {Y X : RawOb} (h : WfOb (.exp Y X)) :
    WfOb Y ∧ WfOb X := by
  cases h with
  | exp hY hX => exact ⟨hY, hX⟩

private theorem bool_and_left_rep : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right_rep : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem rawOb_fib_isPure_inv {X Y S : RawOb} {f g : RawMor}
    (h : (RawOb.fib X Y S f g).isPure = true) :
    X.isPure = true ∧ Y.isPure = true ∧ S.isPure = true ∧ f.isPure = true ∧ g.isPure = true := by
  change (X.isPure && Y.isPure && S.isPure && f.isPure && g.isPure) = true at h
  exact ⟨bool_and_left_rep (bool_and_left_rep (bool_and_left_rep (bool_and_left_rep h))),
    bool_and_right_rep (bool_and_left_rep (bool_and_left_rep (bool_and_left_rep h))),
    bool_and_right_rep (bool_and_left_rep (bool_and_left_rep h)),
    bool_and_right_rep (bool_and_left_rep h),
    bool_and_right_rep h⟩

private theorem rawOb_exp_isPure_inv {Y X : RawOb}
    (h : (RawOb.exp Y X).isPure = true) :
    Y.isPure = true ∧ X.isPure = true := by
  change (Y.isPure && X.isPure) = true at h
  exact ⟨bool_and_left_rep h, bool_and_right_rep h⟩

private theorem pureOb_ofRaw_eq (X : PureOb) :
    (⟨Ob.ofRaw X.1.raw X.1.wf, X.2⟩ : PureOb) = X :=
  PureOb.ext_raw rfl

/-- Target-syntax recursive construction of `PointPresentation` on `RawOb`.
Terminates structurally on the target raw object syntax: only `.fib` recurses on its
component objects `Xr` and `Yr`; `.top`, `.nat`, `.omega`, and `.exp` terminate immediately. -/
noncomputable def representationRaw :
    (r : RawOb) → (hWf : WfOb r) → (hPure : r.isPure = true) →
      PointPresentation ⟨Ob.ofRaw r hWf, hPure⟩
  | .top, hWf, hPure =>
    have hEq : topPure = ⟨Ob.ofRaw .top hWf, hPure⟩ := PureOb.ext_raw rfl
    terminalPresentation.transport hEq
  | .nat, hWf, hPure =>
    have hEq : natPure = ⟨Ob.ofRaw .nat hWf, hPure⟩ := PureOb.ext_raw rfl
    natPresentation.transport hEq
  | .omega, hWf, hPure =>
    have hEq : omegaPure = ⟨Ob.ofRaw .omega hWf, hPure⟩ := PureOb.ext_raw rfl
    omegaPresentation.transport hEq
  | .exp Yr Xr, hWf, hPure =>
    let hObs := wfOb_exp_inv hWf
    let hP := rawOb_exp_isPure_inv hPure
    let X₀ : PureOb := ⟨Ob.ofRaw Xr hObs.2, hP.2⟩
    let Y₀ : PureOb := ⟨Ob.ofRaw Yr hObs.1, hP.1⟩
    have hEq : expPure Y₀ X₀ = ⟨Ob.ofRaw (.exp Yr Xr) hWf, hPure⟩ := PureOb.ext_raw rfl
    (expPresentation X₀ Y₀).transport hEq
  | .fib Xr Yr Sr fr gr, hWf, hPure =>
    let hObs := wfOb_fib_inv hWf
    let hP := rawOb_fib_isPure_inv hPure
    let X₀ : PureOb := ⟨Ob.ofRaw Xr hObs.1, hP.1⟩
    let Y₀ : PureOb := ⟨Ob.ofRaw Yr hObs.2.1, hP.2.1⟩
    let S₀ : PureOb := ⟨Ob.ofRaw Sr hObs.2.2.1, hP.2.2.1⟩
    let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw fr hObs.2.2.2.1, hP.2.2.2.1⟩
    let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw gr hObs.2.2.2.2, hP.2.2.2.2⟩
    let PA := representationRaw Xr hObs.1 hP.1
    let PB := representationRaw Yr hObs.2.1 hP.2.1
    have hEq : fibPure f₀ g₀ = ⟨Ob.ofRaw (.fib Xr Yr Sr fr gr) hWf, hPure⟩ := PureOb.ext_raw rfl
    (pullbackPresentation (pullback_of_rep_isPullback f₀ g₀) PA PB).transport hEq

/-- Uniform structured point presentation for every pure syntactic Protop object `X`. -/
noncomputable def representation (X : PureOb) : PointPresentation X :=
  (representationRaw X.1.raw X.1.wf X.2).transport (pureOb_ofRaw_eq X)

/-- Uniform Representation Theorem: for every pure object `X : PureOb`,
`Quotient (representation X).setoid ≃ PureHom Ob.top X.1`. -/
noncomputable def pointRepresentationEquiv (X : PureOb) :
    Equiv (Quotient (representation X).setoid) (Point X) :=
  (representation X).equiv

/-- Representative-level surjectivity for every pure object `X : PureOb`. -/
theorem pointRepresentation_covers (X : PureOb) (p : PureMor Ob.top X.1) :
    ∃ a : (representation X).Rep,
      (representation X).decode a = Quotient.mk (pureMorSetoid Ob.top X.1) p :=
  (representation X).covers_mor p

private theorem pureHom_mk_heq {X₁ Y₁ X₂ Y₂ : PureOb}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {f₁ : PureMor X₁.1 Y₁.1} {f₂ : PureMor X₂.1 Y₂.1}
    (hRaw : f₁.1.raw = f₂.1.raw) :
    HEq (Quotient.mk (pureMorSetoid X₁.1 Y₁.1) f₁)
        (Quotient.mk (pureMorSetoid X₂.1 Y₂.1) f₂) := by
  subst hX; subst hY
  exact heq_of_eq (pureHom_eq_of_raw_eq hRaw)

private theorem expPresentation_transport
    {X₀ Y₀ X Y : PureOb} (hX : X₀ = X) (hY : Y₀ = Y)
    (hE : expPure Y₀ X₀ = expPure Y X) :
    (expPresentation X₀ Y₀).transport hE = expPresentation X Y := by
  subst hX; subst hY
  exact PointPresentation.transport_rfl _

private theorem pullbackPresentation_heq
    {X₁ Y₁ S₁ P₁ X₂ Y₂ S₂ P₂ : PureOb}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hS : S₁ = S₂) (hP : P₁ = P₂)
    {f₁ : pureCat.Hom X₁ S₁} {g₁ : pureCat.Hom Y₁ S₁}
    {π₁₁ : pureCat.Hom P₁ X₁} {π₂₁ : pureCat.Hom P₁ Y₁}
    {hpb₁ : IsPullback (C := pureCat) f₁ g₁ π₁₁ π₂₁}
    {f₂ : pureCat.Hom X₂ S₂} {g₂ : pureCat.Hom Y₂ S₂}
    {π₁₂ : pureCat.Hom P₂ X₂} {π₂₂ : pureCat.Hom P₂ Y₂}
    {hpb₂ : IsPullback (C := pureCat) f₂ g₂ π₁₂ π₂₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (hπ₁ : HEq π₁₁ π₁₂) (hπ₂ : HEq π₂₁ π₂₂)
    {PA₁ : PointPresentation X₁} {PA₂ : PointPresentation X₂} (hPA : HEq PA₁ PA₂)
    {PB₁ : PointPresentation Y₁} {PB₂ : PointPresentation Y₂} (hPB : HEq PB₁ PB₂) :
    (pullbackPresentation hpb₁ PA₁ PB₁).transport hP =
      pullbackPresentation hpb₂ PA₂ PB₂ := by
  subst hX; subst hY; subst hS; subst hP
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hπ₁
  cases eq_of_heq hπ₂
  cases eq_of_heq hPA
  cases eq_of_heq hPB
  exact PointPresentation.transport_rfl _

private theorem representation_eq_of_raw {X : PureOb} {r : RawOb}
    (hr : X.1.raw = r) (hWf : WfOb r) (hPure : r.isPure = true) :
    representation X =
      (representationRaw r hWf hPure).transport
        (PureOb.ext_raw hr.symm : (⟨Ob.ofRaw r hWf, hPure⟩ : PureOb) = X) := by
  subst hr
  rfl

private theorem representationRaw_top (hWf : WfOb .top) (hPure : RawOb.top.isPure = true) :
    representationRaw .top hWf hPure = terminalPresentation.transport (PureOb.ext_raw rfl) :=
  rfl

private theorem representationRaw_nat (hWf : WfOb .nat) (hPure : RawOb.nat.isPure = true) :
    representationRaw .nat hWf hPure = natPresentation.transport (PureOb.ext_raw rfl) :=
  rfl

private theorem representationRaw_omega (hWf : WfOb .omega) (hPure : RawOb.omega.isPure = true) :
    representationRaw .omega hWf hPure = omegaPresentation.transport (PureOb.ext_raw rfl) :=
  rfl

private theorem representationRaw_exp (Yr Xr : RawOb)
    (hWf : WfOb (.exp Yr Xr)) (hPure : (RawOb.exp Yr Xr).isPure = true) :
    representationRaw (.exp Yr Xr) hWf hPure =
      (expPresentation
        ⟨Ob.ofRaw Xr (wfOb_exp_inv hWf).2, (rawOb_exp_isPure_inv hPure).2⟩
        ⟨Ob.ofRaw Yr (wfOb_exp_inv hWf).1, (rawOb_exp_isPure_inv hPure).1⟩).transport
        (PureOb.ext_raw rfl) :=
  rfl

private theorem representationRaw_fib (Xr Yr Sr : RawOb) (fr gr : RawMor)
    (hWf : WfOb (.fib Xr Yr Sr fr gr)) (hPure : (RawOb.fib Xr Yr Sr fr gr).isPure = true) :
    representationRaw (.fib Xr Yr Sr fr gr) hWf hPure =
      let hObs := wfOb_fib_inv hWf
      let hP := rawOb_fib_isPure_inv hPure
      let X₀ : PureOb := ⟨Ob.ofRaw Xr hObs.1, hP.1⟩
      let Y₀ : PureOb := ⟨Ob.ofRaw Yr hObs.2.1, hP.2.1⟩
      let S₀ : PureOb := ⟨Ob.ofRaw Sr hObs.2.2.1, hP.2.2.1⟩
      let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw fr hObs.2.2.2.1, hP.2.2.2.1⟩
      let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw gr hObs.2.2.2.2, hP.2.2.2.2⟩
      let PA := representationRaw Xr hObs.1 hP.1
      let PB := representationRaw Yr hObs.2.1 hP.2.1
      have hEq : fibPure f₀ g₀ = ⟨Ob.ofRaw (.fib Xr Yr Sr fr gr) hWf, hPure⟩ := PureOb.ext_raw rfl
      (pullbackPresentation (pullback_of_rep_isPullback f₀ g₀) PA PB).transport hEq :=
  rfl

/-- Shape equation 1: `representation topPure = terminalPresentation`. -/
theorem representation_top : representation topPure = terminalPresentation := by
  have hRep := representation_eq_of_raw (X := topPure) (r := .top) rfl topPure.1.wf topPure.2
  rw [representationRaw_top] at hRep
  exact hRep.trans
    ((PointPresentation.transport_trans _ _ terminalPresentation).trans
      (PointPresentation.transport_rfl terminalPresentation))

/-- Shape equation 2: `representation natPure = natPresentation`. -/
theorem representation_nat : representation natPure = natPresentation := by
  have hRep := representation_eq_of_raw (X := natPure) (r := .nat) rfl natPure.1.wf natPure.2
  rw [representationRaw_nat] at hRep
  exact hRep.trans
    ((PointPresentation.transport_trans _ _ natPresentation).trans
      (PointPresentation.transport_rfl natPresentation))

/-- Shape equation 3: `representation omegaPure = omegaPresentation`. -/
theorem representation_omega : representation omegaPure = omegaPresentation := by
  have hRep := representation_eq_of_raw (X := omegaPure) (r := .omega) rfl omegaPure.1.wf omegaPure.2
  rw [representationRaw_omega] at hRep
  exact hRep.trans
    ((PointPresentation.transport_trans _ _ omegaPresentation).trans
      (PointPresentation.transport_rfl omegaPresentation))

/-- Shape equation 4: `representation (expPure Y X) = expPresentation X Y`. -/
theorem representation_exp (Y X : PureOb) :
    representation (expPure Y X) = expPresentation X Y := by
  let hObs := wfOb_exp_inv (expPure Y X).1.wf
  let hP := rawOb_exp_isPure_inv (expPure Y X).2
  let X₀ : PureOb := ⟨Ob.ofRaw X.1.raw hObs.2, hP.2⟩
  let Y₀ : PureOb := ⟨Ob.ofRaw Y.1.raw hObs.1, hP.1⟩
  have hX : X₀ = X := PureOb.ext_raw rfl
  have hY : Y₀ = Y := PureOb.ext_raw rfl
  have hRep := representation_eq_of_raw (X := expPure Y X) (r := .exp Y.1.raw X.1.raw)
    rfl (expPure Y X).1.wf (expPure Y X).2
  rw [representationRaw_exp] at hRep
  exact hRep.trans
    ((PointPresentation.transport_trans _ _ (expPresentation X₀ Y₀)).trans
      (expPresentation_transport hX hY _))

/-- Shape equation 5: `representation (fibPure f g) = pullbackPresentation ... (representation X) (representation Y)`. -/
theorem representation_fib {X Y S : PureOb}
    (f : PureMor X.1 S.1) (g : PureMor Y.1 S.1) :
    representation (fibPure f g) =
      pullbackPresentation (pullback_of_rep_isPullback f g)
        (representation X) (representation Y) := by
  let hObs := wfOb_fib_inv (fibPure f g).1.wf
  let hP := rawOb_fib_isPure_inv (fibPure f g).2
  let X₀ : PureOb := ⟨Ob.ofRaw X.1.raw hObs.1, hP.1⟩
  let Y₀ : PureOb := ⟨Ob.ofRaw Y.1.raw hObs.2.1, hP.2.1⟩
  let S₀ : PureOb := ⟨Ob.ofRaw S.1.raw hObs.2.2.1, hP.2.2.1⟩
  let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw f.1.raw hObs.2.2.2.1, hP.2.2.2.1⟩
  let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw g.1.raw hObs.2.2.2.2, hP.2.2.2.2⟩
  have hX : X₀ = X := PureOb.ext_raw rfl
  have hY : Y₀ = Y := PureOb.ext_raw rfl
  have hS : S₀ = S := PureOb.ext_raw rfl
  have hF : fibPure f₀ g₀ = fibPure f g := PureOb.ext_raw rfl
  let PA₀ := representationRaw X.1.raw hObs.1 hP.1
  let PB₀ := representationRaw Y.1.raw hObs.2.1 hP.2.1
  have hPA : HEq PA₀ (representation X) := by
    dsimp only [representation]
    exact PointPresentation.transport_heq (pureOb_ofRaw_eq X) PA₀
  have hPB : HEq PB₀ (representation Y) := by
    dsimp only [representation]
    exact PointPresentation.transport_heq (pureOb_ofRaw_eq Y) PB₀
  have hf : HEq (Quotient.mk (pureMorSetoid X₀.1 S₀.1) f₀)
      (Quotient.mk (pureMorSetoid X.1 S.1) f) :=
    pureHom_mk_heq hX hS rfl
  have hg : HEq (Quotient.mk (pureMorSetoid Y₀.1 S₀.1) g₀)
      (Quotient.mk (pureMorSetoid Y.1 S.1) g) :=
    pureHom_mk_heq hY hS rfl
  have hπ₁ : HEq (pi1Pure f₀ g₀) (pi1Pure f g) :=
    pureHom_mk_heq hF hX rfl
  have hπ₂ : HEq (pi2Pure f₀ g₀) (pi2Pure f g) :=
    pureHom_mk_heq hF hY rfl
  have hRep := representation_eq_of_raw (X := fibPure f g)
    (r := .fib X.1.raw Y.1.raw S.1.raw f.1.raw g.1.raw) rfl (fibPure f g).1.wf (fibPure f g).2
  rw [representationRaw_fib, PointPresentation.transport_trans] at hRep
  exact hRep.trans (pullbackPresentation_heq hX hY hS _ hf hg hπ₁ hπ₂ hPA hPB)

-- ============================================================
-- 7. Derived Product & Tagged-Sum Presentations
-- ============================================================

/-- Derived binary product representative without an unused terminal compatibility witness. -/
structure ProductRep {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y) : Type where
  fst : PA.Rep
  snd : PB.Rep

def ProductRep.setoid {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y) :
    Setoid (ProductRep PA PB) where
  r a b := PA.setoid.r a.fst b.fst ∧ PB.setoid.r a.snd b.snd
  iseqv :=
    { refl := fun a => ⟨PA.setoid.iseqv.refl a.fst, PB.setoid.iseqv.refl a.snd⟩
      symm := fun h => ⟨PA.setoid.iseqv.symm h.1, PB.setoid.iseqv.symm h.2⟩
      trans := fun h₁ h₂ => ⟨PA.setoid.iseqv.trans h₁.1 h₂.1, PB.setoid.iseqv.trans h₁.2 h₂.2⟩ }

noncomputable def prodDecode {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : ProductRep PA PB) : Point (prodPure X Y) :=
  Classical.choose ((prod_isProduct X Y) (PA.decode r.fst) (PB.decode r.snd))

theorem prodDecode_proj1 {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : ProductRep PA PB) :
    pureCat.comp fstPure (prodDecode PA PB r) = PA.decode r.fst :=
  (Classical.choose_spec ((prod_isProduct X Y) (PA.decode r.fst) (PB.decode r.snd))).1.1

theorem prodDecode_proj2 {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : ProductRep PA PB) :
    pureCat.comp sndPure (prodDecode PA PB r) = PB.decode r.snd :=
  (Classical.choose_spec ((prod_isProduct X Y) (PA.decode r.fst) (PB.decode r.snd))).1.2

theorem prodDecode_unique {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y)
    (r : ProductRep PA PB) (h' : Point (prodPure X Y))
    (h1 : pureCat.comp fstPure h' = PA.decode r.fst)
    (h2 : pureCat.comp sndPure h' = PB.decode r.snd) :
    h' = prodDecode PA PB r :=
  (Classical.choose_spec ((prod_isProduct X Y) (PA.decode r.fst) (PB.decode r.snd))).2 h' h1 h2

/-- Derived binary product `PointPresentation` for `prodPure X Y`. -/
noncomputable def prodPresentation {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y) :
    PointPresentation (prodPure X Y) where
  Rep := ProductRep PA PB
  setoid := ProductRep.setoid PA PB
  decode := prodDecode PA PB
  decode_eq_iff a b := by
    constructor
    · intro hEq
      have h1 : PA.decode a.fst = PA.decode b.fst := by
        calc
          PA.decode a.fst = pureCat.comp fstPure (prodDecode PA PB a) :=
            (prodDecode_proj1 PA PB a).symm
          _ = pureCat.comp fstPure (prodDecode PA PB b) := by rw [hEq]
          _ = PA.decode b.fst := prodDecode_proj1 PA PB b
      have h2 : PB.decode a.snd = PB.decode b.snd := by
        calc
          PB.decode a.snd = pureCat.comp sndPure (prodDecode PA PB a) :=
            (prodDecode_proj2 PA PB a).symm
          _ = pureCat.comp sndPure (prodDecode PA PB b) := by rw [hEq]
          _ = PB.decode b.snd := prodDecode_proj2 PA PB b
      exact ⟨(PA.decode_eq_iff a.fst b.fst).mp h1, (PB.decode_eq_iff a.snd b.snd).mp h2⟩
    · intro ⟨h1, h2⟩
      have hD1 : PA.decode b.fst = PA.decode a.fst := ((PA.decode_eq_iff a.fst b.fst).mpr h1).symm
      have hD2 : PB.decode b.snd = PB.decode a.snd := ((PB.decode_eq_iff a.snd b.snd).mpr h2).symm
      exact (prodDecode_unique PA PB a (prodDecode PA PB b)
        ((prodDecode_proj1 PA PB b).trans hD1)
        ((prodDecode_proj2 PA PB b).trans hD2)).symm
  covers p := by
    rcases PA.covers (pureCat.comp fstPure p) with ⟨a, ha⟩
    rcases PB.covers (pureCat.comp sndPure p) with ⟨b, hb⟩
    let r : ProductRep PA PB := ⟨a, b⟩
    exact ⟨r, (prodDecode_unique PA PB r p ha.symm hb.symm).symm⟩

private def bangPureMor (X : PureOb) : PureMor X.1 topPure.1 :=
  ⟨Mor.bang X.1, Mor.bang_isPure X.2⟩

private theorem prodPure_eq_fibPure (X Y : PureOb) :
    prodPure X Y = fibPure (S := topPure) (bangPureMor X) (bangPureMor Y) :=
  rfl

private theorem representation_prod_eq (X Y : PureOb) :
    representation (prodPure X Y) =
      pullbackPresentation (pullback_of_rep_isPullback (bangPureMor X) (bangPureMor Y))
        (representation X) (representation Y) :=
  representation_fib (bangPureMor X) (bangPureMor Y)

private def equivCastTarget {X : PureOb} {A : Type _} {P₁ P₂ : PointPresentation X}
    (h : P₁ = P₂) (e : Equiv A (Quotient P₁.setoid)) : Equiv A (Quotient P₂.setoid) := by
  subst h
  exact e

private noncomputable def prodRepEquivFibPresentation (X Y : PureOb) :
    Equiv
      (Quotient (prodPresentation (representation X) (representation Y)).setoid)
      (Quotient
        (pullbackPresentation (pullback_of_rep_isPullback (bangPureMor X) (bangPureMor Y))
          (representation X) (representation Y)).setoid) where
  toFun :=
    Quotient.lift
      (fun r : ProductRep (representation X) (representation Y) =>
        Quotient.mk
          (PullbackRep.setoid
            (Quotient.mk (pureMorSetoid X.1 topPure.1) (bangPureMor X))
            (Quotient.mk (pureMorSetoid Y.1 topPure.1) (bangPureMor Y))
            (representation X) (representation Y))
          ⟨r.fst, r.snd, by
            rcases terminal_isTerminal topPure with ⟨_, ht⟩
            exact (ht _).trans (ht _).symm⟩)
      (fun _ _ hab => Quotient.sound hab)
  invFun :=
    Quotient.lift
      (fun r =>
        Quotient.mk (ProductRep.setoid (representation X) (representation Y)) ⟨r.fst, r.snd⟩)
      (fun _ _ hab => Quotient.sound hab)
  left_inv q := by
    refine Quotient.inductionOn q fun r => ?_
    rfl
  right_inv q := by
    refine Quotient.inductionOn q fun r => ?_
    exact Quotient.sound ⟨(representation X).setoid.iseqv.refl r.fst,
      (representation Y).setoid.iseqv.refl r.snd⟩

/-- Comparison equivalence between the simplified `ProductRep` quotient and the pullback-based
`representation (prodPure X Y)` quotient. -/
noncomputable def prodRepEquivPullback (X Y : PureOb) :
    Equiv
      (Quotient (prodPresentation (representation X) (representation Y)).setoid)
      (Quotient (representation (prodPure X Y)).setoid) :=
  equivCastTarget (representation_prod_eq X Y).symm (prodRepEquivFibPresentation X Y)

section ZeroAxiomCoprodHelpers

private theorem isLeft_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (isLeft X Y).isPure = Bool.true := by
  have _ := singleton_isPure hx
  have _ := emptySet_isPure hy
  prove_pure

private theorem isRight_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (isRight X Y).isPure = Bool.true := by
  have _ := emptySet_isPure hx
  have _ := singleton_isPure hy
  prove_pure

private theorem isCoprod_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (isCoprod X Y).isPure = Bool.true :=
  or_isPure (isLeft_isPure hx hy) (isRight_isPure hx hy)

private theorem compIncInl_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (compIncInl (X := X) (Y := Y)).isPure = Bool.true :=
  Proof.fib1_isPure (isCoprod_isPure hx hy) Mor.true_isPure
    (Mor.pair_isPure (singleton_isPure hx) (Mor.comp_isPure (emptySet_isPure hy) (Mor.bang_isPure hx)))
    (Mor.bang_isPure hx)
    (Mor.fib_p_isPure (inl_isPure hx hy))

private theorem compIncInr_isPure {X Y : Ob}
    (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (compIncInr (X := X) (Y := Y)).isPure = Bool.true :=
  Proof.fib1_isPure (isCoprod_isPure hx hy) Mor.true_isPure
    (Mor.pair_isPure (Mor.comp_isPure (emptySet_isPure hx) (Mor.bang_isPure hy)) (singleton_isPure hy))
    (Mor.bang_isPure hy)
    (Mor.fib_p_isPure (inr_isPure hx hy))

/-- Zero-axiom purity of `Internal.inlMono`. -/
theorem inlMono_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (inlMono (X := X) (Y := Y)).isPure = Bool.true := by
  have hFst : (Mor.fst (X := Ob.omega ^ₜ X) (Y := Ob.omega ^ₜ Y)).isPure = Bool.true :=
    Mor.fst_isPure (Ob.exp_isPure Ob.omega_isPure hx) (Ob.exp_isPure Ob.omega_isPure hy)
  have hComp : (Proof.compCongR Mor.fst (compIncInl (X := X) (Y := Y)) ⟫
      Protop.Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X)).isPure = Bool.true :=
    Proof.trans_isPure
      (Internal.Proof.compCongR_isPure hFst (compIncInl_isPure hx hy))
      (Proof.pair1_isPure (singleton_isPure hx) (Mor.comp_isPure (emptySet_isPure hy) (Mor.bang_isPure hx)))
  have hMonoFst :
      (Protop.Proof.monoCong (Protop.Proof.sym (Proof.compCongR Mor.fst (compIncInl (X := X) (Y := Y)) ⟫
        Protop.Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X))) (singletonMono X)).isPure = Bool.true :=
    Proof.monoCong_isPure (Proof.sym_isPure hComp) (singletonMono_isPure hx)
  exact Internal.Proof.monoCancelLeft_isPure (Internal.Proof.monoCancelLeft_isPure hMonoFst)

/-- Zero-axiom purity of `Internal.inrMono`. -/
theorem inrMono_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (inrMono (X := X) (Y := Y)).isPure = Bool.true := by
  have hSnd : (Mor.snd (X := Ob.omega ^ₜ X) (Y := Ob.omega ^ₜ Y)).isPure = Bool.true :=
    Mor.snd_isPure (Ob.exp_isPure Ob.omega_isPure hx) (Ob.exp_isPure Ob.omega_isPure hy)
  have hComp : (Proof.compCongR Mor.snd (compIncInr (X := X) (Y := Y)) ⟫
      Protop.Proof.pair2 (emptySet X ∘ Mor.bang Y) (singleton Y)).isPure = Bool.true :=
    Proof.trans_isPure
      (Internal.Proof.compCongR_isPure hSnd (compIncInr_isPure hx hy))
      (Proof.pair2_isPure (Mor.comp_isPure (emptySet_isPure hx) (Mor.bang_isPure hy)) (singleton_isPure hy))
  have hMonoSnd :
      (Protop.Proof.monoCong (Protop.Proof.sym (Proof.compCongR Mor.snd (compIncInr (X := X) (Y := Y)) ⟫
        Protop.Proof.pair2 (emptySet X ∘ Mor.bang Y) (singleton Y))) (singletonMono Y)).isPure = Bool.true :=
    Proof.monoCong_isPure (Proof.sym_isPure hComp) (singletonMono_isPure hy)
  exact Internal.Proof.monoCancelLeft_isPure (Internal.Proof.monoCancelLeft_isPure hMonoSnd)

end ZeroAxiomCoprodHelpers

def coprodPure (X Y : PureOb) : PureOb :=
  ⟨X.1 +ₜ Y.1, coprodOb_isPure X.2 Y.2⟩

def inlPure (X Y : PureOb) : PureMor X.1 (coprodPure X Y).1 :=
  ⟨inl (X := X.1) (Y := Y.1), inl_isPure X.2 Y.2⟩

def inrPure (X Y : PureOb) : PureMor Y.1 (coprodPure X Y).1 :=
  ⟨inr (X := X.1) (Y := Y.1), inr_isPure X.2 Y.2⟩

theorem inlPure_isMono (X Y : PureOb) :
    IsMono (C := pureCat) (Quotient.mk (pureMorSetoid X.1 (coprodPure X Y).1) (inlPure X Y)) :=
  (isMono_iff_rep_kernelPair_eq (inlPure X Y)).mpr ⟨inlMono, inlMono_isPure X.2 Y.2⟩

theorem inrPure_isMono (X Y : PureOb) :
    IsMono (C := pureCat) (Quotient.mk (pureMorSetoid Y.1 (coprodPure X Y).1) (inrPure X Y)) :=
  (isMono_iff_rep_kernelPair_eq (inrPure X Y)).mpr ⟨inrMono, inrMono_isPure X.2 Y.2⟩

/-- Tagged disjoint sum of representatives `PA.Rep ⊕ PB.Rep`. -/
abbrev CoprodRep {X Y : PureOb} (PA : PointPresentation X) (PB : PointPresentation Y) : Type :=
  Sum PA.Rep PB.Rep

def CoprodRep.setoid {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y) :
    Setoid (CoprodRep PA PB) where
  r a b := match a, b with
    | .inl a₁, .inl a₂ => PA.setoid.r a₁ a₂
    | .inr b₁, .inr b₂ => PB.setoid.r b₁ b₂
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
  iseqv :=
    { refl := fun a => match a with
        | .inl a₀ => PA.setoid.iseqv.refl a₀
        | .inr b₀ => PB.setoid.iseqv.refl b₀
      symm := fun {a b} h => match a, b, h with
        | .inl _, .inl _, h => PA.setoid.iseqv.symm h
        | .inr _, .inr _, h => PB.setoid.iseqv.symm h
      trans := fun {a b c} h₁ h₂ => match a, b, c, h₁, h₂ with
        | .inl _, .inl _, .inl _, h₁, h₂ => PA.setoid.iseqv.trans h₁ h₂
        | .inr _, .inr _, .inr _, h₁, h₂ => PB.setoid.iseqv.trans h₁ h₂ }

def coprodDecode {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y) :
    CoprodRep PA PB → Point (coprodPure X Y)
  | .inl a => pureCat.comp (Quotient.mk (pureMorSetoid X.1 (coprodPure X Y).1) (inlPure X Y)) (PA.decode a)
  | .inr b => pureCat.comp (Quotient.mk (pureMorSetoid Y.1 (coprodPure X Y).1) (inrPure X Y)) (PB.decode b)

/-- Derived tagged-sum `PointPresentation` for coproducts `X +ₜ Y` (`coprodPure X Y`). -/
def coprodPresentation {X Y : PureOb}
    (PA : PointPresentation X) (PB : PointPresentation Y) :
    PointPresentation (coprodPure X Y) where
  Rep := CoprodRep PA PB
  setoid := CoprodRep.setoid PA PB
  decode := coprodDecode PA PB
  decode_eq_iff a b := by
    constructor
    · intro hEq
      cases a with
      | inl a₀ =>
        cases b with
        | inl b₀ =>
          exact (PA.decode_eq_iff a₀ b₀).mp (inlPure_isMono X Y hEq)
        | inr b₀ =>
          change pureCat.comp (Quotient.mk _ (inlPure X Y)) (PA.decode a₀) =
            pureCat.comp (Quotient.mk _ (inrPure X Y)) (PB.decode b₀) at hEq
          rcases Quotient.exists_rep (PA.decode a₀) with ⟨x₀, hx₀⟩
          rcases Quotient.exists_rep (PB.decode b₀) with ⟨y₀, hy₀⟩
          dsimp only [pureCat] at hEq
          rw [← hx₀, ← hy₀, pureComp_mk, pureComp_mk] at hEq
          rcases Quotient.exact hEq with ⟨pContra, _⟩
          exact False.elim (pure_coprod_disjoint x₀.1 y₀.1 ⟨pContra⟩)
      | inr a₀ =>
        cases b with
        | inl b₀ =>
          change pureCat.comp (Quotient.mk _ (inrPure X Y)) (PB.decode a₀) =
            pureCat.comp (Quotient.mk _ (inlPure X Y)) (PA.decode b₀) at hEq
          rcases Quotient.exists_rep (PB.decode a₀) with ⟨y₀, hy₀⟩
          rcases Quotient.exists_rep (PA.decode b₀) with ⟨x₀, hx₀⟩
          dsimp only [pureCat] at hEq
          rw [← hy₀, ← hx₀, pureComp_mk, pureComp_mk] at hEq
          rcases Quotient.exact hEq with ⟨pContra, _⟩
          exact False.elim (pure_coprod_disjoint x₀.1 y₀.1 ⟨Proof.sym pContra⟩)
        | inr b₀ =>
          exact (PB.decode_eq_iff a₀ b₀).mp (inrPure_isMono X Y hEq)
    · intro hRel
      cases a with
      | inl a₀ =>
        cases b with
        | inl b₀ =>
          change pureCat.comp _ (PA.decode a₀) = pureCat.comp _ (PA.decode b₀)
          rw [(PA.decode_eq_iff a₀ b₀).mpr hRel]
        | inr _ => cases hRel
      | inr a₀ =>
        cases b with
        | inl _ => cases hRel
        | inr b₀ =>
          change pureCat.comp _ (PB.decode a₀) = pureCat.comp _ (PB.decode b₀)
          rw [(PB.decode_eq_iff a₀ b₀).mpr hRel]
  covers p := by
    refine Quotient.inductionOn p fun p₀ => ?_
    rcases pure_canonicity_coprod p₀.1 p₀.2 with ⟨x, hx, px, hpx⟩ | ⟨y, hy, py, hpy⟩
    · rcases PA.covers_mor ⟨x, hx⟩ with ⟨a, ha⟩
      refine ⟨.inl a, ?_⟩
      change pureCat.comp _ (PA.decode a) = _
      rw [ha]
      exact (pureEq_sound px hpx).symm
    · rcases PB.covers_mor ⟨y, hy⟩ with ⟨b, hb⟩
      refine ⟨.inr b, ?_⟩
      change pureCat.comp _ (PB.decode b) = _
      rw [hb]
      exact (pureEq_sound py hpy).symm

end Protop.Canonicity
