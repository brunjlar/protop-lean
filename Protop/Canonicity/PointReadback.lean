import Protop.Canonicity.Readback

set_option relaxedAutoImplicit false

/-!
# General Five-Shape Executable Certified Point Readback (Zero-Axiom Tier)

This module lifts the zero-axiom normalizer (`evalNorm`) from naturals and natural pairs to
every pure closed syntactic point `pt : Ob.top ⟶ X.1` of any pure Protop object `X : PureOb`,
using the five agreed representation shapes:

1. `Ob.top`: `Unit`
2. `Ob.nat`: literal `Nat`
3. `Ob.fib f g`: compatible component pair `(a, b, compat)` with an explicit pure `RawEq` compatibility derivation
4. `Ob.exp Y X`: open pure syntactic arrow `X ⟶ Y` (without normalizing open bodies)
5. `Ob.omega`: syntactic subterminal object `U : PureOb` paired with an explicit pure syntactic monicity proof `bang U`

All runtime definitions, structural quotation (`quoteNormValRaw`), entrypoints (`readbackPoint`,
`readbackPointAuto`), emitted proof certificates (`PointReadback`), purity/proof-checker lemmas,
and fuel-monotonicity theorems live in Lean's zero-axiom tier (`collectAxioms = []`).
Termination for all pure inputs (`readbackPoint_terminates`, `readbackPointAuto_terminates`)
and the forgetful bridge to `Representation.lean` live separately in
`Protop/Canonicity/PointReadbackBridge.lean` (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Protop.Canonicity

open Protop
open Protop.Internal

-- ============================================================
-- Section 1: Raw-Indexed Executable Five-Shape Representatives
-- ============================================================

structure RawPointRepSpec (r : RawOb) (hWf : WfOb r) (hPure : r.isPure = true) : Type 1 where
  Rep : Type
  decodeRaw : Rep → RawMor
  decodeWf : ∀ a : Rep, WfMor (decodeRaw a) .top r
  decodePure : ∀ a : Rep, (decodeRaw a).isPure = true

/-- Computable representative for points of `Y^X`: an open pure raw arrow `X ⟶ Y`. -/
structure ExecExpRep (Xr Yr : RawOb) : Type where
  raw   : RawMor
  hWf   : WfMor raw Xr Yr
  hPure : raw.isPure = true

def ExecExpRep.toPureMor {X Y : PureOb} (a : ExecExpRep X.1.raw Y.1.raw) : PureMor X.1 Y.1 :=
  ⟨Mor.ofRaw a.raw a.hWf, a.hPure⟩

def ExecExpRep.ofPureMor {X Y : PureOb} (u : PureMor X.1 Y.1) : ExecExpRep X.1.raw Y.1.raw :=
  ⟨u.1.raw, u.1.wf, u.2⟩

def ExecExpRep.decodeRaw {Xr Yr : RawOb} (a : ExecExpRep Xr Yr) : RawMor :=
  .curry Xr Yr .top (.comp (rawProd .top Xr) Xr Yr a.raw (.pi2 .top Xr .top (.bang .top) (.bang Xr)))

theorem ExecExpRep.decodeWf {Xr Yr : RawOb}
    (hX : WfOb Xr) (hY : WfOb Yr) (a : ExecExpRep Xr Yr) :
    WfMor a.decodeRaw .top (.exp Yr Xr) :=
  .curry hX hY .top (.comp a.hWf (.pi2 (.bang .top) (.bang hX)))

theorem ExecExpRep.decodePure {Xr Yr : RawOb}
    (hXP : Xr.isPure = true) (hYP : Yr.isPure = true) (a : ExecExpRep Xr Yr) :
    a.decodeRaw.isPure = true := by
  have hSndP : (RawMor.pi2 .top Xr .top (.bang .top) (.bang Xr)).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hXP) rfl) rfl) hXP
  have hProdP : (rawProd .top Xr).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hXP) rfl) rfl) hXP
  have hBodyP : (RawMor.comp (rawProd .top Xr) Xr Yr a.raw (.pi2 .top Xr .top (.bang .top) (.bang Xr))).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hProdP hXP) hYP) a.hPure) hSndP
  exact bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) rfl) hBodyP

/-- Computable representative for points of `Ω`: a syntactic subterminal object `U : PureOb`
    together with a raw syntactic kernel-pair proof certifying `bang U` monic. -/
structure ExecSubterminalRep : Type where
  objRaw   : RawOb
  hObjWf   : WfOb objRaw
  hObjPure : objRaw.isPure = true
  monoRaw  : RawProof
  hMonoWf  : WfProof monoRaw (.fib objRaw objRaw .top (.bang objRaw) (.bang objRaw)) objRaw
    (.pi1 objRaw objRaw .top (.bang objRaw) (.bang objRaw))
    (.pi2 objRaw objRaw .top (.bang objRaw) (.bang objRaw))
  hMonoPure : monoRaw.isPure = true

def ExecSubterminalRep.obj (a : ExecSubterminalRep) : PureOb :=
  ⟨Ob.ofRaw a.objRaw a.hObjWf, a.hObjPure⟩

def ExecSubterminalRep.mono (a : ExecSubterminalRep) :
    Mor.pi1 (Mor.bang a.obj.1) (Mor.bang a.obj.1) ≅ Mor.pi2 (Mor.bang a.obj.1) (Mor.bang a.obj.1) :=
  Proof.ofRaw a.monoRaw a.hMonoWf

def ExecSubterminalRep.ofTyped (U : PureOb)
    (m : Mor.pi1 (Mor.bang U.1) (Mor.bang U.1) ≅ Mor.pi2 (Mor.bang U.1) (Mor.bang U.1))
    (hmP : m.isPure = true) : ExecSubterminalRep :=
  ⟨U.1.raw, U.1.wf, U.2, m.raw, m.wf, hmP⟩

def ExecSubterminalRep.decodeRaw (a : ExecSubterminalRep) : RawMor :=
  .chi a.objRaw .top (.bang a.objRaw) a.monoRaw

theorem ExecSubterminalRep.decodeWf (a : ExecSubterminalRep) :
    WfMor a.decodeRaw .top .omega :=
  .chi (.bang a.hObjWf) a.hMonoWf

theorem ExecSubterminalRep.decodePure (a : ExecSubterminalRep) :
    a.decodeRaw.isPure = true :=
  bool_and_intro' (bool_and_intro' (bool_and_intro' a.hObjPure rfl) a.hObjPure) a.hMonoPure

/-- Computable pullback representative carrying component representatives and an explicit pure `RawEq` compatibility derivation. -/
structure ExecPullbackRep {Xr Yr Sr : RawOb} {fr gr : RawMor}
    (hX : WfOb Xr) (hY : WfOb Yr) (hS : WfOb Sr)
    (hf : WfMor fr Xr Sr) (hg : WfMor gr Yr Sr)
    (hXP : Xr.isPure = true) (hYP : Yr.isPure = true) (hSP : Sr.isPure = true)
    (hfP : fr.isPure = true) (hgP : gr.isPure = true)
    (SA : RawPointRepSpec Xr hX hXP) (SB : RawPointRepSpec Yr hY hYP) : Type where
  fst : SA.Rep
  snd : SB.Rep
  compat : RawEq .top Sr
    (.comp .top Xr Sr fr (SA.decodeRaw fst))
    (.comp .top Yr Sr gr (SB.decodeRaw snd))

def ExecPullbackRep.decodeRaw {Xr Yr Sr : RawOb} {fr gr : RawMor}
    {hX : WfOb Xr} {hY : WfOb Yr} {hS : WfOb Sr}
    {hf : WfMor fr Xr Sr} {hg : WfMor gr Yr Sr}
    {hXP : Xr.isPure = true} {hYP : Yr.isPure = true} {hSP : Sr.isPure = true}
    {hfP : fr.isPure = true} {hgP : gr.isPure = true}
    {SA : RawPointRepSpec Xr hX hXP} {SB : RawPointRepSpec Yr hY hYP}
    (a : ExecPullbackRep hX hY hS hf hg hXP hYP hSP hfP hgP SA SB) : RawMor :=
  .fib Xr Yr Sr .top fr gr (SA.decodeRaw a.fst) (SB.decodeRaw a.snd) a.compat.raw

theorem ExecPullbackRep.decodeWf {Xr Yr Sr : RawOb} {fr gr : RawMor}
    {hX : WfOb Xr} {hY : WfOb Yr} {hS : WfOb Sr}
    {hf : WfMor fr Xr Sr} {hg : WfMor gr Yr Sr}
    {hXP : Xr.isPure = true} {hYP : Yr.isPure = true} {hSP : Sr.isPure = true}
    {hfP : fr.isPure = true} {hgP : gr.isPure = true}
    {SA : RawPointRepSpec Xr hX hXP} {SB : RawPointRepSpec Yr hY hYP}
    (a : ExecPullbackRep hX hY hS hf hg hXP hYP hSP hfP hgP SA SB) :
    WfMor (ExecPullbackRep.decodeRaw a) .top (.fib Xr Yr Sr fr gr) :=
  .fib hf hg (SA.decodeWf a.fst) (SB.decodeWf a.snd) a.compat.hWf

theorem ExecPullbackRep.decodePure {Xr Yr Sr : RawOb} {fr gr : RawMor}
    {hX : WfOb Xr} {hY : WfOb Yr} {hS : WfOb Sr}
    {hf : WfMor fr Xr Sr} {hg : WfMor gr Yr Sr}
    {hXP : Xr.isPure = true} {hYP : Yr.isPure = true} {hSP : Sr.isPure = true}
    {hfP : fr.isPure = true} {hgP : gr.isPure = true}
    {SA : RawPointRepSpec Xr hX hXP} {SB : RawPointRepSpec Yr hY hYP}
    (a : ExecPullbackRep hX hY hS hf hg hXP hYP hSP hfP hgP SA SB) :
    (ExecPullbackRep.decodeRaw a).isPure = true :=
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) hSP) rfl) hfP) hgP)
      (SA.decodePure a.fst)) (SB.decodePure a.snd)) a.compat.hPure

private theorem rawOb_fib_isPure_inv' {X Y S : RawOb} {f g : RawMor}
    (h : (RawOb.fib X Y S f g).isPure = true) :
    X.isPure = true ∧ Y.isPure = true ∧ S.isPure = true ∧ f.isPure = true ∧ g.isPure = true :=
  ⟨bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))),
   bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))),
   bool_and_right' (bool_and_left' (bool_and_left' h)),
   bool_and_right' (bool_and_left' h),
   bool_and_right' h⟩

/-- Structural executable five-shape specification indexed directly by target raw object syntax. -/
def execPointSpec : (r : RawOb) → (hWf : WfOb r) → (hPure : r.isPure = true) →
    RawPointRepSpec r hWf hPure
  | .top, _, _ =>
    { Rep := Unit
      decodeRaw := fun _ => .bang .top
      decodeWf := fun _ => .bang .top
      decodePure := fun _ => rfl }
  | .nat, _, _ =>
    { Rep := Nat
      decodeRaw := rawNumeral
      decodeWf := rawNumeral_wf
      decodePure := rawNumeral_isPure }
  | .omega, _, _ =>
    { Rep := ExecSubterminalRep
      decodeRaw := ExecSubterminalRep.decodeRaw
      decodeWf := ExecSubterminalRep.decodeWf
      decodePure := ExecSubterminalRep.decodePure }
  | .exp Yr Xr, hWf, hPure =>
    let hObs := wfOb_exp_inv hWf
    let hY := bool_and_left' hPure
    let hX := bool_and_right' hPure
    { Rep := ExecExpRep Xr Yr
      decodeRaw := ExecExpRep.decodeRaw
      decodeWf := ExecExpRep.decodeWf hObs.2 hObs.1
      decodePure := ExecExpRep.decodePure hX hY }
  | .fib Xr Yr _ _ _, hWf, hPure =>
    let hObs := wfOb_fib_inv hWf
    let hP := rawOb_fib_isPure_inv' hPure
    let SA := execPointSpec Xr hObs.1 hP.1
    let SB := execPointSpec Yr hObs.2.1 hP.2.1
    { Rep := ExecPullbackRep hObs.1 hObs.2.1 hObs.2.2.1 hObs.2.2.2.1 hObs.2.2.2.2
        hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2 SA SB
      decodeRaw := ExecPullbackRep.decodeRaw
      decodeWf := ExecPullbackRep.decodeWf
      decodePure := ExecPullbackRep.decodePure }

abbrev ExecPointRep (X : PureOb) : Type :=
  (execPointSpec X.1.raw X.1.wf X.2).Rep

def ExecPointRep.decode {X : PureOb} (a : ExecPointRep X) : PureMor Ob.top X.1 :=
  let S := execPointSpec X.1.raw X.1.wf X.2
  ⟨Mor.ofRaw (S.decodeRaw a) (S.decodeWf a), S.decodePure a⟩

theorem execPointRep_top :
    ExecPointRep ⟨Ob.top, Ob.top_isPure⟩ = Unit := rfl

theorem execPointRep_nat :
    ExecPointRep ⟨Ob.nat, Ob.nat_isPure⟩ = Nat := rfl

theorem execPointRep_omega :
    ExecPointRep ⟨Ob.omega, Ob.omega_isPure⟩ = ExecSubterminalRep := rfl

theorem execPointRep_exp (Y X : PureOb) :
    ExecPointRep ⟨Y.1 ^ₜ X.1, Ob.exp_isPure Y.2 X.2⟩ = ExecExpRep X.1.raw Y.1.raw := rfl

theorem execPointRep_fib {X Y S : PureOb}
    (f : PureMor X.1 S.1) (g : PureMor Y.1 S.1) :
    ExecPointRep ⟨Ob.fib f.1 g.1, Ob.fib_isPure f.2 g.2⟩ =
      ExecPullbackRep X.1.wf Y.1.wf S.1.wf f.1.wf g.1.wf
        X.2 Y.2 S.2 f.2 g.2
        (execPointSpec X.1.raw X.1.wf X.2)
        (execPointSpec Y.1.raw Y.1.wf Y.2) := rfl

-- ============================================================
-- Section 2: Zero-Axiom Data-Valued Quotation & Certification Helpers
-- ============================================================

def rePi1Pi2 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (hX : X.isPure = true) (hY : Y.isPure = true) (hS : S.isPure = true)
    (hfP : f.isPure = true) (hgP : g.isPure = true) :
    RawEq (.fib X Y S f g) S
      (.comp (.fib X Y S f g) X S f (.pi1 X Y S f g))
      (.comp (.fib X Y S f g) Y S g (.pi2 X Y S f g)) :=
  let hFibP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
  { raw    := .pi1Pi2 X Y S f g
    hWf    := .pi1Pi2 hf hg
    hPure  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hfP) hgP
    hDomP  := hFibP
    hCodP  := hS
    hLhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hFibP hX) hS) hfP) hFibP
    hRhsP  := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hFibP hY) hS) hgP) hFibP
    hLhsWf := .comp hf (.pi1 hf hg)
    hRhsWf := .comp hg (.pi2 hf hg) }

def expDecodeMorExec {X Y : PureOb} (u : PureMor X.1 Y.1) : PureMor Ob.top (Y.1 ^ₜ X.1) :=
  ⟨Mor.curry (u.1 ∘ Mor.snd (X := Ob.top) (Y := X.1)),
    Mor.curry_isPure (Mor.comp_isPure u.2 (Mor.snd_isPure Ob.top_isPure X.2))⟩

def expEncodeMorExec {X Y : PureOb} (p : PureMor Ob.top (Y.1 ^ₜ X.1)) : PureMor X.1 Y.1 :=
  ⟨Mor.eval ∘ Mor.pair (p.1 ∘ Mor.bang X.1) (Mor.id (X := X.1)),
    Mor.comp_isPure (Mor.eval_isPure X.2 Y.2)
      (Mor.pair_isPure (Mor.comp_isPure p.2 (Mor.bang_isPure X.2)) (Mor.id_isPure X.2))⟩

/-- Data-valued zero-axiom η-law `expDecodeMorExec (expEncodeMorExec p) ≅ p`. -/
def expEtaProof {X Y : PureOb} (p : PureMor Ob.top (Y.1 ^ₜ X.1)) :
    { q : (expDecodeMorExec (expEncodeMorExec p)).1 ≅ p.1 // q.isPure = true } :=
  let eMor := (expEncodeMorExec p).1
  let heMor : eMor.isPure = true := (expEncodeMorExec p).2
  let sndM := Mor.snd (X := Ob.top) (Y := X.1)
  let hSndM : sndM.isPure = true := Mor.snd_isPure Ob.top_isPure X.2
  let fstM := Mor.fst (X := Ob.top) (Y := X.1)
  let hFstM : fstM.isPure = true := Mor.fst_isPure Ob.top_isPure X.2
  let body := eMor ∘ sndM
  let hBody : body.isPure = true := Mor.comp_isPure heMor hSndM
  let pb := p.1 ∘ Mor.bang X.1
  let hpb : pb.isPure = true := Mor.comp_isPure p.2 (Mor.bang_isPure X.2)
  let idX := Mor.id (X := X.1)
  let hIdX : idX.isPure = true := Mor.id_isPure X.2
  let pairM := Mor.pair pb idX
  let hPairM : pairM.isPure = true := Mor.pair_isPure hpb hIdX
  let q1 : Mor.uncurry (Mor.curry body) ≅ body :=
    Internal.Proof.uncurryCurry body
  let hq1 : q1.isPure = true := Internal.Proof.uncurryCurry_isPure hBody
  let q2 : body ≅ (Mor.eval ∘ (pairM ∘ sndM)) :=
    Protop.Proof.ass Mor.eval pairM sndM
  let hq2 : q2.isPure = true :=
    Proof.ass_isPure (Mor.eval_isPure X.2 Y.2) hPairM hSndM
  let qTerm : (Mor.bang X.1 ∘ sndM) ≅ fstM :=
    Protop.Proof.term (Mor.bang X.1 ∘ sndM) fstM
  let hqTerm : qTerm.isPure = true :=
    Proof.term_isPure (Mor.comp_isPure (Mor.bang_isPure X.2) hSndM) hFstM
  let qFst : (pb ∘ sndM) ≅ (p.1 ∘ fstM) :=
    Protop.Proof.ass p.1 (Mor.bang X.1) sndM ⟫ Internal.Proof.compCongR p.1 qTerm
  let hqFst : qFst.isPure = true :=
    Proof.trans_isPure (Proof.ass_isPure p.2 (Mor.bang_isPure X.2) hSndM)
      (Internal.Proof.compCongR_isPure p.2 hqTerm)
  let qSnd : (idX ∘ sndM) ≅ sndM := Protop.Proof.leftId sndM
  let hqSnd : qSnd.isPure = true := Proof.leftId_isPure hSndM
  let q3 : (Mor.eval ∘ (pairM ∘ sndM)) ≅ Mor.uncurry p.1 :=
    Internal.Proof.compCongR Mor.eval
      (Protop.Proof.pairComp pb idX sndM ⟫ Protop.Proof.pairCong qFst qSnd)
  let hq3 : q3.isPure = true :=
    Internal.Proof.compCongR_isPure (Mor.eval_isPure X.2 Y.2)
      (Proof.trans_isPure (Proof.pairComp_isPure hpb hIdX hSndM) (Proof.pairCong_isPure hqFst hqSnd))
  let qAll : Mor.uncurry (expDecodeMorExec (expEncodeMorExec p)).1 ≅ Mor.uncurry p.1 :=
    q1 ⟫ q2 ⟫ q3
  let hqAll : qAll.isPure = true :=
    Proof.trans_isPure hq1 (Proof.trans_isPure hq2 hq3)
  ⟨Internal.Proof.curryExt qAll, Internal.Proof.curryExt_isPure hqAll⟩

/-- Computable kernel-pair monicity proof for the truth fiber `bang (Comp φ)`. -/
def truthFiberBangMono (φ : PureMor Ob.top Ob.omega) :
    Mor.pi1 (Mor.bang (Comp φ.1)) (Mor.bang (Comp φ.1)) ≅
      Mor.pi2 (Mor.bang (Comp φ.1)) (Mor.bang (Comp φ.1)) :=
  Proof.fibUnique (X := Ob.top) (Y := Ob.top) (S := Ob.omega) (f := φ.1) (g := Mor.true)
    (a := Mor.pi1 (Mor.bang (Comp φ.1)) (Mor.bang (Comp φ.1)))
    (b := Mor.pi2 (Mor.bang (Comp φ.1)) (Mor.bang (Comp φ.1)))
    (Proof.term _ _) (Proof.term _ _)

theorem truthFiberBangMono_isPure (φ : PureMor Ob.top Ob.omega) :
    (truthFiberBangMono φ).isPure = true := by
  have hU : (Comp φ.1).isPure = true := Comp_isPure φ.2
  have hB : (Mor.bang (Comp φ.1)).isPure = true := Mor.bang_isPure hU
  have hP1 : (Mor.pi1 (Mor.bang (Comp φ.1)) (Mor.bang (Comp φ.1))).isPure = true :=
    Mor.pi1_isPure hB hB
  have hP2 : (Mor.pi2 (Mor.bang (Comp φ.1)) (Mor.bang (Comp φ.1))).isPure = true :=
    Mor.pi2_isPure hB hB
  have hU1 : (Mor.pi1 φ.1 Mor.true).isPure = true := Mor.pi1_isPure φ.2 Mor.true_isPure
  have hU2 : (Mor.pi2 φ.1 Mor.true).isPure = true := Mor.pi2_isPure φ.2 Mor.true_isPure
  exact Proof.fibUnique_isPure φ.2 Mor.true_isPure hP1 hP2
    (Proof.term_isPure (Mor.comp_isPure hU1 hP1) (Mor.comp_isPure hU1 hP2))
    (Proof.term_isPure (Mor.comp_isPure hU2 hP1) (Mor.comp_isPure hU2 hP2))

def truthFiberExecRep (φ : PureMor Ob.top Ob.omega) : ExecSubterminalRep :=
  ExecSubterminalRep.ofTyped ⟨Comp φ.1, Comp_isPure φ.2⟩
    (truthFiberBangMono φ) (truthFiberBangMono_isPure φ)

/-- Computable pure classifier recovery proof `φ ≅ Mor.chi (truthFiberBangMono φ)`. -/
def truthFiberChiRecover (φ : PureMor Ob.top Ob.omega) :
    { q : φ.1 ≅ Mor.chi (truthFiberBangMono φ) // q.isPure = true } :=
  let U : PureOb := ⟨Comp φ.1, Comp_isPure φ.2⟩
  let m := truthFiberBangMono φ
  let hmP : m.isPure = true := truthFiberBangMono_isPure φ
  let hBU : (Mor.bang U.1).isPure = true := Mor.bang_isPure U.2
  let χ : Ob.top ⟶ Ob.omega := Mor.chi m
  let hChiP : χ.isPure = true := Mor.chi_isPure hBU hmP
  let u : Comp φ.1 ⟶ Comp χ := compLift χ (Mor.bang U.1) (Proof.chiComm m)
  let huP : u.isPure = true :=
    compLift_isPure hChiP hBU (Proof.chiComm_isPure hBU hmP)
  let v : Comp χ ⟶ Comp φ.1 := Mor.omega m
  let hvP : v.isPure = true := Mor.omega_isPure hBU hmP
  let hPi1Phi : (Mor.pi1 φ.1 Mor.true).isPure = true := Mor.pi1_isPure φ.2 Mor.true_isPure
  let hPi1Chi : (Mor.pi1 χ Mor.true).isPure = true := Mor.pi1_isPure hChiP Mor.true_isPure
  let hp1P : (Proof.term (Mor.pi1 χ Mor.true ∘ u) (Mor.pi1 φ.1 Mor.true)).isPure = true :=
    Proof.term_isPure (Mor.comp_isPure hPi1Chi huP) hPi1Phi
  let hp2P : (Proof.term (Mor.pi1 φ.1 Mor.true ∘ v) (Mor.pi1 χ Mor.true)).isPure = true :=
    Proof.term_isPure (Mor.comp_isPure hPi1Phi hvP) hPi1Chi
  ⟨Proof.chiUnique u v (Proof.term _ _) (Proof.term _ _),
    Proof.chiUnique_isPure φ.2 hChiP huP hvP hp1P hp2P⟩

-- ============================================================
-- Section 3: Total Structural Quotation Pass (Zero Extra Fuel)
-- ============================================================

/-- Total structural quotation pass converting any `NormVal r syn` into a five-shape
    executable representative paired with an explicit pure `RawEq` derivation. -/
def quoteNormValRaw :
    (r : RawOb) → (hWf : WfOb r) → (hPure : r.isPure = true) →
    {syn : RawMor} → NormVal r syn →
    Σ a : (execPointSpec r hWf hPure).Rep,
      RawEq .top r syn ((execPointSpec r hWf hPure).decodeRaw a)
  | .top, _, _, _, .top =>
    ⟨(), reTerm (.id .top) (.bang .top) rfl rfl rfl⟩
  | .nat, _, _, _, .nat n =>
    ⟨n, reRefl (rawNumeral_wf n) rfl rfl (rawNumeral_isPure n)⟩
  | .omega, _, _, syn, .omega _ hSynWf hSynP =>
    let φ : PureMor Ob.top Ob.omega := ⟨Mor.ofRaw syn hSynWf, hSynP⟩
    let rep := truthFiberExecRep φ
    let q := truthFiberChiRecover φ
    ⟨rep, reOfRawProof q.1.raw q.1.wf q.2⟩
  | .exp Yr Xr, hWf, hPure, syn, val =>
    let hObs := wfOb_exp_inv hWf
    let hY := bool_and_left' hPure
    let hX := bool_and_right' hPure
    let X₀ : PureOb := ⟨Ob.ofRaw Xr hObs.2, hX⟩
    let Y₀ : PureOb := ⟨Ob.ofRaw Yr hObs.1, hY⟩
    let p : PureMor Ob.top (Y₀.1 ^ₜ X₀.1) := ⟨Mor.ofRaw syn val.wfSyn, val.pureSyn⟩
    let u := expEncodeMorExec p
    let qEta := expEtaProof p
    ⟨ExecExpRep.ofPureMor u, reSym (reOfRawProof qEta.1.raw qEta.1.wf qEta.2)⟩
  | .fib Xr Yr _ _ _, hWf, hPure, _,
    .fib hf hg hPX hPY hPS hPF hPG hSynWf hSynP v₁ v₂ p₁ p₂ _ =>
    let hObs := wfOb_fib_inv hWf
    let hP := rawOb_fib_isPure_inv' hPure
    let r₁ := quoteNormValRaw Xr hObs.1 hP.1 v₁
    let r₂ := quoteNormValRaw Yr hObs.2.1 hP.2.1 v₂
    let a := r₁.1
    let eqA := r₁.2
    let b := r₂.1
    let eqB := r₂.2
    let SA := execPointSpec Xr hObs.1 hP.1
    let SB := execPointSpec Yr hObs.2.1 hP.2.1
    let haWf := SA.decodeWf a
    let hbWf := SB.decodeWf b
    let haP := SA.decodePure a
    let hbP := SB.decodePure b
    let step1 := reCongR hf hPX hPS hPF (reSym eqA)
    let step2 := reCongR hf hPX hPS hPF (reSym p₁)
    let step3 := reSym (reAss hf (.pi1 hf hg) hSynWf rfl hPure hPX hPS hPF hPure hSynP)
    let step4 := reCongL (rePi1Pi2 hf hg hPX hPY hPS hPF hPG) hSynWf rfl hPure hSynP
    let step5 := reAss hg (.pi2 hf hg) hSynWf rfl hPure hPY hPS hPG hPure hSynP
    let step6 := reCongR hg hPY hPS hPG p₂
    let step7 := reCongR hg hPY hPS hPG eqB
    let compatEq :=
      reTrans step1 (reTrans step2 (reTrans step3 (reTrans step4 (reTrans step5 (reTrans step6 step7)))))
    let rep : ExecPullbackRep hObs.1 hObs.2.1 hObs.2.2.1 hObs.2.2.2.1 hObs.2.2.2.2
        hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2 SA SB :=
      ⟨a, b, compatEq⟩
    let hFibSynWf := ExecPullbackRep.decodeWf rep
    let hFibSynP := ExecPullbackRep.decodePure rep
    let eqPi1 := reTrans (reTrans p₁ eqA)
      (reSym (reFib1 hf hg haWf hbWf hPX hPY hPS rfl hPF hPG haP hbP compatEq))
    let eqPi2 := reTrans (reTrans p₂ eqB)
      (reSym (reFib2 hf hg haWf hbWf hPX hPY hPS rfl hPF hPG haP hbP compatEq))
    let eqFib := reFibUnique hf hg hSynWf hFibSynWf hPX hPY hPS rfl hPF hPG hSynP hFibSynP eqPi1 eqPi2
    ⟨rep, eqFib⟩

-- ============================================================
-- Section 4: Public Point Readback API (Zero Axioms)
-- ============================================================

structure PointReadback (X : PureOb) (pt : Ob.top ⟶ X.1) where
  rep      : ExecPointRep X
  rawProof : RawProof
  proof    : pt ≅ rep.decode.1
  hRaw     : proof.raw = rawProof
  hPure    : proof.isPure = true

def readbackPointPure (X : PureOb) (pt : Ob.top ⟶ X.1) (hp : pt.isPure = true)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (PointReadback X pt) :=
  match evalNorm fuel vmFuel (dom := .top) (cod := X.1.raw) pt.raw pt.wf hp NormVal.top with
  | .error e => .error e
  | .ok ⟨_, val, eqRes⟩ =>
    let q := quoteNormValRaw X.1.raw X.1.wf X.2 val
    let eqRight := reSym (reRightId pt.wf rfl X.2 hp)
    let eqFull := reTrans eqRight (reTrans eqRes q.2)
    let prf := Proof.ofPureRawTyped (X := Ob.top) (Y := X.1)
      (f := pt) (g := (ExecPointRep.decode q.1).1) eqFull.raw eqFull.hWf eqFull.hPure
    .ok ⟨q.1, eqFull.raw, prf.1, prf.2.1, prf.2.2⟩

/-- General executable certified readback for any closed morphism into any pure object `X : PureOb`.
    Returns an explicit five-shape representative paired with a pure Protop derivation `pt ≅ rep.decode`. -/
def readbackPoint (X : PureOb) (pt : Ob.top ⟶ X.1)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (PointReadback X pt) :=
  match checkPureMorFast pt.raw pt.wf with
  | none => .error .impureTerm
  | some ⟨hp⟩ => readbackPointPure X pt hp fuel vmFuel

/-- Ergonomic direct certified five-shape point readback (`vmFuel = 0`) using doubling normalizer fuel. -/
def readbackPointAuto (X : PureOb) (pt : Ob.top ⟶ X.1)
    (startFuel : Nat := 64) (maxRounds : Nat := 24) : Except ReadbackError (PointReadback X pt) :=
  runDoublingFuel (fun fuel => readbackPoint X pt fuel 0) startFuel maxRounds

theorem readbackPoint_impure (X : PureOb) {pt : Ob.top ⟶ X.1}
    (h : pt.isPure = false) (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) :
    readbackPoint X pt fuel vmFuel = .error .impureTerm := by
  unfold readbackPoint
  rw [checkPureMorFast_false pt.wf h]

theorem readbackPoint_pureEq (X : PureOb) {pt : Ob.top ⟶ X.1} {fuel vmFuel : Nat}
    {res : PointReadback X pt}
    (h : readbackPoint X pt fuel vmFuel = .ok res) :
    PureEq pt res.rep.decode.1 :=
  let _ := h
  ⟨res.proof, res.hPure⟩

theorem readbackPoint_verifyPureProof (X : PureOb) {pt : Ob.top ⟶ X.1} {fuel vmFuel : Nat}
    {res : PointReadback X pt}
    (h : readbackPoint X pt fuel vmFuel = .ok res) :
    verifyPureProof Ob.top.raw X.1.raw pt.raw res.rep.decode.1.raw res.rawProof =
      some ⟨⟨res.hRaw ▸ res.proof.wf, res.hRaw ▸ res.hPure⟩⟩ := by
  let _ := h
  have hWf : WfProof res.rawProof Ob.top.raw X.1.raw pt.raw res.rep.decode.1.raw := by
    rw [← res.hRaw]; exact res.proof.wf
  have hP : res.rawProof.isPure = true := by
    rw [← res.hRaw]; exact res.hPure
  exact verifyPureProof_complete hWf hP

theorem readbackPoint_nonFuel_mono (X : PureOb) {pt : Ob.top ⟶ X.1}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {r : Except ReadbackError (PointReadback X pt)} (hr : r ≠ .error .outOfFuel)
    (h : readbackPoint X pt fuel₁ vmFuel = r) :
    readbackPoint X pt fuel₂ vmFuel = r := by
  unfold readbackPoint readbackPointPure at h ⊢
  cases hPure : checkPureMorFast pt.raw pt.wf with
  | none =>
    rw [hPure] at h
    exact h
  | some p =>
    rcases p with ⟨hp⟩
    rw [hPure] at h
    dsimp only at h ⊢
    cases hEval : evalNorm fuel₁ vmFuel (dom := .top) (cod := X.1.raw) pt.raw pt.wf hp NormVal.top with
    | error e =>
      rw [hEval] at h
      have hNe : (Except.error e : Except ReadbackError (NormRes .top X.1.raw pt.raw (.id .top))) ≠ .error .outOfFuel := by
        intro hEq
        cases hEq
        rw [← h] at hr
        exact hr rfl
      erw [evalNorm_nonFuel_mono hle pt.raw pt.wf hp NormVal.top hNe hEval]
      exact h
    | ok _ =>
      erw [hEval] at h
      erw [evalNorm_fuel_mono hle pt.raw pt.wf hp NormVal.top hEval]
      exact h

theorem readbackPoint_fuel_mono (X : PureOb) {pt : Ob.top ⟶ X.1}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {res : PointReadback X pt}
    (h : readbackPoint X pt fuel₁ vmFuel = .ok res) :
    readbackPoint X pt fuel₂ vmFuel = .ok res :=
  readbackPoint_nonFuel_mono X hle (by intro hc; cases hc) h

theorem readbackPointAuto_rounds_mono (X : PureOb) {pt : Ob.top ⟶ X.1}
    {startFuel r₁ r₂ : Nat} {res : PointReadback X pt} (hle : r₁ ≤ r₂)
    (h : readbackPointAuto X pt startFuel r₁ = .ok res) :
    readbackPointAuto X pt startFuel r₂ = .ok res :=
  runDoublingFuel_mono (fun fuel => readbackPoint X pt fuel 0) hle h

end Protop.Canonicity
