import Protop.Pure.Core
import Protop.Internal.Core
import Protop.Internal.Logic
import Protop.Eff.Soundness

set_option relaxedAutoImplicit false

namespace Protop.Canonicity

open Protop
open Protop.Internal

private theorem bool_and_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_intro : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

-- ============================================================
-- Section 2: Raw Pure Equivalence Relation Toolkit
-- ============================================================

section RawPureToolkit

open scoped Classical

private theorem isPure_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true :=
  ⟨fun h => ⟨bool_and_left h, bool_and_right h⟩, fun h => bool_and_intro h.1 h.2⟩

def RawPureRel (X Y : RawOb) (f g : RawMor) : Prop :=
  ∃ p : RawProof, WfProof p X Y f g ∧ p.isPure = true

namespace RawPureRel

theorem wf_left {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) : WfMor f X Y :=
  let ⟨_, hWf, _⟩ := h
  (Protop.Eff.wfProof_wfMor hWf).1

theorem wf_right {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) : WfMor g X Y :=
  let ⟨_, hWf, _⟩ := h
  (Protop.Eff.wfProof_wfMor hWf).2

theorem wf_ob {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) : WfOb X ∧ WfOb Y :=
  Protop.Eff.wfOb_of_wfMor h.wf_left

theorem isPure_left {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) : f.isPure = true :=
  let ⟨_, hWf, hp⟩ := h
  (wfProof_endpoints_isPure hWf hp).2.2.1

theorem isPure_right {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) : g.isPure = true :=
  let ⟨_, hWf, hp⟩ := h
  (wfProof_endpoints_isPure hWf hp).2.2.2

theorem isPure_ob {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) :
    X.isPure = true ∧ Y.isPure = true :=
  let ⟨_, hWf, hp⟩ := h
  let hE := wfProof_endpoints_isPure hWf hp
  ⟨hE.1, hE.2.1⟩

theorem refl {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) (hp : f.isPure = true) :
    RawPureRel X Y f f :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hp
  ⟨.refl X Y f, .refl hf, by simp [RawProof.isPure, hX, hY, hp]⟩

theorem sym {X Y : RawOb} {f g : RawMor} (h : RawPureRel X Y f g) : RawPureRel X Y g f :=
  let ⟨p, hWf, hp⟩ := h
  let ⟨hX, hY, hf, hg⟩ := wfProof_endpoints_isPure hWf hp
  ⟨.sym X Y f g p, .sym hWf, by simp [RawProof.isPure, hX, hY, hf, hg, hp]⟩

theorem trans {X Y : RawOb} {f g h : RawMor}
    (h₁ : RawPureRel X Y f g) (h₂ : RawPureRel X Y g h) : RawPureRel X Y f h :=
  let ⟨p, hpWf, hp⟩ := h₁
  let ⟨q, hqWf, hq⟩ := h₂
  let ⟨hX, hY, hf, hg⟩ := wfProof_endpoints_isPure hpWf hp
  let ⟨_, _, _, hh⟩ := wfProof_endpoints_isPure hqWf hq
  ⟨.trans X Y f g h p q, .trans hpWf hqWf, by simp [RawProof.isPure, hX, hY, hf, hg, hh, hp, hq]⟩

theorem cong {X Y Z : RawOb} {f₁ f₂ g₁ g₂ : RawMor}
    (hp : RawPureRel Y Z f₁ f₂) (hq : RawPureRel X Y g₁ g₂) :
    RawPureRel X Z (.comp X Y Z f₁ g₁) (.comp X Y Z f₂ g₂) :=
  let ⟨p, hpWf, hpPure⟩ := hp
  let ⟨q, hqWf, hqPure⟩ := hq
  let ⟨hY, hZ, hf₁, hf₂⟩ := wfProof_endpoints_isPure hpWf hpPure
  let ⟨hX, _, hg₁, hg₂⟩ := wfProof_endpoints_isPure hqWf hqPure
  ⟨.cong X Y Z f₁ f₂ g₁ g₂ p q, .cong hpWf hqWf,
   by simp [RawProof.isPure, hX, hY, hZ, hf₁, hf₂, hg₁, hg₂, hpPure, hqPure]⟩

theorem comp_l {X Y Z : RawOb} {f₁ f₂ g : RawMor}
    (hp : RawPureRel Y Z f₁ f₂) (hg : WfMor g X Y) (hgp : g.isPure = true) :
    RawPureRel X Z (.comp X Y Z f₁ g) (.comp X Y Z f₂ g) :=
  cong hp (refl hg hgp)

theorem comp_r {X Y Z : RawOb} {f g₁ g₂ : RawMor}
    (hf : WfMor f Y Z) (hfp : f.isPure = true) (hq : RawPureRel X Y g₁ g₂) :
    RawPureRel X Z (.comp X Y Z f g₁) (.comp X Y Z f g₂) :=
  cong (refl hf hfp) hq

theorem ass {X Y Z U : RawOb} {f g h : RawMor}
    (hf : WfMor f Z U) (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (hfp : f.isPure = true) (hgp : g.isPure = true) (hhp : h.isPure = true) :
    RawPureRel X U (.comp X Y U (.comp Y Z U f g) h) (.comp X Z U f (.comp X Y Z g h)) :=
  let ⟨hZ, hU⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  let ⟨hX, _⟩ := wfMor_endpoints_isPure hh hhp
  ⟨.ass X Y Z U f g h, .ass hf hg hh,
   by simp [RawProof.isPure, hX, hY, hZ, hU, hfp, hgp, hhp]⟩

theorem ass_sym {X Y Z U : RawOb} {f g h : RawMor}
    (hf : WfMor f Z U) (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (hfp : f.isPure = true) (hgp : g.isPure = true) (hhp : h.isPure = true) :
    RawPureRel X U (.comp X Z U f (.comp X Y Z g h)) (.comp X Y U (.comp Y Z U f g) h) :=
  sym (ass hf hg hh hfp hgp hhp)

theorem leftId {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) (hfp : f.isPure = true) :
    RawPureRel X Y (.comp X Y Y (.id Y) f) f :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  ⟨.leftId X Y f, .leftId hf, by simp [RawProof.isPure, hX, hY, hfp]⟩

theorem rightId {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) (hfp : f.isPure = true) :
    RawPureRel X Y (.comp X X Y f (.id X)) f :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  ⟨.rightId X Y f, .rightId hf, by simp [RawProof.isPure, hX, hY, hfp]⟩

theorem term {X : RawOb} {f g : RawMor}
    (hf : WfMor f X .top) (hg : WfMor g X .top)
    (hfp : f.isPure = true) (hgp : g.isPure = true) :
    RawPureRel X .top f g :=
  let ⟨hX, _⟩ := wfMor_endpoints_isPure hf hfp
  ⟨.term X f g, .term hf hg, by simp [RawProof.isPure, hX, hfp, hgp]⟩

theorem bang_comp {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) (hfp : f.isPure = true) :
    RawPureRel X .top (.comp X Y .top (.bang Y) f) (.bang X) :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hbX, hbY⟩ := Protop.Eff.wfOb_of_wfMor hf
  term (.comp (.bang hbY) hf) (.bang hbX) (by simp [RawOb.isPure, RawMor.isPure, hX, hY, hfp]) hX

theorem comp_top_id {f : RawMor} (hf : WfMor f .top .top) (hfp : f.isPure = true) :
    RawPureRel .top .top f (.id .top) :=
  term hf (.id .top) hfp rfl

theorem pi1Pi2 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (hfp : f.isPure = true) (hgp : g.isPure = true) :
    RawPureRel (.fib X Y S f g) S
      (.comp (.fib X Y S f g) X S f (.pi1 X Y S f g))
      (.comp (.fib X Y S f g) Y S g (.pi2 X Y S f g)) :=
  let ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  ⟨.pi1Pi2 X Y S f g, .pi1Pi2 hf hg, by simp [RawProof.isPure, hX, hY, hS, hfp, hgp]⟩

theorem fib1 {X Y S Z : RawOb} {f g u v : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true)
    (hp : RawPureRel Z S (.comp Z X S f u) (.comp Z Y S g v)) :
    RawPureRel Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v hp.choose)) u :=
  let ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  let ⟨hZ, _⟩ := wfMor_endpoints_isPure hu hup
  ⟨.fib1 X Y S Z f g u v hp.choose, .fib1 hf hg hu hv hp.choose_spec.1,
   by simp [RawProof.isPure, hX, hY, hS, hZ, hfp, hgp, hup, hvp, hp.choose_spec.2]⟩

theorem fib2 {X Y S Z : RawOb} {f g u v : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true)
    (hp : RawPureRel Z S (.comp Z X S f u) (.comp Z Y S g v)) :
    RawPureRel Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v hp.choose)) v :=
  let ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  let ⟨hZ, _⟩ := wfMor_endpoints_isPure hu hup
  ⟨.fib2 X Y S Z f g u v hp.choose, .fib2 hf hg hu hv hp.choose_spec.1,
   by simp [RawProof.isPure, hX, hY, hS, hZ, hfp, hgp, hup, hvp, hp.choose_spec.2]⟩

theorem fib1_with {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hpWf : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true) (hpp : p.isPure = true) :
    RawPureRel Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p)) u :=
  let ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  let ⟨hZ, _⟩ := wfMor_endpoints_isPure hu hup
  ⟨.fib1 X Y S Z f g u v p, .fib1 hf hg hu hv hpWf,
   by simp [RawProof.isPure, hX, hY, hS, hZ, hfp, hgp, hup, hvp, hpp]⟩

theorem fib2_with {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hpWf : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true) (hpp : p.isPure = true) :
    RawPureRel Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p)) v :=
  let ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  let ⟨hZ, _⟩ := wfMor_endpoints_isPure hu hup
  ⟨.fib2 X Y S Z f g u v p, .fib2 hf hg hu hv hpWf,
   by simp [RawProof.isPure, hX, hY, hS, hZ, hfp, hgp, hup, hvp, hpp]⟩

theorem fibUnique {X Y S Z : RawOb} {f g a b : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (ha : WfMor a Z (.fib X Y S f g)) (hb : WfMor b Z (.fib X Y S f g))
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hap : a.isPure = true) (hbp : b.isPure = true)
    (hp₁ : RawPureRel Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
                          (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b))
    (hp₂ : RawPureRel Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
                          (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b)) :
    RawPureRel Z (.fib X Y S f g) a b :=
  let ⟨p₁, hp₁Wf, hp₁p⟩ := hp₁
  let ⟨p₂, hp₂Wf, hp₂p⟩ := hp₂
  let ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  let ⟨hZ, _⟩ := wfMor_endpoints_isPure ha hap
  ⟨.fibUnique X Y S Z f g a b p₁ p₂, .fibUnique hf hg ha hb hp₁Wf hp₂Wf,
   by simp [RawProof.isPure, hX, hY, hS, hZ, hfp, hgp, hap, hbp, hp₁p, hp₂p]⟩

theorem prod_wf {X Y : RawOb} (hX : WfOb X) (hY : WfOb Y) : WfOb (rawProd X Y) :=
  .fib hX hY .top (.bang hX) (.bang hY)

theorem prod_isPure {X Y : RawOb} (hX : X.isPure = true) (hY : Y.isPure = true) :
    (rawProd X Y).isPure = true := by
  simp [RawOb.isPure, RawMor.isPure, hX, hY]

theorem pair_wf {Z X Y : RawOb} {u v : RawMor} (hu : WfMor u Z X) (hv : WfMor v Z Y) :
    WfMor (rawPair Z X Y u v) Z (rawProd X Y) :=
  let hX := (Protop.Eff.wfOb_of_wfMor hu).2
  let hY := (Protop.Eff.wfOb_of_wfMor hv).2
  .fib (.bang hX) (.bang hY) hu hv (.term (.comp (.bang hX) hu) (.comp (.bang hY) hv))

theorem pair_isPure {Z X Y : RawOb} {u v : RawMor}
    (hZ : Z.isPure = true) (hX : X.isPure = true) (hY : Y.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true) :
    (rawPair Z X Y u v).isPure = true := by
  simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, *]

theorem pair1 {Z X Y : RawOb} {u v : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hup : u.isPure = true) (hvp : v.isPure = true) :
    RawPureRel Z X (.comp Z (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) (rawPair Z X Y u v)) u :=
  let ⟨hZ, hX⟩ := wfMor_endpoints_isPure hu hup
  let ⟨_, hY⟩ := wfMor_endpoints_isPure hv hvp
  let hXb := (Protop.Eff.wfOb_of_wfMor hu).2
  let hYb := (Protop.Eff.wfOb_of_wfMor hv).2
  fib1_with (.bang hXb) (.bang hYb) hu hv
    (.term (.comp (.bang hXb) hu) (.comp (.bang hYb) hv))
    hX hY hup hvp (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, *])

theorem pair2 {Z X Y : RawOb} {u v : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hup : u.isPure = true) (hvp : v.isPure = true) :
    RawPureRel Z Y (.comp Z (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) (rawPair Z X Y u v)) v :=
  let ⟨hZ, hX⟩ := wfMor_endpoints_isPure hu hup
  let ⟨_, hY⟩ := wfMor_endpoints_isPure hv hvp
  let hXb := (Protop.Eff.wfOb_of_wfMor hu).2
  let hYb := (Protop.Eff.wfOb_of_wfMor hv).2
  fib2_with (.bang hXb) (.bang hYb) hu hv
    (.term (.comp (.bang hXb) hu) (.comp (.bang hYb) hv))
    hX hY hup hvp (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, *])

theorem pairUnique {Z X Y : RawOb} {a b : RawMor}
    (ha : WfMor a Z (rawProd X Y)) (hb : WfMor b Z (rawProd X Y))
    (hap : a.isPure = true) (hbp : b.isPure = true)
    (h₁ : RawPureRel Z X (.comp Z (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) a)
                         (.comp Z (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) b))
    (h₂ : RawPureRel Z Y (.comp Z (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) a)
                         (.comp Z (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) b)) :
    RawPureRel Z (rawProd X Y) a b :=
  let hX := (Protop.Eff.wfOb_of_wfMor ha).2
  match hX with
  | .fib hXb hYb _ _ _ =>
    let ⟨_, hProdp⟩ := wfMor_endpoints_isPure ha hap
    let hXp : X.isPure = true := bool_and_left (bool_and_left (bool_and_left (bool_and_left hProdp)))
    let hYp : Y.isPure = true := bool_and_right (bool_and_left (bool_and_left (bool_and_left hProdp)))
    fibUnique (.bang hXb) (.bang hYb) ha hb hXp hYp hap hbp h₁ h₂

theorem pairCong {Z X Y : RawOb} {u₁ u₂ v₁ v₂ : RawMor}
    (hu : RawPureRel Z X u₁ u₂) (hv : RawPureRel Z Y v₁ v₂) :
    RawPureRel Z (rawProd X Y) (rawPair Z X Y u₁ v₁) (rawPair Z X Y u₂ v₂) :=
  let h₁ := trans (pair1 hu.wf_left hv.wf_left hu.isPure_left hv.isPure_left)
    (trans hu (sym (pair1 hu.wf_right hv.wf_right hu.isPure_right hv.isPure_right)))
  let h₂ := trans (pair2 hu.wf_left hv.wf_left hu.isPure_left hv.isPure_left)
    (trans hv (sym (pair2 hu.wf_right hv.wf_right hu.isPure_right hv.isPure_right)))
  pairUnique (pair_wf hu.wf_left hv.wf_left) (pair_wf hu.wf_right hv.wf_right)
    (pair_isPure hu.isPure_ob.1 hu.isPure_ob.2 hv.isPure_ob.2 hu.isPure_left hv.isPure_left)
    (pair_isPure hu.isPure_ob.1 hu.isPure_ob.2 hv.isPure_ob.2 hu.isPure_right hv.isPure_right)
    h₁ h₂

theorem pairComp {W Z X Y : RawOb} {u v w : RawMor}
    (hu : WfMor u Z X) (hv : WfMor v Z Y) (hw : WfMor w W Z)
    (hup : u.isPure = true) (hvp : v.isPure = true) (hwp : w.isPure = true) :
    RawPureRel W (rawProd X Y)
      (.comp W Z (rawProd X Y) (rawPair Z X Y u v) w)
      (rawPair W X Y (.comp W Z X u w) (.comp W Z Y v w)) :=
  let hX := (Protop.Eff.wfOb_of_wfMor hu).2
  let hY := (Protop.Eff.wfOb_of_wfMor hv).2
  let ⟨hZ, hXp⟩ := wfMor_endpoints_isPure hu hup
  let ⟨_, hYp⟩ := wfMor_endpoints_isPure hv hvp
  let ⟨hW, _⟩ := wfMor_endpoints_isPure hw hwp
  let pi1Wf : WfMor (.pi1 X Y .top (.bang X) (.bang Y)) (rawProd X Y) X := .pi1 (.bang hX) (.bang hY)
  let pi2Wf : WfMor (.pi2 X Y .top (.bang X) (.bang Y)) (rawProd X Y) Y := .pi2 (.bang hX) (.bang hY)
  let pi1P : (RawMor.pi1 X Y .top (.bang X) (.bang Y)).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let pi2P : (RawMor.pi2 X Y .top (.bang X) (.bang Y)).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let uwWf : WfMor (.comp W Z X u w) W X := .comp hu hw
  let vwWf : WfMor (.comp W Z Y v w) W Y := .comp hv hw
  let uwP : (RawMor.comp W Z X u w).isPure = true := by simp [RawMor.isPure, *]
  let vwP : (RawMor.comp W Z Y v w).isPure = true := by simp [RawMor.isPure, *]
  let h1 := trans (sym (ass pi1Wf (pair_wf hu hv) hw pi1P (pair_isPure hZ hXp hYp hup hvp) hwp))
    (trans (comp_l (pair1 hu hv hup hvp) hw hwp) (sym (pair1 uwWf vwWf uwP vwP)))
  let h2 := trans (sym (ass pi2Wf (pair_wf hu hv) hw pi2P (pair_isPure hZ hXp hYp hup hvp) hwp))
    (trans (comp_l (pair2 hu hv hup hvp) hw hwp) (sym (pair2 uwWf vwWf uwP vwP)))
  pairUnique (.comp (pair_wf hu hv) hw) (pair_wf uwWf vwWf)
    (by simp [RawMor.isPure, RawOb.isPure, RawProof.isPure, *])
    (pair_isPure hW hXp hYp uwP vwP)
    h1 h2

theorem prodMap_wf {P₁ Q₁ P₂ Q₂ : RawOb} {u v : RawMor}
    (hu : WfMor u P₁ P₂) (hv : WfMor v Q₁ Q₂) :
    WfMor (rawProdMap P₁ Q₁ P₂ Q₂ u v) (rawProd P₁ Q₁) (rawProd P₂ Q₂) :=
  let ⟨hP₁, _⟩ := Protop.Eff.wfOb_of_wfMor hu
  let ⟨hQ₁, _⟩ := Protop.Eff.wfOb_of_wfMor hv
  pair_wf (.comp hu (.pi1 (.bang hP₁) (.bang hQ₁))) (.comp hv (.pi2 (.bang hP₁) (.bang hQ₁)))

theorem prodMap_isPure {P₁ Q₁ P₂ Q₂ : RawOb} {u v : RawMor}
    (hP₁ : P₁.isPure = true) (hQ₁ : Q₁.isPure = true)
    (hP₂ : P₂.isPure = true) (hQ₂ : Q₂.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true) :
    (rawProdMap P₁ Q₁ P₂ Q₂ u v).isPure = true := by
  simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, *]

theorem prodMap_pair {Γ P₁ Q₁ P₂ Q₂ : RawOb} {u v a b : RawMor}
    (hu : WfMor u P₁ P₂) (hv : WfMor v Q₁ Q₂)
    (ha : WfMor a Γ P₁) (hb : WfMor b Γ Q₁)
    (hup : u.isPure = true) (hvp : v.isPure = true)
    (hap : a.isPure = true) (hbp : b.isPure = true) :
    RawPureRel Γ (rawProd P₂ Q₂)
      (.comp Γ (rawProd P₁ Q₁) (rawProd P₂ Q₂) (rawProdMap P₁ Q₁ P₂ Q₂ u v) (rawPair Γ P₁ Q₁ a b))
      (rawPair Γ P₂ Q₂ (.comp Γ P₁ P₂ u a) (.comp Γ Q₁ Q₂ v b)) :=
  let ⟨hP₁, hP₂⟩ := wfMor_endpoints_isPure hu hup
  let ⟨hQ₁, hQ₂⟩ := wfMor_endpoints_isPure hv hvp
  let ⟨hΓ, _⟩ := wfMor_endpoints_isPure ha hap
  let ⟨hP₁b, _⟩ := Protop.Eff.wfOb_of_wfMor hu
  let ⟨hQ₁b, _⟩ := Protop.Eff.wfOb_of_wfMor hv
  let p₁ : RawMor := .pi1 P₁ Q₁ .top (.bang P₁) (.bang Q₁)
  let p₂ : RawMor := .pi2 P₁ Q₁ .top (.bang P₁) (.bang Q₁)
  let hp₁Wf : WfMor p₁ (rawProd P₁ Q₁) P₁ := .pi1 (.bang hP₁b) (.bang hQ₁b)
  let hp₂Wf : WfMor p₂ (rawProd P₁ Q₁) Q₁ := .pi2 (.bang hP₁b) (.bang hQ₁b)
  let hp₁P : p₁.isPure = true := by simp [p₁, RawMor.isPure, RawOb.isPure, *]
  let hp₂P : p₂.isPure = true := by simp [p₂, RawMor.isPure, RawOb.isPure, *]
  let hupP : (RawMor.comp (rawProd P₁ Q₁) P₁ P₂ u p₁).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let hvpP : (RawMor.comp (rawProd P₁ Q₁) Q₁ Q₂ v p₂).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let step : RawPureRel Γ (rawProd P₂ Q₂)
      (.comp Γ (rawProd P₁ Q₁) (rawProd P₂ Q₂) (rawProdMap P₁ Q₁ P₂ Q₂ u v) (rawPair Γ P₁ Q₁ a b))
      (rawPair Γ P₂ Q₂
        (.comp Γ (rawProd P₁ Q₁) P₂ (.comp (rawProd P₁ Q₁) P₁ P₂ u p₁) (rawPair Γ P₁ Q₁ a b))
        (.comp Γ (rawProd P₁ Q₁) Q₂ (.comp (rawProd P₁ Q₁) Q₁ Q₂ v p₂) (rawPair Γ P₁ Q₁ a b))) :=
    pairComp (.comp hu hp₁Wf) (.comp hv hp₂Wf) (pair_wf ha hb) hupP hvpP (pair_isPure hΓ hP₁ hQ₁ hap hbp)
  let hL := trans (ass hu hp₁Wf (pair_wf ha hb) hup hp₁P (pair_isPure hΓ hP₁ hQ₁ hap hbp))
    (comp_r hu hup (pair1 ha hb hap hbp))
  let hR := trans (ass hv hp₂Wf (pair_wf ha hb) hvp hp₂P (pair_isPure hΓ hP₁ hQ₁ hap hbp))
    (comp_r hv hvp (pair2 ha hb hap hbp))
  trans step (pairCong hL hR)

theorem diag_wf {X : RawOb} (hX : WfOb X) : WfMor (rawDiag X) X (rawProd X X) :=
  pair_wf (.id hX) (.id hX)

theorem diag_isPure {X : RawOb} (hX : X.isPure = true) : (rawDiag X).isPure = true :=
  pair_isPure hX hX hX hX hX

theorem diag_comp {Γ X : RawOb} {t : RawMor} (ht : WfMor t Γ X) (htp : t.isPure = true) :
    RawPureRel Γ (rawProd X X) (.comp Γ X (rawProd X X) (rawDiag X) t) (rawPair Γ X X t t) :=
  let ⟨_, hX⟩ := wfMor_endpoints_isPure ht htp
  let hXb := (Protop.Eff.wfOb_of_wfMor ht).2
  trans (pairComp (.id hXb) (.id hXb) ht hX hX htp)
    (pairCong (leftId ht htp) (leftId ht htp))

theorem curryEval_raw {X Y Z : RawOb} {f : RawMor} {q : RawProof}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hf : WfMor f (rawProd Z X) Y)
    (hq : WfProof q (rawProd Z X) .top
      (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))))
    (hXp : X.isPure = true) (hYp : Y.isPure = true) (hZp : Z.isPure = true)
    (hfp : f.isPure = true) (hqp : q.isPure = true) :
    RawPureRel (rawProd Z X) Y
      (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f :=
  ⟨.curryEval X Y Z f q, .curryEval hX hY hZ hf hq,
   by simp [RawProof.isPure, hXp, hYp, hZp, hfp, hqp]⟩

theorem betaExp {Γ X Y Z : RawOb} {f z x : RawMor}
    (hf : WfMor f (rawProd Z X) Y) (hz : WfMor z Γ Z) (hx : WfMor x Γ X)
    (hfp : f.isPure = true) (hzp : z.isPure = true) (hxp : x.isPure = true) :
    RawPureRel Γ Y
      (.comp Γ (rawProd (.exp Y X) X) Y (.eval X Y)
        (rawPair Γ (.exp Y X) X (.comp Γ Z (.exp Y X) (.curry X Y Z f) z) x))
      (.comp Γ (rawProd Z X) Y f (rawPair Γ Z X z x)) :=
  let ⟨hΓ, hZ⟩ := wfMor_endpoints_isPure hz hzp
  let ⟨_, hX⟩ := wfMor_endpoints_isPure hx hxp
  let ⟨_, hY⟩ := wfMor_endpoints_isPure hf hfp
  let hZb := (Protop.Eff.wfOb_of_wfMor hz).2
  let hXb := (Protop.Eff.wfOb_of_wfMor hx).2
  let hYb := (Protop.Eff.wfOb_of_wfMor hf).2
  let hexpB := WfOb.exp hYb hXb
  let hexpP : (RawOb.exp Y X).isPure = true := by simp [RawOb.isPure, *]
  let hCurryWf : WfMor (.curry X Y Z f) Z (.exp Y X) := .curry hXb hYb hZb hf
  let hCurryP : (RawMor.curry X Y Z f).isPure = true := by simp [RawMor.isPure, *]
  let qRaw : RawProof := .term (rawProd Z X)
    (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
      (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
    (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X)))
  let qWf : WfProof qRaw (rawProd Z X) .top
      (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) :=
    .term (.comp (.bang hexpB) (.comp hCurryWf (.pi1 (.bang hZb) (.bang hXb))))
      (.comp (.bang hXb) (.pi2 (.bang hZb) (.bang hXb)))
  let qPure : qRaw.isPure = true := by
    simp [qRaw, RawProof.isPure, RawMor.isPure, RawOb.isPure, *]
  let med : RawMor := .fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
    (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
    (.pi2 Z X .top (.bang Z) (.bang X)) qRaw
  let medWf : WfMor med (rawProd Z X) (rawProd (.exp Y X) X) :=
    .fib (.bang hexpB) (.bang hXb) (.comp hCurryWf (.pi1 (.bang hZb) (.bang hXb)))
      (.pi2 (.bang hZb) (.bang hXb)) qWf
  let medP : med.isPure = true := by
    simp [med, RawMor.isPure, RawOb.isPure, *]
  let czWf : WfMor (.comp Γ Z (.exp Y X) (.curry X Y Z f) z) Γ (.exp Y X) := .comp hCurryWf hz
  let czP : (RawMor.comp Γ Z (.exp Y X) (.curry X Y Z f) z).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let lhsPair := rawPair Γ (.exp Y X) X (.comp Γ Z (.exp Y X) (.curry X Y Z f) z) x
  let rhsComp := RawMor.comp Γ (rawProd Z X) (rawProd (.exp Y X) X) med (rawPair Γ Z X z x)
  let pi1E : WfMor (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) (rawProd (.exp Y X) X) (.exp Y X) :=
    .pi1 (.bang hexpB) (.bang hXb)
  let pi2E : WfMor (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) (rawProd (.exp Y X) X) X :=
    .pi2 (.bang hexpB) (.bang hXb)
  let pi1EP : (RawMor.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let pi2EP : (RawMor.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)).isPure = true := by
    simp [RawMor.isPure, RawOb.isPure, *]
  let hMed1 : RawPureRel Γ (.exp Y X) (.comp Γ (rawProd (.exp Y X) X) (.exp Y X) (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) lhsPair)
      (.comp Γ (rawProd (.exp Y X) X) (.exp Y X) (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) rhsComp) :=
    let hA := pair1 czWf hx czP hxp
    let hB1 := ass_sym pi1E medWf (pair_wf hz hx) pi1EP medP (pair_isPure hΓ hZ hX hzp hxp)
    let hB2 := comp_l (fib1_with (.bang hexpB) (.bang hXb) (.comp hCurryWf (.pi1 (.bang hZb) (.bang hXb)))
      (.pi2 (.bang hZb) (.bang hXb)) qWf hexpP hX
      (by simp [RawMor.isPure, RawOb.isPure, *]) (by simp [RawMor.isPure, RawOb.isPure, *]) qPure)
      (pair_wf hz hx) (pair_isPure hΓ hZ hX hzp hxp)
    let hB3 := ass hCurryWf (.pi1 (.bang hZb) (.bang hXb)) (pair_wf hz hx)
      hCurryP (by simp [RawMor.isPure, RawOb.isPure, *]) (pair_isPure hΓ hZ hX hzp hxp)
    let hB4 := comp_r hCurryWf hCurryP (pair1 hz hx hzp hxp)
    trans hA (sym (trans hB1 (trans hB2 (trans hB3 hB4))))
  let hMed2 : RawPureRel Γ X (.comp Γ (rawProd (.exp Y X) X) X (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) lhsPair)
      (.comp Γ (rawProd (.exp Y X) X) X (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) rhsComp) :=
    let hA := pair2 czWf hx czP hxp
    let hB1 := ass_sym pi2E medWf (pair_wf hz hx) pi2EP medP (pair_isPure hΓ hZ hX hzp hxp)
    let hB2 := comp_l (fib2_with (.bang hexpB) (.bang hXb) (.comp hCurryWf (.pi1 (.bang hZb) (.bang hXb)))
      (.pi2 (.bang hZb) (.bang hXb)) qWf hexpP hX
      (by simp [RawMor.isPure, RawOb.isPure, *]) (by simp [RawMor.isPure, RawOb.isPure, *]) qPure)
      (pair_wf hz hx) (pair_isPure hΓ hZ hX hzp hxp)
    let hB3 := pair2 hz hx hzp hxp
    trans hA (sym (trans hB1 (trans hB2 hB3)))
  let hPairEq : RawPureRel Γ (rawProd (.exp Y X) X) lhsPair rhsComp :=
    pairUnique (pair_wf czWf hx) (.comp medWf (pair_wf hz hx))
      (pair_isPure hΓ hexpP hX czP hxp)
      (by simp [rhsComp, RawMor.isPure, RawOb.isPure, RawProof.isPure, *])
      hMed1 hMed2
  let hEvalWf : WfMor (.eval X Y) (rawProd (.exp Y X) X) Y := .eval hXb hYb
  let hEvalP : (RawMor.eval X Y).isPure = true := by simp [RawMor.isPure, *]
  let hCE := curryEval_raw hXb hYb hZb hf qWf hX hY hZ hfp qPure
  trans (comp_r hEvalWf hEvalP hPairEq)
    (trans (ass_sym hEvalWf medWf (pair_wf hz hx) hEvalP medP (pair_isPure hΓ hZ hX hzp hxp))
      (comp_l hCE (pair_wf hz hx) (pair_isPure hΓ hZ hX hzp hxp)))

theorem recZ {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hzp : z.isPure = true) (hsp : s.isPure = true) :
    RawPureRel .top X (.comp .top .nat X (.natRec X z s) .zero) z :=
  let ⟨_, hX⟩ := wfMor_endpoints_isPure hz hzp
  ⟨.recZ X z s, .recZ hz hs, by simp [RawProof.isPure, hX, hzp, hsp]⟩

theorem recS {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hzp : z.isPure = true) (hsp : s.isPure = true) :
    RawPureRel .nat X (.comp .nat .nat X (.natRec X z s) .suc) (.comp .nat X X s (.natRec X z s)) :=
  let ⟨_, hX⟩ := wfMor_endpoints_isPure hz hzp
  ⟨.recS X z s, .recS hz hs, by simp [RawProof.isPure, hX, hzp, hsp]⟩

theorem recUnique {X : RawOb} {z s f : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X) (hf : WfMor f .nat X)
    (hzp : z.isPure = true) (hsp : s.isPure = true) (hfp : f.isPure = true)
    (hpz : RawPureRel .top X (.comp .top .nat X f .zero) z)
    (hps : RawPureRel .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f)) :
    RawPureRel .nat X f (.natRec X z s) :=
  let ⟨pz, hpzWf, hpzp⟩ := hpz
  let ⟨ps, hpsWf, hpsp⟩ := hps
  let ⟨_, hX⟩ := wfMor_endpoints_isPure hz hzp
  ⟨.recUnique X z s f pz ps, .recUnique hz hs hf hpzWf hpsWf,
   by simp [RawProof.isPure, hX, hzp, hsp, hfp, hpzp, hpsp]⟩

theorem chiComm {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hfp : f.isPure = true) (hmp : mono.isPure = true) :
    RawPureRel X .omega (.comp X Y .omega (.chi X Y f mono) f) (.comp X .top .omega .true (.bang X)) :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  ⟨.chiComm X Y f mono, .chiComm hf hMono, by simp [RawProof.isPure, hX, hY, hfp, hmp]⟩

theorem omegaFactor {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hfp : f.isPure = true) (hmp : mono.isPure = true) :
    RawPureRel (.fib Y .top .omega (.chi X Y f mono) .true) Y
      (.comp (.fib Y .top .omega (.chi X Y f mono) .true) X Y f (.omega X Y f mono))
      (.pi1 Y .top .omega (.chi X Y f mono) .true) :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  ⟨.omegaFactor X Y f mono, .omegaFactor hf hMono, by simp [RawProof.isPure, hX, hY, hfp, hmp]⟩

theorem toMonic {X Y Z : RawOb} {f u v : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hfp : f.isPure = true) (hmp : mono.isPure = true)
    (hp : RawPureRel Z Y (.comp Z X Y f u) (.comp Z X Y f v)) :
    RawPureRel Z X u v :=
  let hu := match hp.wf_left with | .comp _ g => g
  let hv := match hp.wf_right with | .comp _ g => g
  let hup := bool_and_right hp.isPure_left
  let hvp := bool_and_right hp.isPure_right
  let ⟨p, hpWf, hpp⟩ := hp
  let ⟨hZ, hX⟩ := wfMor_endpoints_isPure hu hup
  let ⟨_, hY⟩ := wfMor_endpoints_isPure hf hfp
  let w : RawMor := .fib X X Y Z f f u v p
  let hwWf : WfMor w Z (.fib X X Y f f) := .fib hf hf hu hv hpWf
  let hwP : w.isPure = true := by simp [w, RawMor.isPure, hX, hY, hZ, hfp, hup, hvp, hpp]
  let h1 := fib1_with hf hf hu hv hpWf hfp hfp hup hvp hpp
  let h2 := fib2_with hf hf hu hv hpWf hfp hfp hup hvp hpp
  let hMid : RawPureRel Z X (.comp Z (.fib X X Y f f) X (.pi1 X X Y f f) w)
      (.comp Z (.fib X X Y f f) X (.pi2 X X Y f f) w) :=
    comp_l ⟨mono, hMono, hmp⟩ hwWf hwP
  trans (sym h1) (trans hMid h2)

theorem chiUnique {Y : RawOb} {f g u v : RawMor}
    (hf : WfMor f Y .omega) (hg : WfMor g Y .omega)
    (hu : WfMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true))
    (hv : WfMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true))
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true)
    (hp₁ : RawPureRel (.fib Y .top .omega f .true) Y
      (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y
        (.pi1 Y .top .omega g .true) u)
      (.pi1 Y .top .omega f .true))
    (hp₂ : RawPureRel (.fib Y .top .omega g .true) Y
      (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y
        (.pi1 Y .top .omega f .true) v)
      (.pi1 Y .top .omega g .true)) :
    RawPureRel Y .omega f g :=
  let ⟨p₁, hp₁Wf, hp₁p⟩ := hp₁
  let ⟨p₂, hp₂Wf, hp₂p⟩ := hp₂
  let ⟨hY, _⟩ := wfMor_endpoints_isPure hf hfp
  ⟨.chiUnique Y f g u v p₁ p₂, .chiUnique hf hg hu hv hp₁Wf hp₂Wf,
   by simp [RawProof.isPure, hY, hfp, hgp, hup, hvp, hp₁p, hp₂p]⟩

theorem imIntro {E B : RawOb} {p : RawMor} (hp : WfMor p E B) (hpp : p.isPure = true) :
    RawPureRel E .omega (.comp E B .omega (.im E B p) p) (.comp E .top .omega .true (.bang E)) :=
  let ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  ⟨.imIntro E B p, .imIntro hp, by simp [RawProof.isPure, hE, hB, hpp]⟩

theorem imElim {E B : RawOb} {p ψ : RawMor}
    (hp : WfMor p E B) (hψ : WfMor ψ B .omega)
    (hpp : p.isPure = true) (hψp : ψ.isPure = true)
    (hh : RawPureRel E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E))) :
    RawPureRel (rawImComp E B p) .omega
      (.comp (rawImComp E B p) B .omega ψ (.pi1 B .top .omega (.im E B p) .true))
      (.comp (rawImComp E B p) .top .omega .true (.bang (rawImComp E B p))) :=
  let ⟨h, hhWf, hhp⟩ := hh
  let ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  ⟨.imElim E B p ψ h, .imElim hp hψ hhWf, by simp [RawProof.isPure, hE, hB, hpp, hψp, hhp]⟩

theorem imElimParam {P E B : RawOb} {p ρ : RawMor}
    (hP : WfOb P) (hp : WfMor p E B) (hρ : WfMor ρ (rawProd P (rawImComp E B p)) .omega)
    (hPp : P.isPure = true) (hpp : p.isPure = true) (hρp : ρ.isPure = true)
    (hh : RawPureRel (rawProd P E) .omega
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
      (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E)))) :
    RawPureRel (rawProd P (rawImComp E B p)) .omega
      ρ
      (.comp (rawProd P (rawImComp E B p)) .top .omega .true (.bang (rawProd P (rawImComp E B p)))) :=
  let ⟨h, hhWf, hhp⟩ := hh
  let ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  ⟨.imElimParam P E B p ρ h, .imElimParam hP hp hρ hhWf,
   by simp [RawProof.isPure, hPp, hE, hB, hpp, hρp, hhp]⟩

theorem imDescParamBeta_with {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hZ : WfOb Z) (hp : WfMor p E B) (hf : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))))
    (hPp : P.isPure = true) (hZp : Z.isPure = true) (hpp : p.isPure = true)
    (hfp : f.isPure = true) (hRespp : hResp.isPure = true) :
    RawPureRel (rawProd P E) Z
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z
        (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
      f :=
  let ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  ⟨.imDescParamBeta P E B Z p f hResp, .imDescParamBeta hP hZ hp hf hRespWf,
   by simp [RawProof.isPure, hPp, hE, hB, hZp, hpp, hfp, hRespp]⟩

theorem diagElim {Γ X : RawOb} {mono : RawProof} {t u : RawMor}
    (hΓ : WfOb Γ) (hX : WfOb X)
    (hMono : WfProof mono (.fib X X (rawProd X X) (rawDiag X) (rawDiag X)) X
      (.pi1 X X (rawProd X X) (rawDiag X) (rawDiag X))
      (.pi2 X X (rawProd X X) (rawDiag X) (rawDiag X)))
    (ht : WfMor t Γ X) (hu : WfMor u Γ X)
    (hΓp : Γ.isPure = true) (hXp : X.isPure = true) (hmp : mono.isPure = true)
    (htp : t.isPure = true) (hup : u.isPure = true)
    (hh : RawPureRel Γ .omega
      (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
      (.comp Γ .top .omega .true (.bang Γ))) :
    RawPureRel Γ X t u :=
  let ⟨h, hhWf, hhp⟩ := hh
  ⟨.diagElim Γ X mono t u h, .diagElim hΓ hX hMono ht hu hhWf,
   by simp [RawProof.isPure, hΓp, hXp, hmp, htp, hup, hhp]⟩

theorem imComp_wf {E B : RawOb} {p : RawMor} (hp : WfMor p E B) : WfOb (rawImComp E B p) :=
  .fib (Protop.Eff.wfOb_of_wfMor hp).2 .top .omega (.im hp) .true

theorem imComp_isPure {E B : RawOb} {p : RawMor}
    (hE : E.isPure = true) (hB : B.isPure = true) (hp : p.isPure = true) :
    (rawImComp E B p).isPure = true := by
  simp [RawOb.isPure, RawMor.isPure, hE, hB, hp]

theorem imLift_wf {E B : RawOb} {p : RawMor} (hp : WfMor p E B) :
    WfMor (rawImLift E B p) E (rawImComp E B p) :=
  let hE := (Protop.Eff.wfOb_of_wfMor hp).1
  .fib (.im hp) .true hp (.bang hE) (.imIntro hp)

theorem imLift_isPure {E B : RawOb} {p : RawMor}
    (hE : E.isPure = true) (hB : B.isPure = true) (hp : p.isPure = true) :
    (rawImLift E B p).isPure = true := by
  simp [RawMor.isPure, RawOb.isPure, RawProof.isPure, hE, hB, hp]

theorem imParamMap_wf {P E B : RawOb} {p : RawMor} (hP : WfOb P) (hp : WfMor p E B) :
    WfMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) :=
  prodMap_wf (.id hP) (imLift_wf hp)

theorem imParamMap_isPure {P E B : RawOb} {p : RawMor}
    (hP : P.isPure = true) (hE : E.isPure = true) (hB : B.isPure = true) (hp : p.isPure = true) :
    (rawImParamMap P E B p).isPure = true := by
  simp [RawMor.isPure, RawOb.isPure, RawProof.isPure, *]

theorem imParamMap_pair {Γ P E B : RawOb} {p u v : RawMor}
    (hP : WfOb P) (hp : WfMor p E B) (hu : WfMor u Γ P) (hv : WfMor v Γ E)
    (hPp : P.isPure = true) (hpp : p.isPure = true) (hup : u.isPure = true) (hvp : v.isPure = true) :
    RawPureRel Γ (rawProd P (rawImComp E B p))
      (.comp Γ (rawProd P E) (rawProd P (rawImComp E B p)) (rawImParamMap P E B p) (rawPair Γ P E u v))
      (rawPair Γ P (rawImComp E B p) u (.comp Γ E (rawImComp E B p) (rawImLift E B p) v)) :=
  let ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  let ⟨hΓ, _⟩ := wfMor_endpoints_isPure hu hup
  let step := prodMap_pair (.id hP) (imLift_wf hp) hu hv hPp (imLift_isPure hE hB hpp) hup hvp
  trans step (pairCong (leftId hu hup) (refl (.comp (imLift_wf hp) hv)
    (by simp [RawMor.isPure, RawOb.isPure, RawProof.isPure, *])))

end RawPureRel

end RawPureToolkit

-- ============================================================
-- Section 3: Freyd Gluing Carrier & Logical Relation
-- ============================================================

section FreydGluing

open scoped Classical

@[reducible] def GlueCarrier : RawOb → Type 0
  | .top => Unit
  | .nat => Nat
  | .omega => RawMor × Prop
  | .fib X Y _ _ _ => RawMor × GlueCarrier X × GlueCarrier Y
  | .exp Y X => RawMor × (GlueCarrier X → GlueCarrier Y)

def GlueCarrier.default : (X : RawOb) → GlueCarrier X
  | .top => ()
  | .nat => 0
  | .omega => (.true, False)
  | .fib X Y _ _ _ => (.bang .top, GlueCarrier.default X, GlueCarrier.default Y)
  | .exp Y _ => (.bang .top, fun _ => GlueCarrier.default Y)

instance (X : RawOb) : Nonempty (GlueCarrier X) := ⟨GlueCarrier.default X⟩

@[reducible] def glueSyn : (X : RawOb) → GlueCarrier X → RawMor
  | .top, () => .id .top
  | .nat, n => rawNumeral n
  | .omega, (γ, _) => γ
  | .fib _ _ _ _ _, (γ, _, _) => γ
  | .exp _ _, (γ, _) => γ

mutual
  noncomputable def glueOb : (X : RawOb) → GlueCarrier X → GlueCarrier X → Prop
    | .top, (), () => True
    | .nat, m, n => m = n
    | .omega, (γ₁, P), (γ₂, Q) =>
      RawPureRel .top .omega γ₁ γ₂ ∧
      (P ↔ Q) ∧
      (P → RawPureRel .top .omega γ₁ .true)
    | .fib X Y S f g, (γ₁, x₁, y₁), (γ₂, x₂, y₂) =>
      RawPureRel .top (.fib X Y S f g) γ₁ γ₂ ∧
      RawPureRel .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) γ₁) (glueSyn X x₁) ∧
      RawPureRel .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) γ₁) (glueSyn Y y₁) ∧
      RawPureRel .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) γ₂) (glueSyn X x₂) ∧
      RawPureRel .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) γ₂) (glueSyn Y y₂) ∧
      glueOb X x₁ x₂ ∧
      glueOb Y y₁ y₂ ∧
      glueOb S (glueMor f X S x₁) (glueMor g Y S y₁) ∧
      glueOb S (glueMor f X S x₂) (glueMor g Y S y₂)
    | .exp Y X, (γ₁, h₁), (γ₂, h₂) =>
      RawPureRel .top (.exp Y X) γ₁ γ₂ ∧
      ∀ a₁ a₂ : GlueCarrier X, glueOb X a₁ a₂ →
        glueOb Y (h₁ a₁) (h₁ a₂) ∧
        glueOb Y (h₂ a₁) (h₂ a₂) ∧
        glueOb Y (h₁ a₁) (h₂ a₂) ∧
        RawPureRel .top Y (glueSyn Y (h₁ a₁))
          (.comp .top (rawProd (.exp Y X) X) Y (.eval X Y)
            (rawPair .top (.exp Y X) X γ₁ (glueSyn X a₁))) ∧
        RawPureRel .top Y (glueSyn Y (h₂ a₂))
          (.comp .top (rawProd (.exp Y X) X) Y (.eval X Y)
            (rawPair .top (.exp Y X) X γ₂ (glueSyn X a₂)))
  termination_by X _ _ => sizeOf X

  noncomputable def glueMor : (f : RawMor) → (X Y : RawOb) → GlueCarrier X → GlueCarrier Y
    | .id _, X, Y, x =>
      if h : X = Y then h ▸ x else GlueCarrier.default Y
    | .comp _ Y₀ _ f g, X, Z, x =>
      glueMor f Y₀ Z (glueMor g X Y₀ x)
    | .bang _, _, .top, _ => ()
    | .pi1 _ _ _ _ _, .fib X₁ _ _ _ _, X₂, (_, x, _) =>
      if h : X₁ = X₂ then h ▸ x else GlueCarrier.default X₂
    | .pi2 _ _ _ _ _, .fib _ Y₁ _ _ _, Y₂, (_, _, y) =>
      if h : Y₁ = Y₂ then h ▸ y else GlueCarrier.default Y₂
    | .fib X₀ Y₀ S₀ Z₀ f₀ g₀ u₀ v₀ p₀, Z, .fib X Y S f g, z =>
      (.comp .top Z (.fib X Y S f g) (.fib X₀ Y₀ S₀ Z₀ f₀ g₀ u₀ v₀ p₀) (glueSyn Z z),
       glueMor u₀ Z X z, glueMor v₀ Z Y z)
    | .eval _ _, .fib (.exp Y₁ X₁) X₂ _ _ _, Y₃, (_, (_, h), a) =>
      if hX : X₂ = X₁ then
        if hY : Y₁ = Y₃ then hY ▸ h (hX ▸ a) else GlueCarrier.default Y₃
      else GlueCarrier.default Y₃
    | .curry X₀ Y₀ Z₀ f, Z, .exp Y X, z =>
      (.comp .top Z (.exp Y X) (.curry X₀ Y₀ Z₀ f) (glueSyn Z z),
       fun a => glueMor f (rawProd Z X) Y (rawPair .top Z X (glueSyn Z z) (glueSyn X a), z, a))
    | .zero, .top, .nat, () => 0
    | .suc, .nat, .nat, n => n + 1
    | .natRec _ z s, .nat, X, n =>
      Nat.rec (glueMor z .top X ()) (fun _ acc => glueMor s X X acc) n
    | .true, .top, .omega, () => (.true, True)
    | .chi X₀ Y₀ f mono, Y, .omega, y =>
      if hY : Y = Y₀ then
        (.comp .top Y .omega (.chi X₀ Y₀ f mono) (glueSyn Y y),
         ∃ x : GlueCarrier X₀, glueOb X₀ x x ∧ glueOb Y₀ (glueMor f X₀ Y₀ x) (hY ▸ y))
      else GlueCarrier.default .omega
    | .omega X₀ Y₀ f _, .fib Y .top .omega _ .true, X, (_, y, ()) =>
      if hX : X₀ = X then
        if hY : Y = Y₀ then
          hX ▸ Classical.epsilon (fun x : GlueCarrier X₀ =>
            glueOb X₀ x x ∧ glueOb Y₀ (glueMor f X₀ Y₀ x) (hY ▸ y))
        else GlueCarrier.default X
      else GlueCarrier.default X
    | .im E₀ B₀ p, B, .omega, b =>
      if hB : B = B₀ then
        (.comp .top B .omega (.im E₀ B₀ p) (glueSyn B b),
         ∃ e : GlueCarrier E₀, glueOb E₀ e e ∧ glueOb B₀ (glueMor p E₀ B₀ e) (hB ▸ b))
      else GlueCarrier.default .omega
    | .imDescParam P₀ E₀ B₀ Z₀ p f _, .fib P (.fib B .top .omega _ .true) .top _ _, Z, (_, xP, (_, b, ())) =>
      if hP : P = P₀ then
        if hB : B = B₀ then
          if hZ : Z₀ = Z then
            let e : GlueCarrier E₀ := Classical.epsilon (fun e : GlueCarrier E₀ =>
              glueOb E₀ e e ∧ glueOb B₀ (glueMor p E₀ B₀ e) (hB ▸ b))
            hZ ▸ glueMor f (rawProd P₀ E₀) Z₀
              (rawPair .top P₀ E₀ (glueSyn P₀ (hP ▸ xP)) (glueSyn E₀ e), hP ▸ xP, e)
          else GlueCarrier.default Z
        else GlueCarrier.default Z
      else GlueCarrier.default Z
    | _, _, Y, _ => GlueCarrier.default Y
  termination_by f _ _ _ => sizeOf f
end

section GlueSimp

@[simp] theorem glueOb_top (x₁ x₂ : GlueCarrier .top) :
    glueOb .top x₁ x₂ ↔ True := by
  cases x₁; cases x₂; conv => lhs; unfold glueOb

@[simp] theorem glueOb_nat (m n : GlueCarrier .nat) :
    glueOb .nat m n ↔ m = n := by
  conv => lhs; unfold glueOb

@[simp] theorem glueOb_omega (γ₁ γ₂ : RawMor) (P Q : Prop) :
    glueOb .omega (γ₁, P) (γ₂, Q) ↔
      (RawPureRel .top .omega γ₁ γ₂ ∧ (P ↔ Q) ∧ (P → RawPureRel .top .omega γ₁ .true)) := by
  conv => lhs; unfold glueOb

@[simp] theorem glueOb_fib (X Y S : RawOb) (f g : RawMor)
    (γ₁ : RawMor) (x₁ : GlueCarrier X) (y₁ : GlueCarrier Y)
    (γ₂ : RawMor) (x₂ : GlueCarrier X) (y₂ : GlueCarrier Y) :
    glueOb (.fib X Y S f g) (γ₁, x₁, y₁) (γ₂, x₂, y₂) ↔
      (RawPureRel .top (.fib X Y S f g) γ₁ γ₂ ∧
       RawPureRel .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) γ₁) (glueSyn X x₁) ∧
       RawPureRel .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) γ₁) (glueSyn Y y₁) ∧
       RawPureRel .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) γ₂) (glueSyn X x₂) ∧
       RawPureRel .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) γ₂) (glueSyn Y y₂) ∧
       glueOb X x₁ x₂ ∧
       glueOb Y y₁ y₂ ∧
       glueOb S (glueMor f X S x₁) (glueMor g Y S y₁) ∧
       glueOb S (glueMor f X S x₂) (glueMor g Y S y₂)) := by
  conv => lhs; unfold glueOb

@[simp] theorem glueOb_exp (Y X : RawOb)
    (γ₁ : RawMor) (h₁ : GlueCarrier X → GlueCarrier Y)
    (γ₂ : RawMor) (h₂ : GlueCarrier X → GlueCarrier Y) :
    glueOb (.exp Y X) (γ₁, h₁) (γ₂, h₂) ↔
      (RawPureRel .top (.exp Y X) γ₁ γ₂ ∧
       ∀ a₁ a₂ : GlueCarrier X, glueOb X a₁ a₂ →
         glueOb Y (h₁ a₁) (h₁ a₂) ∧
         glueOb Y (h₂ a₁) (h₂ a₂) ∧
         glueOb Y (h₁ a₁) (h₂ a₂) ∧
         RawPureRel .top Y (glueSyn Y (h₁ a₁))
           (.comp .top (rawProd (.exp Y X) X) Y (.eval X Y)
             (rawPair .top (.exp Y X) X γ₁ (glueSyn X a₁))) ∧
         RawPureRel .top Y (glueSyn Y (h₂ a₂))
           (.comp .top (rawProd (.exp Y X) X) Y (.eval X Y)
             (rawPair .top (.exp Y X) X γ₂ (glueSyn X a₂)))) := by
  conv => lhs; unfold glueOb

@[simp] theorem glueMor_id (X₀ X : RawOb) (x : GlueCarrier X) :
    glueMor (.id X₀) X X x = x := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_comp (X₀ Y₀ Z₀ : RawOb) (f g : RawMor) (X Z : RawOb) (x : GlueCarrier X) :
    glueMor (.comp X₀ Y₀ Z₀ f g) X Z x = glueMor f Y₀ Z (glueMor g X Y₀ x) := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_bang (X₀ X : RawOb) (x : GlueCarrier X) :
    glueMor (.bang X₀) X .top x = () := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_pi1 (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y S : RawOb} {f g : RawMor} (γ : RawMor) (x : GlueCarrier X) (y : GlueCarrier Y) :
    glueMor (.pi1 X₀ Y₀ S₀ f₀ g₀) (.fib X Y S f g) X (γ, x, y) = x := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_pi2 (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y S : RawOb} {f g : RawMor} (γ : RawMor) (x : GlueCarrier X) (y : GlueCarrier Y) :
    glueMor (.pi2 X₀ Y₀ S₀ f₀ g₀) (.fib X Y S f g) Y (γ, x, y) = y := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_fib (X₀ Y₀ S₀ Z : RawOb) (f₀ g₀ u v : RawMor) (p : RawProof)
    {X Y S : RawOb} {f g : RawMor} (z : GlueCarrier Z) :
    glueMor (.fib X₀ Y₀ S₀ Z f₀ g₀ u v p) Z (.fib X Y S f g) z =
      (.comp .top Z (.fib X Y S f g) (.fib X₀ Y₀ S₀ Z f₀ g₀ u v p) (glueSyn Z z),
       glueMor u Z X z, glueMor v Z Y z) := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_eval_fib (X₀ Y₀ X Y S : RawOb) (g₁ g₂ : RawMor) (γ : RawMor) (γh : RawMor)
    (h : GlueCarrier X → GlueCarrier Y) (a : GlueCarrier X) :
    glueMor (.eval X₀ Y₀) (.fib (.exp Y X) X S g₁ g₂) Y (γ, (γh, h), a) = h a := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_eval (X₀ Y₀ X Y : RawOb) (γ : RawMor) (γh : RawMor)
    (h : GlueCarrier X → GlueCarrier Y) (a : GlueCarrier X) :
    glueMor (.eval X₀ Y₀) (rawProd (.exp Y X) X) Y (γ, (γh, h), a) = h a :=
  glueMor_eval_fib X₀ Y₀ X Y .top (.bang (.exp Y X)) (.bang X) γ γh h a

@[simp] theorem glueMor_curry (X₀ Y₀ Z₀ : RawOb) (f : RawMor) (Z Y X : RawOb) (z : GlueCarrier Z) :
    glueMor (.curry X₀ Y₀ Z₀ f) Z (.exp Y X) z =
      (.comp .top Z (.exp Y X) (.curry X₀ Y₀ Z₀ f) (glueSyn Z z),
       fun a => glueMor f (rawProd Z X) Y (rawPair .top Z X (glueSyn Z z) (glueSyn X a), z, a)) := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_zero : glueMor .zero .top .nat () = 0 := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_suc (n : Nat) : glueMor .suc .nat .nat n = n + 1 := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_natRec (X₀ X : RawOb) (z s : RawMor) (n : Nat) :
    glueMor (.natRec X₀ z s) .nat X n =
      Nat.rec (glueMor z .top X ()) (fun _ acc => glueMor s X X acc) n := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_true : glueMor .true .top .omega () = (.true, True) := by
  conv => lhs; unfold glueMor

@[simp] theorem glueMor_chi (X Y : RawOb) (f : RawMor) (mono : RawProof) (y : GlueCarrier Y) :
    glueMor (.chi X Y f mono) Y .omega y =
      (.comp .top Y .omega (.chi X Y f mono) (glueSyn Y y),
       ∃ x : GlueCarrier X, glueOb X x x ∧ glueOb Y (glueMor f X Y x) y) := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_omega (X Y : RawOb) (f : RawMor) (mono : RawProof)
    (c : RawMor) (γ : RawMor) (y : GlueCarrier Y) :
    glueMor (.omega X Y f mono) (.fib Y .top .omega c .true) X (γ, y, ()) =
      Classical.epsilon (fun x : GlueCarrier X =>
        glueOb X x x ∧ glueOb Y (glueMor f X Y x) y) := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_im (E B : RawOb) (p : RawMor) (b : GlueCarrier B) :
    glueMor (.im E B p) B .omega b =
      (.comp .top B .omega (.im E B p) (glueSyn B b),
       ∃ e : GlueCarrier E, glueOb E e e ∧ glueOb B (glueMor p E B e) b) := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_imDescParam (P E B Z : RawOb) (p f : RawMor) (hResp : RawProof)
    (c₁ g₁ g₂ : RawMor) (γ : RawMor) (xP : GlueCarrier P) (γI : RawMor) (b : GlueCarrier B) :
    glueMor (.imDescParam P E B Z p f hResp)
      (.fib P (.fib B .top .omega c₁ .true) .top g₁ g₂) Z (γ, xP, (γI, b, ())) =
      glueMor f (rawProd P E) Z
        (rawPair .top P E (glueSyn P xP)
          (glueSyn E (Classical.epsilon (fun e : GlueCarrier E =>
            glueOb E e e ∧ glueOb B (glueMor p E B e) b))),
         xP,
         Classical.epsilon (fun e : GlueCarrier E =>
           glueOb E e e ∧ glueOb B (glueMor p E B e) b)) := by
  conv => lhs; unfold glueMor
  simp

@[simp] theorem glueMor_numeral (n : Nat) :
    glueMor (rawNumeral n) .top .nat () = n := by
  induction n with
  | zero => exact glueMor_zero
  | succ k ih =>
    change glueMor (.comp .top .nat .nat .suc (rawNumeral k)) .top .nat () = k + 1
    rw [glueMor_comp, ih, glueMor_suc]

end GlueSimp

-- ============================================================
-- Section 4: Structural Properties of `glueOb`
-- ============================================================

theorem glueOb_pureRel :
    ∀ (X : RawOb) {a b : GlueCarrier X}, glueOb X a b → RawPureRel .top X (glueSyn X a) (glueSyn X b)
  | .top, (), (), _ => RawPureRel.refl (.id .top) rfl
  | .nat, m, n, h =>
    have hEq : m = n := (glueOb_nat m n).mp h
    hEq ▸ RawPureRel.refl (rawNumeral_wf m) (rawNumeral_isPure m)
  | .omega, (_, _), (_, _), h => ((glueOb_omega _ _ _ _).mp h).1
  | .fib X Y S f g, (_, _, _), (_, _, _), h => ((glueOb_fib X Y S f g _ _ _ _ _ _).mp h).1
  | .exp Y X, (_, _), (_, _), h => ((glueOb_exp Y X _ _ _ _).mp h).1

theorem glueOb_sym :
    ∀ (X : RawOb) {a b : GlueCarrier X}, glueOb X a b → glueOb X b a
  | .top, (), (), _ => (glueOb_top _ _).mpr trivial
  | .nat, m, n, h =>
    (glueOb_nat n m).mpr ((glueOb_nat m n).mp h).symm
  | .omega, (γ₁, P), (γ₂, Q), h => by
    rw [glueOb_omega] at h ⊢
    exact ⟨h.1.sym, h.2.1.symm, fun hq => (h.1.sym).trans (h.2.2 (h.2.1.mpr hq))⟩
  | .fib X Y S f g, (γ₁, x₁, y₁), (γ₂, x₂, y₂), h => by
    rw [glueOb_fib] at h ⊢
    rcases h with ⟨hγ, h11, h12, h21, h22, hx, hy, hs1, hs2⟩
    exact ⟨hγ.sym, h21, h22, h11, h12, glueOb_sym X hx, glueOb_sym Y hy, hs2, hs1⟩
  | .exp Y X, (γ₁, h₁), (γ₂, h₂), h => by
    rw [glueOb_exp] at h ⊢
    refine ⟨h.1.sym, fun a₁ a₂ ha => ?_⟩
    have h12 := h.2 a₁ a₂ ha
    have h21 := h.2 a₂ a₁ (glueOb_sym X ha)
    exact ⟨h12.2.1, h12.1, glueOb_sym Y h21.2.2.1, h21.2.2.2.2, h21.2.2.2.1⟩

theorem glueOb_trans :
    ∀ (X : RawOb) {a b c : GlueCarrier X}, glueOb X a b → glueOb X b c → glueOb X a c
  | .top, (), (), (), _, _ => (glueOb_top _ _).mpr trivial
  | .nat, m, n, k, h₁, h₂ =>
    (glueOb_nat m k).mpr (((glueOb_nat m n).mp h₁).trans ((glueOb_nat n k).mp h₂))
  | .omega, (γ₁, P), (γ₂, Q), (γ₃, R), h₁, h₂ => by
    rw [glueOb_omega] at h₁ h₂ ⊢
    exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2⟩
  | .fib X Y S f g, (γ₁, x₁, y₁), (γ₂, x₂, y₂), (γ₃, x₃, y₃), h₁, h₂ => by
    rw [glueOb_fib] at h₁ h₂ ⊢
    rcases h₁ with ⟨hγ₁, h11, h12, _, _, hx₁, hy₁, hs₁, _⟩
    rcases h₂ with ⟨hγ₂, _, _, h31, h32, hx₂, hy₂, _, hs₃⟩
    exact ⟨hγ₁.trans hγ₂, h11, h12, h31, h32, glueOb_trans X hx₁ hx₂, glueOb_trans Y hy₁ hy₂, hs₁, hs₃⟩
  | .exp Y X, (γ₁, h₁), (γ₂, h₂), (γ₃, h₃), h12, h23 => by
    rw [glueOb_exp] at h12 h23 ⊢
    refine ⟨h12.1.trans h23.1, fun a₁ a₂ ha => ?_⟩
    have ha₂₂ : glueOb X a₂ a₂ := glueOb_trans X (glueOb_sym X ha) ha
    have p12 := h12.2 a₁ a₂ ha
    have p23 := h23.2 a₁ a₂ ha
    have q23 := h23.2 a₂ a₂ ha₂₂
    exact ⟨p12.1, p23.2.1, glueOb_trans Y p12.2.2.1 q23.2.2.1, p12.2.2.2.1, p23.2.2.2.2⟩

theorem glueOb_refl_left {X : RawOb} {a b : GlueCarrier X} (h : glueOb X a b) : glueOb X a a :=
  glueOb_trans X h (glueOb_sym X h)

theorem glueOb_refl_right {X : RawOb} {a b : GlueCarrier X} (h : glueOb X a b) : glueOb X b b :=
  glueOb_trans X (glueOb_sym X h) h

end FreydGluing

-- ============================================================
-- Section 5: Fundamental Theorem of Freyd Gluing
-- ============================================================

section FundamentalGluing

open scoped Classical

def GlueSoundMor (f : RawMor) (X Y : RawOb) : Prop :=
  ∀ x₁ x₂ : GlueCarrier X, glueOb X x₁ x₂ →
    glueOb Y (glueMor f X Y x₁) (glueMor f X Y x₂) ∧
    RawPureRel .top Y (glueSyn Y (glueMor f X Y x₁)) (.comp .top X Y f (glueSyn X x₁)) ∧
    RawPureRel .top Y (glueSyn Y (glueMor f X Y x₂)) (.comp .top X Y f (glueSyn X x₂))

def GlueSoundProof (X Y : RawOb) (f g : RawMor) : Prop :=
  ∀ x₁ x₂ : GlueCarrier X, glueOb X x₁ x₂ →
    glueOb Y (glueMor f X Y x₁) (glueMor g X Y x₂)

private theorem glueSoundMor_syn_left {f : RawMor} {X Y : RawOb} (hs : GlueSoundMor f X Y)
    {x : GlueCarrier X} (hx : glueOb X x x) :
    RawPureRel .top Y (glueSyn Y (glueMor f X Y x)) (.comp .top X Y f (glueSyn X x)) :=
  (hs x x hx).2.1

private theorem glueSoundMor_of_sym {f : RawMor} {X Y : RawOb}
    (hRel : ∀ x₁ x₂ : GlueCarrier X, glueOb X x₁ x₂ → glueOb Y (glueMor f X Y x₁) (glueMor f X Y x₂))
    (hSyn : ∀ x : GlueCarrier X, glueOb X x x →
      RawPureRel .top Y (glueSyn Y (glueMor f X Y x)) (.comp .top X Y f (glueSyn X x))) :
    GlueSoundMor f X Y :=
  fun x₁ x₂ h => ⟨hRel x₁ x₂ h, hSyn x₁ (glueOb_refl_left h), hSyn x₂ (glueOb_refl_right h)⟩

private theorem glueSound_id (X : RawOb) : GlueSoundMor (.id X) X X :=
  glueSoundMor_of_sym
    (fun x₁ x₂ h => by simpa [glueMor_id] using h)
    (fun x hx => by
      have hRel := glueOb_pureRel X hx
      simpa [glueMor_id] using (RawPureRel.leftId hRel.wf_left hRel.isPure_left).sym)

private theorem glueSound_comp {X Y Z : RawOb} {f g : RawMor}
    (hf : WfMor f Y Z) (hg : WfMor g X Y)
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hsf : GlueSoundMor f Y Z) (hsg : GlueSoundMor g X Y) :
    GlueSoundMor (.comp X Y Z f g) X Z :=
  glueSoundMor_of_sym
    (fun x₁ x₂ h => by simpa [glueMor_comp] using (hsf _ _ (hsg x₁ x₂ h).1).1)
    (fun x hx => by
      have hg1 := hsg x x hx
      have hf1 := hsf _ _ hg1.1
      have hX := glueOb_pureRel X hx
      have hC1 := hf1.2.1
      have hC2 := RawPureRel.comp_r hf hfp hg1.2.1
      have hC3 := RawPureRel.ass_sym hf hg hX.wf_left hfp hgp hX.isPure_left
      simpa [glueMor_comp] using hC1.trans (hC2.trans hC3))

private theorem glueSound_bang (X : RawOb) : GlueSoundMor (.bang X) X .top :=
  glueSoundMor_of_sym
    (fun _ _ _ => (glueOb_top _ _).mpr trivial)
    (fun x hx => by
      have hRel := glueOb_pureRel X hx
      have hWf : WfMor (.comp .top X .top (.bang X) (glueSyn X x)) .top .top :=
        .comp (.bang hRel.wf_ob.2) hRel.wf_left
      have hP : (RawMor.comp .top X .top (.bang X) (glueSyn X x)).isPure = true := by
        simp [RawMor.isPure, RawOb.isPure, hRel.isPure_ob.2, hRel.isPure_left]
      simpa [glueMor_bang, glueSyn] using RawPureRel.term (.id .top) hWf rfl hP)

private theorem glueSound_pi1 (X Y S : RawOb) (f g : RawMor) :
    GlueSoundMor (.pi1 X Y S f g) (.fib X Y S f g) X :=
  glueSoundMor_of_sym
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      rw [glueOb_fib] at h
      simpa [glueMor_pi1] using h.2.2.2.2.2.1)
    (fun ⟨_, _, _⟩ h => by
      rw [glueOb_fib] at h
      simpa [glueMor_pi1] using h.2.1.sym)

private theorem glueSound_pi2 (X Y S : RawOb) (f g : RawMor) :
    GlueSoundMor (.pi2 X Y S f g) (.fib X Y S f g) Y :=
  glueSoundMor_of_sym
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      rw [glueOb_fib] at h
      simpa [glueMor_pi2] using h.2.2.2.2.2.2.1)
    (fun ⟨_, _, _⟩ h => by
      rw [glueOb_fib] at h
      simpa [glueMor_pi2] using h.2.2.1.sym)

private theorem glueSound_fib {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hpWf : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true) (hpp : p.isPure = true)
    (hsu : GlueSoundMor u Z X) (hsv : GlueSoundMor v Z Y)
    (hsp : GlueSoundProof Z S (.comp Z X S f u) (.comp Z Y S g v)) :
    GlueSoundMor (.fib X Y S Z f g u v p) Z (.fib X Y S f g) := by
  have ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  have ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  have ⟨hZ, _⟩ := wfMor_endpoints_isPure hu hup
  have hFibWf : WfMor (.fib X Y S Z f g u v p) Z (.fib X Y S f g) :=
    .fib hf hg hu hv hpWf
  have hFibP : (RawMor.fib X Y S Z f g u v p).isPure = true := by
    simp [RawMor.isPure, hX, hY, hS, hZ, hfp, hgp, hup, hvp, hpp]
  have hPi1Wf : WfMor (.pi1 X Y S f g) (.fib X Y S f g) X := .pi1 hf hg
  have hPi2Wf : WfMor (.pi2 X Y S f g) (.fib X Y S f g) Y := .pi2 hf hg
  have hPi1P : (RawMor.pi1 X Y S f g).isPure = true := by
    simp [RawMor.isPure, hX, hY, hS, hfp, hgp]
  have hPi2P : (RawMor.pi2 X Y S f g).isPure = true := by
    simp [RawMor.isPure, hX, hY, hS, hfp, hgp]
  refine glueSoundMor_of_sym ?_ ?_
  · intro z₁ z₂ h
    have hzRel := glueOb_pureRel Z h
    have hz1 := glueOb_refl_left h
    have hz2 := glueOb_refl_right h
    have hU12 := hsu z₁ z₂ h
    have hV12 := hsv z₁ z₂ h
    have hBase1 : glueOb S (glueMor f X S (glueMor u Z X z₁)) (glueMor g Y S (glueMor v Z Y z₁)) := by
      simpa [glueMor_comp] using hsp z₁ z₁ hz1
    have hBase2 : glueOb S (glueMor f X S (glueMor u Z X z₂)) (glueMor g Y S (glueMor v Z Y z₂)) := by
      simpa [glueMor_comp] using hsp z₂ z₂ hz2
    have mkPi1 : ∀ z (hzc : glueOb Z z z),
        RawPureRel .top X
          (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g)
            (.comp .top Z (.fib X Y S f g) (.fib X Y S Z f g u v p) (glueSyn Z z)))
          (glueSyn X (glueMor u Z X z)) := fun z hzc => by
      have hzR := glueOb_pureRel Z hzc
      have ha := RawPureRel.ass_sym hPi1Wf hFibWf hzR.wf_left hPi1P hFibP hzR.isPure_left
      have hb := RawPureRel.comp_l (RawPureRel.fib1_with hf hg hu hv hpWf hfp hgp hup hvp hpp)
        hzR.wf_left hzR.isPure_left
      exact ha.trans (hb.trans (glueSoundMor_syn_left hsu hzc).sym)
    have mkPi2 : ∀ z (hzc : glueOb Z z z),
        RawPureRel .top Y
          (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g)
            (.comp .top Z (.fib X Y S f g) (.fib X Y S Z f g u v p) (glueSyn Z z)))
          (glueSyn Y (glueMor v Z Y z)) := fun z hzc => by
      have hzR := glueOb_pureRel Z hzc
      have ha := RawPureRel.ass_sym hPi2Wf hFibWf hzR.wf_left hPi2P hFibP hzR.isPure_left
      have hb := RawPureRel.comp_l (RawPureRel.fib2_with hf hg hu hv hpWf hfp hgp hup hvp hpp)
        hzR.wf_left hzR.isPure_left
      exact ha.trans (hb.trans (glueSoundMor_syn_left hsv hzc).sym)
    rw [glueMor_fib, glueMor_fib, glueOb_fib]
    exact ⟨RawPureRel.comp_r hFibWf hFibP hzRel,
      mkPi1 z₁ hz1, mkPi2 z₁ hz1, mkPi1 z₂ hz2, mkPi2 z₂ hz2,
      hU12.1, hV12.1, hBase1, hBase2⟩
  · intro z hz
    have hzR := glueOb_pureRel Z hz
    have hCompWf : WfMor (.comp .top Z (.fib X Y S f g) (.fib X Y S Z f g u v p) (glueSyn Z z))
        .top (.fib X Y S f g) := .comp hFibWf hzR.wf_left
    have hCompP : (RawMor.comp .top Z (.fib X Y S f g) (.fib X Y S Z f g u v p) (glueSyn Z z)).isPure = true := by
      simp [RawOb.isPure, RawMor.isPure, hZ, hX, hY, hS, hfp, hgp, hup, hvp, hpp, hzR.isPure_left]
    simpa [glueMor_fib, glueSyn] using RawPureRel.refl hCompWf hCompP

private theorem glueSound_eval (X Y : RawOb) (hX : WfOb X) (hY : WfOb Y)
    (hXp : X.isPure = true) (hYp : Y.isPure = true) :
    GlueSoundMor (.eval X Y) (rawProd (.exp Y X) X) Y := by
  have hEvalWf : WfMor (.eval X Y) (rawProd (.exp Y X) X) Y := .eval hX hY
  have hEvalP : (RawMor.eval X Y).isPure = true := by simp [RawMor.isPure, hXp, hYp]
  have hExpP : (RawOb.exp Y X).isPure = true := by simp [RawOb.isPure, hYp, hXp]
  have hPairEq : ∀ γ γh (x : GlueCarrier X)
      (h1 : RawPureRel .top (.exp Y X) (.comp .top (rawProd (.exp Y X) X) (.exp Y X)
        (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) γ) γh)
      (h2 : RawPureRel .top X (.comp .top (rawProd (.exp Y X) X) X
        (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) γ) (glueSyn X x))
      (hγWf : WfMor γ .top (rawProd (.exp Y X) X)) (hγP : γ.isPure = true),
      RawPureRel .top (rawProd (.exp Y X) X) (rawPair .top (.exp Y X) X γh (glueSyn X x)) γ :=
    fun γ γh x h1 h2 hγWf hγP => by
      have hp1 := RawPureRel.pair1 h1.wf_right h2.wf_right h1.isPure_right h2.isPure_right
      have hp2 := RawPureRel.pair2 h1.wf_right h2.wf_right h1.isPure_right h2.isPure_right
      exact RawPureRel.pairUnique (RawPureRel.pair_wf h1.wf_right h2.wf_right) hγWf
        (RawPureRel.pair_isPure rfl hExpP hXp h1.isPure_right h2.isPure_right) hγP
        (hp1.trans h1.sym) (hp2.trans h2.sym)
  refine glueSoundMor_of_sym ?_ ?_
  · rintro ⟨γ₁, ⟨γh₁, h₁⟩, a₁⟩ ⟨γ₂, ⟨γh₂, h₂⟩, a₂⟩ h
    rw [glueOb_fib] at h
    rcases h with ⟨_, _, _, _, _, hexp, ha, _, _⟩
    rw [glueOb_exp] at hexp
    rw [glueMor_eval, glueMor_eval]
    exact (hexp.2 a₁ a₂ ha).2.2.1
  · rintro ⟨γ, ⟨γh, hfun⟩, a⟩ h
    have hR := glueOb_pureRel (rawProd (.exp Y X) X) h
    rw [glueOb_fib] at h
    rcases h with ⟨_, hpi1, hpi2, _, _, hexp, ha, _, _⟩
    rw [glueOb_exp] at hexp
    have hAp := (hexp.2 a a ha).2.2.2.1
    have hP := hPairEq γ γh a hpi1 hpi2 hR.wf_left hR.isPure_left
    rw [glueMor_eval]
    exact hAp.trans (RawPureRel.comp_r hEvalWf hEvalP hP)

private theorem glueSound_curry {X Y Z : RawOb} {f : RawMor}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z) (hf : WfMor f (rawProd Z X) Y)
    (hXp : X.isPure = true) (hYp : Y.isPure = true) (hZp : Z.isPure = true) (hfp : f.isPure = true)
    (hsf : GlueSoundMor f (rawProd Z X) Y) :
    GlueSoundMor (.curry X Y Z f) Z (.exp Y X) := by
  have hCurryWf : WfMor (.curry X Y Z f) Z (.exp Y X) := .curry hX hY hZ hf
  have hCurryP : (RawMor.curry X Y Z f).isPure = true := by
    simp [RawMor.isPure, hXp, hYp, hZp, hfp]
  have hExpP : (RawOb.exp Y X).isPure = true := by simp [RawOb.isPure, hYp, hXp]
  have hProdRel : ∀ {za zb : GlueCarrier Z} {aa ab : GlueCarrier X},
      glueOb Z za zb → glueOb X aa ab →
      glueOb (rawProd Z X)
        (rawPair .top Z X (glueSyn Z za) (glueSyn X aa), za, aa)
        (rawPair .top Z X (glueSyn Z zb) (glueSyn X ab), zb, ab) := by
    intro za zb aa ab hz ha
    have hza := glueOb_pureRel Z (glueOb_refl_left hz)
    have hzb := glueOb_pureRel Z (glueOb_refl_right hz)
    have haa := glueOb_pureRel X (glueOb_refl_left ha)
    have hab := glueOb_pureRel X (glueOb_refl_right ha)
    have hPairR := RawPureRel.pairCong (glueOb_pureRel Z hz) (glueOb_pureRel X ha)
    have hp1a := RawPureRel.pair1 hza.wf_left haa.wf_left hza.isPure_left haa.isPure_left
    have hp2a := RawPureRel.pair2 hza.wf_left haa.wf_left hza.isPure_left haa.isPure_left
    have hp1b := RawPureRel.pair1 hzb.wf_left hab.wf_left hzb.isPure_left hab.isPure_left
    have hp2b := RawPureRel.pair2 hzb.wf_left hab.wf_left hzb.isPure_left hab.isPure_left
    rw [glueOb_fib]
    exact ⟨hPairR, hp1a, hp2a, hp1b, hp2b, hz, ha,
      (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  refine glueSoundMor_of_sym ?_ ?_
  · intro z₁ z₂ hz
    have hzRel := glueOb_pureRel Z hz
    have hz1 := glueOb_refl_left hz
    have hz2 := glueOb_refl_right hz
    have h1 := glueOb_pureRel Z hz1
    have h2 := glueOb_pureRel Z hz2
    rw [glueMor_curry, glueMor_curry, glueOb_exp]
    refine ⟨RawPureRel.comp_r hCurryWf hCurryP hzRel, fun a₁ a₂ ha => ?_⟩
    have ha1 := glueOb_refl_left ha
    have ha2 := glueOb_refl_right ha
    have hF1 := hsf _ _ (hProdRel hz1 ha)
    have hF2 := hsf _ _ (hProdRel hz2 ha)
    have hF12 := hsf _ _ (hProdRel hz ha)
    have ha1Rel := glueOb_pureRel X ha1
    have ha2Rel := glueOb_pureRel X ha2
    have hBeta1 := (RawPureRel.betaExp hf h1.wf_left ha1Rel.wf_left hfp h1.isPure_left ha1Rel.isPure_left).sym
    have hBeta2 := (RawPureRel.betaExp hf h2.wf_left ha2Rel.wf_left hfp h2.isPure_left ha2Rel.isPure_left).sym
    exact ⟨hF1.1, hF2.1, hF12.1, hF1.2.1.trans hBeta1, hF2.2.2.trans hBeta2⟩
  · intro z hz
    have hzRel := glueOb_pureRel Z hz
    have hCompWf : WfMor (.comp .top Z (.exp Y X) (.curry X Y Z f) (glueSyn Z z)) .top (.exp Y X) :=
      .comp hCurryWf hzRel.wf_left
    have hCompP : (RawMor.comp .top Z (.exp Y X) (.curry X Y Z f) (glueSyn Z z)).isPure = true := by
      simp [RawOb.isPure, RawMor.isPure, hXp, hYp, hZp, hfp, hzRel.isPure_left]
    simpa [glueMor_curry, glueSyn] using RawPureRel.refl hCompWf hCompP

private theorem glueSound_zero : GlueSoundMor .zero .top .nat :=
  glueSoundMor_of_sym
    (fun () () _ => by rw [glueMor_zero, glueOb_nat])
    (fun () _ => by
      simpa [glueMor_zero, glueSyn, rawNumeral] using (RawPureRel.rightId .zero rfl).sym)

private theorem glueSound_suc : GlueSoundMor .suc .nat .nat :=
  glueSoundMor_of_sym
    (fun m n h => by
      rw [glueOb_nat] at h ⊢
      simpa [glueMor_suc] using congrArg Nat.succ h)
    (fun n _ => by
      simpa [glueMor_suc, glueSyn, rawNumeral] using
        RawPureRel.refl (.comp .suc (rawNumeral_wf n)) (by simp [RawOb.isPure, RawMor.isPure, rawNumeral_isPure]))

private theorem glueSound_natRec {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hzp : z.isPure = true) (hsp : s.isPure = true)
    (hsz : GlueSoundMor z .top X) (hss : GlueSoundMor s X X) :
    GlueSoundMor (.natRec X z s) .nat X := by
  have ⟨_, hX⟩ := wfMor_endpoints_isPure hz hzp
  have hRecWf : WfMor (.natRec X z s) .nat X := .natRec hz hs
  have hRecP : (RawMor.natRec X z s).isPure = true := by simp [RawMor.isPure, hX, hzp, hsp]
  let val : Nat → GlueCarrier X :=
    Nat.rec (glueMor z .top X ()) (fun _ acc => glueMor s X X acc)
  have hStep : ∀ k : Nat,
      glueOb X (val k) (val k) ∧
      RawPureRel .top X (glueSyn X (val k)) (.comp .top .nat X (.natRec X z s) (rawNumeral k)) := by
    intro k
    induction k with
    | zero =>
      have h0 := hsz () () ((glueOb_top () ()).mpr trivial)
      have hz0 := h0.2.1.trans (RawPureRel.rightId hz hzp)
      exact ⟨glueOb_refl_left h0.1, hz0.trans (RawPureRel.recZ hz hs hzp hsp).sym⟩
    | succ m ihm =>
      have hm := hss (val m) (val m) ihm.1
      have hC1 := hm.2.1
      have hC2 := RawPureRel.comp_r hs hsp ihm.2
      have hC3 := RawPureRel.ass_sym hs hRecWf (rawNumeral_wf m) hsp hRecP (rawNumeral_isPure m)
      have hC4 := RawPureRel.comp_l (RawPureRel.recS hz hs hzp hsp).sym
        (rawNumeral_wf m) (rawNumeral_isPure m)
      have hC5 := RawPureRel.ass hRecWf .suc (rawNumeral_wf m) hRecP rfl (rawNumeral_isPure m)
      exact ⟨hm.1, hC1.trans (hC2.trans (hC3.trans (hC4.trans hC5)))⟩
  exact glueSoundMor_of_sym
    (fun m n h => by
      have hEq : m = n := (glueOb_nat m n).mp h
      subst hEq
      rw [glueMor_natRec]
      exact (hStep m).1)
    (fun n _ => by
      rw [glueMor_natRec]
      exact (hStep n).2)

private theorem glueSound_true : GlueSoundMor .true .top .omega :=
  glueSoundMor_of_sym
    (fun () () _ => by
      rw [glueMor_true, glueOb_omega]
      exact ⟨RawPureRel.refl .true rfl, Iff.rfl, fun _ => RawPureRel.refl .true rfl⟩)
    (fun () _ => by
      simpa [glueMor_true, glueSyn] using (RawPureRel.rightId .true rfl).sym)

private theorem glueSound_chi {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hfp : f.isPure = true) (hmp : mono.isPure = true)
    (hsf : GlueSoundMor f X Y) :
    GlueSoundMor (.chi X Y f mono) Y .omega := by
  have ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  have hChiWf : WfMor (.chi X Y f mono) Y .omega := .chi hf hMono
  have hChiP : (RawMor.chi X Y f mono).isPure = true := by
    simp [RawMor.isPure, hX, hY, hfp, hmp]
  refine glueSoundMor_of_sym ?_ ?_
  · intro y₁ y₂ h
    have hyRel := glueOb_pureRel Y h
    rw [glueMor_chi, glueMor_chi, glueOb_omega]
    refine ⟨RawPureRel.comp_r hChiWf hChiP hyRel, ?_, ?_⟩
    · constructor
      · rintro ⟨x, hxx, hfx⟩
        exact ⟨x, hxx, glueOb_trans Y hfx h⟩
      · rintro ⟨x, hxx, hfx⟩
        exact ⟨x, hxx, glueOb_trans Y hfx (glueOb_sym Y h)⟩
    · rintro ⟨x, hxx, hfx⟩
      have hxRel := glueOb_pureRel X hxx
      have hy₁Rel := glueOb_pureRel Y (glueOb_refl_left h)
      have hSynFx := glueSoundMor_syn_left hsf hxx
      have hFy₁ := hSynFx.sym.trans (glueOb_pureRel Y hfx)
      have h1 := RawPureRel.comp_r hChiWf hChiP hFy₁.sym
      have h2 := RawPureRel.ass_sym hChiWf hf hxRel.wf_left hChiP hfp hxRel.isPure_left
      have h3 := RawPureRel.comp_l (RawPureRel.chiComm hf hMono hfp hmp) hxRel.wf_left hxRel.isPure_left
      have h4 := RawPureRel.ass .true (.bang (Protop.Eff.wfOb_of_wfMor hf).1) hxRel.wf_left
        rfl hX hxRel.isPure_left
      have h5 := RawPureRel.comp_r .true rfl
        (RawPureRel.term (.comp (.bang (Protop.Eff.wfOb_of_wfMor hf).1) hxRel.wf_left) (.id .top)
          (by simp [RawOb.isPure, RawMor.isPure, hX, hxRel.isPure_left]) rfl)
      have h6 := RawPureRel.rightId .true rfl
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  · intro y hy
    have hyRel := glueOb_pureRel Y hy
    have hCompWf : WfMor (.comp .top Y .omega (.chi X Y f mono) (glueSyn Y y)) .top .omega :=
      .comp hChiWf hyRel.wf_left
    have hCompP : (RawMor.comp .top Y .omega (.chi X Y f mono) (glueSyn Y y)).isPure = true := by
      simp [RawOb.isPure, RawMor.isPure, hX, hY, hfp, hmp, hyRel.isPure_left]
    simpa [glueMor_chi, glueSyn] using RawPureRel.refl hCompWf hCompP

private theorem glueSound_omega {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hfp : f.isPure = true) (hmp : mono.isPure = true)
    (hsf : GlueSoundMor f X Y)
    (hsMono : GlueSoundProof (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f)) :
    GlueSoundMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X := by
  have ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  have hOmWf : WfMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X :=
    .omega hf hMono
  have hOmP : (RawMor.omega X Y f mono).isPure = true := by
    simp [RawMor.isPure, hX, hY, hfp, hmp]
  have wit : ∀ {γ : RawMor} {y : GlueCarrier Y},
      glueOb (.fib Y .top .omega (.chi X Y f mono) .true) (γ, y, ()) (γ, y, ()) →
      let w := glueMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X (γ, y, ())
      glueOb X w w ∧ glueOb Y (glueMor f X Y w) y := by
    intro γ y hself
    rw [glueOb_fib] at hself
    have hEx : ∃ x : GlueCarrier X, glueOb X x x ∧ glueOb Y (glueMor f X Y x) y := by
      have hOm := hself.2.2.2.2.2.2.2.1
      rw [glueMor_chi, glueMor_true, glueOb_omega] at hOm
      exact hOm.2.1.mpr trivial
    rw [glueMor_omega]
    exact Classical.epsilon_spec hEx
  refine glueSoundMor_of_sym ?_ ?_
  · rintro ⟨γ₁, y₁, ⟨⟩⟩ ⟨γ₂, y₂, ⟨⟩⟩ h
    have hw₁ := wit (glueOb_refl_left h)
    have hw₂ := wit (glueOb_refl_right h)
    rw [glueOb_fib] at h
    have hy := h.2.2.2.2.2.1
    have hfEq : glueOb Y (glueMor f X Y (glueMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X (γ₁, y₁, ())))
        (glueMor f X Y (glueMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X (γ₂, y₂, ()))) :=
      glueOb_trans Y hw₁.2 (glueOb_trans Y hy (glueOb_sym Y hw₂.2))
    let w₁ := glueMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X (γ₁, y₁, ())
    let w₂ := glueMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X (γ₂, y₂, ())
    have hw₁Rel := glueOb_pureRel X hw₁.1
    have hw₂Rel := glueOb_pureRel X hw₂.1
    have hfW1 := glueSoundMor_syn_left hsf hw₁.1
    have hfW2 := glueSoundMor_syn_left hsf hw₂.1
    have hCompEq : RawPureRel .top Y (.comp .top X Y f (glueSyn X w₁)) (.comp .top X Y f (glueSyn X w₂)) :=
      hfW1.sym.trans ((glueOb_pureRel Y hfEq).trans hfW2)
    let γk : RawMor := .fib X X Y .top f f (glueSyn X w₁) (glueSyn X w₂) hCompEq.choose
    let k : GlueCarrier (.fib X X Y f f) := (γk, w₁, w₂)
    have hkk : glueOb (.fib X X Y f f) k k := by
      have hp1 := RawPureRel.fib1_with hf hf hw₁Rel.wf_left hw₂Rel.wf_left hCompEq.choose_spec.1
        hfp hfp hw₁Rel.isPure_left hw₂Rel.isPure_left hCompEq.choose_spec.2
      have hp2 := RawPureRel.fib2_with hf hf hw₁Rel.wf_left hw₂Rel.wf_left hCompEq.choose_spec.1
        hfp hfp hw₁Rel.isPure_left hw₂Rel.isPure_left hCompEq.choose_spec.2
      have hγkWf : WfMor γk .top (.fib X X Y f f) :=
        .fib hf hf hw₁Rel.wf_left hw₂Rel.wf_left hCompEq.choose_spec.1
      have hγkP : γk.isPure = true := by
        simp [γk, w₁, w₂, RawOb.isPure, RawMor.isPure, hX, hY, hfp, hw₁Rel.isPure_left, hw₂Rel.isPure_left, hCompEq.choose_spec.2]
      rw [glueOb_fib]
      exact ⟨RawPureRel.refl hγkWf hγkP, hp1, hp2, hp1, hp2, hw₁.1, hw₂.1, hfEq, hfEq⟩
    have hMon := hsMono k k hkk
    dsimp only [k] at hMon
    rw [glueMor_pi1, glueMor_pi2] at hMon
    exact hMon
  · rintro ⟨γ, y, ⟨⟩⟩ hself
    have hw := wit hself
    have hDomRel := glueOb_pureRel (.fib Y .top .omega (.chi X Y f mono) .true) hself
    rw [glueOb_fib] at hself
    have hPi1 := hself.2.1
    have hFy := (glueSoundMor_syn_left hsf hw.1).sym.trans (glueOb_pureRel Y hw.2)
    have hPi1F := hFy.trans hPi1.sym
    have hOmFac := RawPureRel.comp_l (RawPureRel.omegaFactor hf hMono hfp hmp)
      hDomRel.wf_left hDomRel.isPure_left
    have hAss := RawPureRel.ass hf hOmWf hDomRel.wf_left hfp hOmP hDomRel.isPure_left
    have hTopEq := hPi1F.trans (hOmFac.sym.trans hAss)
    exact RawPureRel.toMonic hf hMono hfp hmp hTopEq

private theorem glueSound_im {E B : RawOb} {p : RawMor}
    (hp : WfMor p E B) (hpp : p.isPure = true) (hsp : GlueSoundMor p E B) :
    GlueSoundMor (.im E B p) B .omega := by
  have ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  have hImWf : WfMor (.im E B p) B .omega := .im hp
  have hImP : (RawMor.im E B p).isPure = true := by simp [RawMor.isPure, hE, hB, hpp]
  refine glueSoundMor_of_sym ?_ ?_
  · intro b₁ b₂ h
    have hbRel := glueOb_pureRel B h
    rw [glueMor_im, glueMor_im, glueOb_omega]
    refine ⟨RawPureRel.comp_r hImWf hImP hbRel, ?_, ?_⟩
    · constructor
      · rintro ⟨e, hee, hpe⟩
        exact ⟨e, hee, glueOb_trans B hpe h⟩
      · rintro ⟨e, hee, hpe⟩
        exact ⟨e, hee, glueOb_trans B hpe (glueOb_sym B h)⟩
    · rintro ⟨e, hee, hpe⟩
      have heRel := glueOb_pureRel E hee
      have hPe := (glueSoundMor_syn_left hsp hee).sym.trans (glueOb_pureRel B hpe)
      have h1 := RawPureRel.comp_r hImWf hImP hPe.sym
      have h2 := RawPureRel.ass_sym hImWf hp heRel.wf_left hImP hpp heRel.isPure_left
      have h3 := RawPureRel.comp_l (RawPureRel.imIntro hp hpp) heRel.wf_left heRel.isPure_left
      have h4 := RawPureRel.ass .true (.bang (Protop.Eff.wfOb_of_wfMor hp).1) heRel.wf_left
        rfl hE heRel.isPure_left
      have h5 := RawPureRel.comp_r .true rfl
        (RawPureRel.term (.comp (.bang (Protop.Eff.wfOb_of_wfMor hp).1) heRel.wf_left) (.id .top)
          (by simp [RawOb.isPure, RawMor.isPure, hE, heRel.isPure_left]) rfl)
      have h6 := RawPureRel.rightId .true rfl
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  · intro b hb
    have hbRel := glueOb_pureRel B hb
    have hCompWf : WfMor (.comp .top B .omega (.im E B p) (glueSyn B b)) .top .omega :=
      .comp hImWf hbRel.wf_left
    have hCompP : (RawMor.comp .top B .omega (.im E B p) (glueSyn B b)).isPure = true := by
      simp [RawOb.isPure, RawMor.isPure, hE, hB, hpp, hbRel.isPure_left]
    simpa [glueMor_im, glueSyn] using RawPureRel.refl hCompWf hCompP

private theorem imWitness_spec {E B : RawOb} {p : RawMor}
    {γI : RawMor} {b : GlueCarrier B}
    (hself : glueOb (rawImComp E B p) (γI, b, ()) (γI, b, ())) :
    let e := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) b)
    glueOb E e e ∧ glueOb B (glueMor p E B e) b := by
  rw [glueOb_fib] at hself
  have hEx : ∃ e : GlueCarrier E, glueOb E e e ∧ glueOb B (glueMor p E B e) b := by
    have hIm := hself.2.2.2.2.2.2.2.1
    rw [glueMor_im, glueMor_true, glueOb_omega] at hIm
    exact hIm.2.1.mpr trivial
  exact Classical.epsilon_spec hEx

private theorem glueOb_prod_fib_map {P E B : RawOb} {p : RawMor}
    (hP : WfOb P) (hp : WfMor p E B) (hPp : P.isPure = true) (hpp : p.isPure = true)
    (usePi1 : Bool)
    {xP : GlueCarrier P} {e₁ e₂ : GlueCarrier E} {γk : RawMor}
    (hxP : glueOb P xP xP)
    (hk : glueOb (.fib E E B p p) (γk, e₁, e₂) (γk, e₁, e₂)) :
    let K := RawOb.fib E E B p p
    let map := rawProdMap P K P E (.id P) (if usePi1 then .pi1 E E B p p else .pi2 E E B p p)
    let u : GlueCarrier (rawProd P K) := (rawPair .top P K (glueSyn P xP) γk, xP, (γk, e₁, e₂))
    let v : GlueCarrier (rawProd P E) :=
      (rawPair .top P E (glueSyn P xP) (glueSyn E (if usePi1 then e₁ else e₂)),
       xP, if usePi1 then e₁ else e₂)
    glueOb (rawProd P E) (glueMor map (rawProd P K) (rawProd P E) u) v := by
  have ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  have ⟨hEb, _⟩ := Protop.Eff.wfOb_of_wfMor hp
  have hxRel := glueOb_pureRel P hxP
  have hkRel := glueOb_pureRel (.fib E E B p p) hk
  rw [glueOb_fib] at hk
  rcases hk with ⟨_, hpk1, hpk2, _, _, he1, he2, _, _⟩
  cases usePi1 with
  | true =>
    dsimp only []
    have heRel := glueOb_pureRel E he1
    have hPi1Wf : WfMor (.pi1 E E B p p) (.fib E E B p p) E := .pi1 hp hp
    have hPi1P : (RawMor.pi1 E E B p p).isPure = true := by
      simp [RawMor.isPure, hE, hB, hpp]
    have hProdMap := RawPureRel.prodMap_pair (.id hP) hPi1Wf hxRel.wf_left hkRel.wf_left
      hPp hPi1P hxRel.isPure_left hkRel.isPure_left
    have hPairEq := hProdMap.trans (RawPureRel.pairCong
      (RawPureRel.leftId hxRel.wf_left hxRel.isPure_left) hpk1)
    have hp1a := RawPureRel.comp_r (.pi1 (.bang hP) (.bang hEb)) (by simp [RawOb.isPure, RawMor.isPure, hPp, hE]) hPairEq
      |>.trans (RawPureRel.pair1 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left)
    have hp2a := RawPureRel.comp_r (.pi2 (.bang hP) (.bang hEb)) (by simp [RawOb.isPure, RawMor.isPure, hPp, hE]) hPairEq
      |>.trans (RawPureRel.pair2 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left)
    have hp1b := RawPureRel.pair1 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left
    have hp2b := RawPureRel.pair2 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left
    have hMapEq : glueMor (rawProdMap P (RawOb.fib E E B p p) P E (.id P) (.pi1 E E B p p))
        (rawProd P (RawOb.fib E E B p p)) (rawProd P E)
        (rawPair .top P (RawOb.fib E E B p p) (glueSyn P xP) γk, xP, (γk, e₁, e₂)) =
        (.comp .top (rawProd P (RawOb.fib E E B p p)) (rawProd P E)
          (rawProdMap P (RawOb.fib E E B p p) P E (.id P) (.pi1 E E B p p))
          (rawPair .top P (RawOb.fib E E B p p) (glueSyn P xP) γk), xP, e₁) := by
      dsimp only [rawProdMap, rawProd]
      rw [glueMor_fib, glueMor_comp, glueMor_id, glueMor_pi1, glueMor_comp, glueMor_pi1, glueMor_pi2]
    simp only [ite_true]
    rw [hMapEq]
    dsimp only [rawProd]
    rw [glueOb_fib]
    exact ⟨hPairEq, hp1a, hp2a, hp1b, hp2b, hxP, he1,
      (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  | false =>
    dsimp only []
    have heRel := glueOb_pureRel E he2
    have hPi2Wf : WfMor (.pi2 E E B p p) (.fib E E B p p) E := .pi2 hp hp
    have hPi2P : (RawMor.pi2 E E B p p).isPure = true := by
      simp [RawMor.isPure, hE, hB, hpp]
    have hProdMap := RawPureRel.prodMap_pair (.id hP) hPi2Wf hxRel.wf_left hkRel.wf_left
      hPp hPi2P hxRel.isPure_left hkRel.isPure_left
    have hPairEq := hProdMap.trans (RawPureRel.pairCong
      (RawPureRel.leftId hxRel.wf_left hxRel.isPure_left) hpk2)
    have hp1a := RawPureRel.comp_r (.pi1 (.bang hP) (.bang hEb)) (by simp [RawOb.isPure, RawMor.isPure, hPp, hE]) hPairEq
      |>.trans (RawPureRel.pair1 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left)
    have hp2a := RawPureRel.comp_r (.pi2 (.bang hP) (.bang hEb)) (by simp [RawOb.isPure, RawMor.isPure, hPp, hE]) hPairEq
      |>.trans (RawPureRel.pair2 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left)
    have hp1b := RawPureRel.pair1 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left
    have hp2b := RawPureRel.pair2 hxRel.wf_left heRel.wf_left hxRel.isPure_left heRel.isPure_left
    have hMapEq : glueMor (rawProdMap P (RawOb.fib E E B p p) P E (.id P) (.pi2 E E B p p))
        (rawProd P (RawOb.fib E E B p p)) (rawProd P E)
        (rawPair .top P (RawOb.fib E E B p p) (glueSyn P xP) γk, xP, (γk, e₁, e₂)) =
        (.comp .top (rawProd P (RawOb.fib E E B p p)) (rawProd P E)
          (rawProdMap P (RawOb.fib E E B p p) P E (.id P) (.pi2 E E B p p))
          (rawPair .top P (RawOb.fib E E B p p) (glueSyn P xP) γk), xP, e₂) := by
      dsimp only [rawProdMap, rawProd]
      rw [glueMor_fib, glueMor_comp, glueMor_id, glueMor_pi1, glueMor_comp, glueMor_pi2, glueMor_pi2]
    simp only [if_neg Bool.false_ne_true]
    rw [hMapEq]
    dsimp only [rawProd]
    rw [glueOb_fib]
    exact ⟨hPairEq, hp1a, hp2a, hp1b, hp2b, hxP, he2,
      (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩

private theorem glueSound_imDescParam {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hZ : WfOb Z) (hp : WfMor p E B) (hf : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))))
    (hPp : P.isPure = true) (hZp : Z.isPure = true) (hpp : p.isPure = true)
    (hfp : f.isPure = true) (hRespp : hResp.isPure = true)
    (hsp : GlueSoundMor p E B) (hsf : GlueSoundMor f (rawProd P E) Z)
    (hsResp : GlueSoundProof (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p)))) :
    GlueSoundMor (.imDescParam P E B Z p f hResp) (rawProd P (rawImComp E B p)) Z := by
  have ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  have ⟨hEb, hBb⟩ := Protop.Eff.wfOb_of_wfMor hp
  have hImDescWf : WfMor (.imDescParam P E B Z p f hResp) (rawProd P (rawImComp E B p)) Z :=
    .imDescParam hP hZ hp hf hRespWf
  have hImDescP : (RawMor.imDescParam P E B Z p f hResp).isPure = true := by
    simp [RawMor.isPure, hPp, hZp, hE, hB, hpp, hfp, hRespp]
  have hImCompWf := RawPureRel.imComp_wf hp
  have hImCompP := RawPureRel.imComp_isPure hE hB hpp
  have mkProdE : ∀ {xP : GlueCarrier P} {e : GlueCarrier E},
      glueOb P xP xP → glueOb E e e →
      glueOb (rawProd P E) (rawPair .top P E (glueSyn P xP) (glueSyn E e), xP, e)
        (rawPair .top P E (glueSyn P xP) (glueSyn E e), xP, e) := by
    intro xP e hxP he
    have hxR := glueOb_pureRel P hxP
    have heR := glueOb_pureRel E he
    have hp1 := RawPureRel.pair1 hxR.wf_left heR.wf_left hxR.isPure_left heR.isPure_left
    have hp2 := RawPureRel.pair2 hxR.wf_left heR.wf_left hxR.isPure_left heR.isPure_left
    rw [glueOb_fib]
    exact ⟨RawPureRel.refl (RawPureRel.pair_wf hxR.wf_left heR.wf_left)
        (RawPureRel.pair_isPure rfl hPp hE hxR.isPure_left heR.isPure_left),
      hp1, hp2, hp1, hp2, hxP, he, (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  refine glueSoundMor_of_sym ?_ ?_
  · rintro ⟨γ₁, xP₁, ⟨γI₁, b₁, ⟨⟩⟩⟩ ⟨γ₂, xP₂, ⟨γI₂, b₂, ⟨⟩⟩⟩ h
    rw [glueOb_fib] at h
    have hxP : glueOb P xP₁ xP₂ := h.2.2.2.2.2.1
    have hI : glueOb (rawImComp E B p) (γI₁, b₁, ()) (γI₂, b₂, ()) := h.2.2.2.2.2.2.1
    have hw₁ := imWitness_spec (glueOb_refl_left hI)
    have hw₂ := imWitness_spec (glueOb_refl_right hI)
    rw [glueOb_fib] at hI
    have hb : glueOb B b₁ b₂ := hI.2.2.2.2.2.1
    let e₁ := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) b₁)
    let e₂ := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) b₂)
    have hpe : glueOb B (glueMor p E B e₁) (glueMor p E B e₂) :=
      glueOb_trans B hw₁.2 (glueOb_trans B hb (glueOb_sym B hw₂.2))
    have he₁R := glueOb_pureRel E hw₁.1
    have he₂R := glueOb_pureRel E hw₂.1
    have hpeSyn : RawPureRel .top B (.comp .top E B p (glueSyn E e₁)) (.comp .top E B p (glueSyn E e₂)) :=
      (glueSoundMor_syn_left hsp hw₁.1).sym.trans
        ((glueOb_pureRel B hpe).trans (glueSoundMor_syn_left hsp hw₂.1))
    let γk : RawMor := .fib E E B .top p p (glueSyn E e₁) (glueSyn E e₂) hpeSyn.choose
    let k : GlueCarrier (.fib E E B p p) := (γk, e₁, e₂)
    have hkk : glueOb (.fib E E B p p) k k := by
      have hp1 := RawPureRel.fib1_with hp hp he₁R.wf_left he₂R.wf_left hpeSyn.choose_spec.1
        hpp hpp he₁R.isPure_left he₂R.isPure_left hpeSyn.choose_spec.2
      have hp2 := RawPureRel.fib2_with hp hp he₁R.wf_left he₂R.wf_left hpeSyn.choose_spec.1
        hpp hpp he₁R.isPure_left he₂R.isPure_left hpeSyn.choose_spec.2
      have hγkWf : WfMor γk .top (.fib E E B p p) :=
        .fib hp hp he₁R.wf_left he₂R.wf_left hpeSyn.choose_spec.1
      have hγkP : γk.isPure = true := by
        simp [γk, e₁, e₂, RawOb.isPure, RawMor.isPure, hE, hB, hpp, he₁R.isPure_left, he₂R.isPure_left, hpeSyn.choose_spec.2]
      rw [glueOb_fib]
      exact ⟨RawPureRel.refl hγkWf hγkP, hp1, hp2, hp1, hp2, hw₁.1, hw₂.1, hpe, hpe⟩
    let K := RawOb.fib E E B p p
    let u₁ : GlueCarrier (rawProd P K) := (rawPair .top P K (glueSyn P xP₁) γk, xP₁, k)
    let u₂ : GlueCarrier (rawProd P K) := (rawPair .top P K (glueSyn P xP₂) γk, xP₂, k)
    have hu₁₂ : glueOb (rawProd P K) u₁ u₂ := by
      have hx₁R := glueOb_pureRel P (glueOb_refl_left hxP)
      have hx₂R := glueOb_pureRel P (glueOb_refl_right hxP)
      have hkR := glueOb_pureRel K hkk
      have hPairEq := RawPureRel.pairCong (glueOb_pureRel P hxP) (RawPureRel.refl hkR.wf_left hkR.isPure_left)
      have hp1a := RawPureRel.pair1 hx₁R.wf_left hkR.wf_left hx₁R.isPure_left hkR.isPure_left
      have hp2a := RawPureRel.pair2 hx₁R.wf_left hkR.wf_left hx₁R.isPure_left hkR.isPure_left
      have hp1b := RawPureRel.pair1 hx₂R.wf_left hkR.wf_left hx₂R.isPure_left hkR.isPure_left
      have hp2b := RawPureRel.pair2 hx₂R.wf_left hkR.wf_left hx₂R.isPure_left hkR.isPure_left
      rw [glueOb_fib]
      exact ⟨hPairEq, hp1a, hp2a, hp1b, hp2b, hxP, hkk,
        (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
    have hResp12 := hsResp u₁ u₂ hu₁₂
    rw [glueMor_comp, glueMor_comp] at hResp12
    have hMap1 := glueOb_prod_fib_map hP hp hPp hpp true (glueOb_refl_left hxP) hkk
    have hMap2 := glueOb_prod_fib_map hP hp hPp hpp false (glueOb_refl_right hxP) hkk
    have hF1 := (hsf _ _ hMap1).1
    have hF2 := (hsf _ _ hMap2).1
    rw [glueMor_imDescParam, glueMor_imDescParam]
    exact glueOb_trans Z (glueOb_sym Z hF1) (glueOb_trans Z hResp12 hF2)
  · rintro ⟨γ, xP, ⟨γI, b, ⟨⟩⟩⟩ hself
    have hDomRel := glueOb_pureRel (rawProd P (rawImComp E B p)) hself
    rw [glueOb_fib] at hself
    rcases hself with ⟨_, hγ1, hγ2, _, _, hxP, hI, _, _⟩
    have hw := imWitness_spec hI
    let e := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) b)
    have hxR := glueOb_pureRel P hxP
    have heR := glueOb_pureRel E hw.1
    have hγIRel := glueOb_pureRel (rawImComp E B p) hI
    rw [glueOb_fib] at hI
    have hI1 := hI.2.1
    have hpe : RawPureRel .top B (.comp .top E B p (glueSyn E e)) (glueSyn B b) :=
      (glueSoundMor_syn_left hsp hw.1).sym.trans (glueOb_pureRel B hw.2)
    have hLiftPi1 : RawPureRel .top B
        (.comp .top (rawImComp E B p) B (.pi1 B .top .omega (.im E B p) .true)
          (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)))
        (.comp .top (rawImComp E B p) B (.pi1 B .top .omega (.im E B p) .true) γI) := by
      have ha := RawPureRel.ass_sym (.pi1 (.im hp) .true) (RawPureRel.imLift_wf hp) heR.wf_left
        (by simp [RawOb.isPure, RawMor.isPure, hE, hB, hpp]) (RawPureRel.imLift_isPure hE hB hpp) heR.isPure_left
      have hb := RawPureRel.comp_l (RawPureRel.fib1_with (.im hp) .true hp (.bang hEb) (.imIntro hp)
        (by simp [RawMor.isPure, hE, hB, hpp]) rfl hpp hE (by simp [RawProof.isPure, hE, hB, hpp]))
        heR.wf_left heR.isPure_left
      exact ha.trans (hb.trans (hpe.trans hI1.sym))
    have hLiftPi2 : RawPureRel .top .top
        (.comp .top (rawImComp E B p) .top (.pi2 B .top .omega (.im E B p) .true)
          (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)))
        (.comp .top (rawImComp E B p) .top (.pi2 B .top .omega (.im E B p) .true) γI) :=
      RawPureRel.term
        (.comp (.pi2 (.im hp) .true) (.comp (RawPureRel.imLift_wf hp) heR.wf_left))
        (.comp (.pi2 (.im hp) .true) hγIRel.wf_left)
        (by simp [e, RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left])
        (by simp [RawOb.isPure, RawMor.isPure, hE, hB, hpp, hγIRel.isPure_left])
    have hLiftEq : RawPureRel .top (rawImComp E B p)
        (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)) γI :=
      RawPureRel.fibUnique (.im hp) .true (.comp (RawPureRel.imLift_wf hp) heR.wf_left) hγIRel.wf_left
        (by simp [RawMor.isPure, hE, hB, hpp]) rfl
        (by simp [e, RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left]) hγIRel.isPure_left
        hLiftPi1 hLiftPi2
    have hPairDomEq : RawPureRel .top (rawProd P (rawImComp E B p))
        (rawPair .top P (rawImComp E B p) (glueSyn P xP)
          (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)))
        γ := by
      have hp1 := RawPureRel.pair1 hxR.wf_left (.comp (RawPureRel.imLift_wf hp) heR.wf_left)
        hxR.isPure_left (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left])
      have hp2 := RawPureRel.pair2 hxR.wf_left (.comp (RawPureRel.imLift_wf hp) heR.wf_left)
        hxR.isPure_left (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left])
      exact RawPureRel.pairUnique
        (RawPureRel.pair_wf hxR.wf_left (.comp (RawPureRel.imLift_wf hp) heR.wf_left)) hDomRel.wf_left
        (RawPureRel.pair_isPure rfl hPp hImCompP hxR.isPure_left
          (by simp [e, RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left]))
        hDomRel.isPure_left
        (hp1.trans hγ1.sym) (hp2.trans (hLiftEq.trans hγ2.sym))
    have hF := glueSoundMor_syn_left hsf (mkProdE hxP hw.1)
    have hBeta := (RawPureRel.comp_l
      (RawPureRel.imDescParamBeta_with hP hZ hp hf hRespWf hPp hZp hpp hfp hRespp).sym
      (RawPureRel.pair_wf hxR.wf_left heR.wf_left)
      (RawPureRel.pair_isPure rfl hPp hE hxR.isPure_left heR.isPure_left))
    have hAss := RawPureRel.ass hImDescWf (RawPureRel.imParamMap_wf hP hp)
      (RawPureRel.pair_wf hxR.wf_left heR.wf_left)
      hImDescP (RawPureRel.imParamMap_isPure hPp hE hB hpp)
      (RawPureRel.pair_isPure rfl hPp hE hxR.isPure_left heR.isPure_left)
    have hImPair := RawPureRel.comp_r hImDescWf hImDescP
      (RawPureRel.imParamMap_pair hP hp hxR.wf_left heR.wf_left hPp hpp hxR.isPure_left heR.isPure_left)
    have hFinal := RawPureRel.comp_r hImDescWf hImDescP hPairDomEq
    rw [glueMor_imDescParam]
    exact hF.trans (hBeta.trans (hAss.trans (hImPair.trans hFinal)))

-- Proof rules -----------------------------------------------------------

private theorem glueSound_pi1Pi2_with {X Y S : RawOb} {f g : RawMor}
    (hsf : GlueSoundMor f X S) :
    GlueSoundProof (.fib X Y S f g) S
      (.comp (.fib X Y S f g) X S f (.pi1 X Y S f g))
      (.comp (.fib X Y S f g) Y S g (.pi2 X Y S f g)) := by
  rintro ⟨γ₁, x₁, y₁⟩ ⟨γ₂, x₂, y₂⟩ h
  rw [glueOb_fib] at h
  rcases h with ⟨_, _, _, _, _, hx, _, _, hs2⟩
  rw [glueMor_comp, glueMor_comp, glueMor_pi1, glueMor_pi2]
  exact glueOb_trans S (hsf x₁ x₂ hx).1 hs2

private theorem glueSound_fibUnique {X Y S Z : RawOb} {f g a b : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hsa : GlueSoundMor a Z (.fib X Y S f g))
    (hsb : GlueSoundMor b Z (.fib X Y S f g))
    (hsp₁ : GlueSoundProof Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
                               (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b))
    (hsp₂ : GlueSoundProof Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
                               (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b)) :
    GlueSoundProof Z (.fib X Y S f g) a b := by
  intro z₁ z₂ hz
  have ⟨hX, hS⟩ := wfMor_endpoints_isPure hf hfp
  have ⟨hY, _⟩ := wfMor_endpoints_isPure hg hgp
  have ha := hsa z₁ z₁ (glueOb_refl_left hz)
  have hb := hsb z₂ z₂ (glueOb_refl_right hz)
  have hp1 := hsp₁ z₁ z₂ hz
  have hp2 := hsp₂ z₁ z₂ hz
  rw [glueMor_comp, glueMor_comp] at hp1 hp2
  cases haEq : glueMor a Z (.fib X Y S f g) z₁ with
  | mk γ₁ p₁ =>
    cases p₁ with
    | mk x₁ y₁ =>
      cases hbEq : glueMor b Z (.fib X Y S f g) z₂ with
      | mk γ₂ p₂ =>
        cases p₂ with
        | mk x₂ y₂ =>
          have haObs := ha.1
          have hbObs := hb.1
          rw [haEq, glueOb_fib] at haObs
          rw [hbEq, glueOb_fib] at hbObs
          rw [haEq, hbEq, glueMor_pi1, glueMor_pi1] at hp1
          rw [haEq, hbEq, glueMor_pi2, glueMor_pi2] at hp2
          have hγ1 := haObs.1.wf_left
          have hγ1P := haObs.1.isPure_left
          have hγ2 := hbObs.1.wf_left
          have hγ2P := hbObs.1.isPure_left
          have hpi1Eq : RawPureRel .top X
              (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) γ₁)
              (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) γ₂) :=
            haObs.2.1.trans ((glueOb_pureRel X hp1).trans hbObs.2.1.sym)
          have hpi2Eq : RawPureRel .top Y
              (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) γ₁)
              (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) γ₂) :=
            haObs.2.2.1.trans ((glueOb_pureRel Y hp2).trans hbObs.2.2.1.sym)
          have hγEq := RawPureRel.fibUnique hf hg hγ1 hγ2 hfp hgp hγ1P hγ2P hpi1Eq hpi2Eq
          rw [glueOb_fib]
          exact ⟨hγEq, haObs.2.1, haObs.2.2.1, hbObs.2.1, hbObs.2.2.1,
            hp1, hp2, haObs.2.2.2.2.2.2.2.1, hbObs.2.2.2.2.2.2.2.1⟩

private theorem glueSound_curryEval {X Y Z : RawOb} {f : RawMor} {q : RawProof}
    (_hX : WfOb X) (_hZ : WfOb Z)
    (hXp : X.isPure = true) (hZp : Z.isPure = true)
    (hsf : GlueSoundMor f (rawProd Z X) Y) :
    GlueSoundProof (rawProd Z X) Y
      (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f := by
  rintro ⟨γ₁, z₁, x₁⟩ ⟨γ₂, z₂, x₂⟩ h
  have hz₁ := (glueOb_fib Z X .top _ _ _ _ _ _ _ _).mp (glueOb_refl_left h)
  have hzRel := glueOb_pureRel Z hz₁.2.2.2.2.2.1
  have hxRel := glueOb_pureRel X hz₁.2.2.2.2.2.2.1
  have hp1 := RawPureRel.pair1 hzRel.wf_left hxRel.wf_left hzRel.isPure_left hxRel.isPure_left
  have hp2 := RawPureRel.pair2 hzRel.wf_left hxRel.wf_left hzRel.isPure_left hxRel.isPure_left
  have hPairEq : RawPureRel .top (rawProd Z X) (rawPair .top Z X (glueSyn Z z₁) (glueSyn X x₁)) γ₁ :=
    RawPureRel.pairUnique (RawPureRel.pair_wf hzRel.wf_left hxRel.wf_left) hz₁.1.wf_left
      (RawPureRel.pair_isPure rfl hZp hXp hzRel.isPure_left hxRel.isPure_left) hz₁.1.isPure_left
      (hp1.trans hz₁.2.1.sym) (hp2.trans hz₁.2.2.1.sym)
  have hu : glueOb (rawProd Z X) (rawPair .top Z X (glueSyn Z z₁) (glueSyn X x₁), z₁, x₁) (γ₂, z₂, x₂) := by
    rw [glueOb_fib] at h ⊢
    exact ⟨hPairEq.trans h.1, hp1, hp2, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  rw [glueMor_comp, glueMor_fib, glueMor_comp, glueMor_pi1, glueMor_pi2, glueMor_curry]
  dsimp only [rawProd]
  rw [glueMor_eval_fib]
  exact (hsf _ _ hu).1

private theorem glueSound_curryUnique {X Y Z : RawOb} {f g : RawMor} {q p : RawProof}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hf : WfMor f (rawProd Z X) Y) (hg : WfMor g Z (.exp Y X))
    (hq : WfProof q (rawProd Z X) .top
      (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))))
    (hp : WfProof p (rawProd Z X) Y
      (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f)
    (hXp : X.isPure = true) (hYp : Y.isPure = true) (hZp : Z.isPure = true)
    (hfp : f.isPure = true) (hgp : g.isPure = true) (hqp : q.isPure = true) (hpp : p.isPure = true)
    (hsf : GlueSoundMor f (rawProd Z X) Y)
    (hsg : GlueSoundMor g Z (.exp Y X))
    (hsp : GlueSoundProof (rawProd Z X) Y
      (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f) :
    GlueSoundProof Z (.exp Y X) g (.curry X Y Z f) := by
  have hCurryMor := glueSound_curry hX hY hZ hf hXp hYp hZp hfp hsf
  have hExpB : WfOb (.exp Y X) := .exp hY hX
  have hExpP : (RawOb.exp Y X).isPure = true := by simp [RawOb.isPure, hYp, hXp]
  have hCurryWf : WfMor (.curry X Y Z f) Z (.exp Y X) := .curry hX hY hZ hf
  have hCurryP : (RawMor.curry X Y Z f).isPure = true := by
    simp [RawMor.isPure, hXp, hYp, hZp, hfp]
  have hEvalWf : WfMor (.eval X Y) (rawProd (.exp Y X) X) Y := .eval hX hY
  have hEvalP : (RawMor.eval X Y).isPure = true := by simp [RawMor.isPure, hXp, hYp]
  have hp1TopWf : WfMor (.pi1 .top X .top (.bang .top) (.bang X)) (rawProd .top X) .top :=
    .pi1 (.bang .top) (.bang hX)
  have hp2TopWf : WfMor (.pi2 .top X .top (.bang .top) (.bang X)) (rawProd .top X) X :=
    .pi2 (.bang .top) (.bang hX)
  have hp1TopP : (RawMor.pi1 .top X .top (.bang .top) (.bang X)).isPure = true := by
    simp [RawOb.isPure, RawMor.isPure, hXp]
  have hp2TopP : (RawMor.pi2 .top X .top (.bang .top) (.bang X)).isPure = true := by
    simp [RawOb.isPure, RawMor.isPure, hXp]
  have hp1ZWf : WfMor (.pi1 Z X .top (.bang Z) (.bang X)) (rawProd Z X) Z :=
    .pi1 (.bang hZ) (.bang hX)
  have hp2ZWf : WfMor (.pi2 Z X .top (.bang Z) (.bang X)) (rawProd Z X) X :=
    .pi2 (.bang hZ) (.bang hX)
  have hp1ZP : (RawMor.pi1 Z X .top (.bang Z) (.bang X)).isPure = true := by
    simp [RawOb.isPure, RawMor.isPure, hZp, hXp]
  have hp2ZP : (RawMor.pi2 Z X .top (.bang Z) (.bang X)).isPure = true := by
    simp [RawOb.isPure, RawMor.isPure, hZp, hXp]
  have hp1EWf : WfMor (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) (rawProd (.exp Y X) X) (.exp Y X) :=
    .pi1 (.bang hExpB) (.bang hX)
  have hp2EWf : WfMor (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) (rawProd (.exp Y X) X) X :=
    .pi2 (.bang hExpB) (.bang hX)
  have hp1EP : (RawMor.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)).isPure = true := by
    simp [RawOb.isPure, RawMor.isPure, hYp, hXp]
  have hp2EP : (RawMor.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)).isPure = true := by
    simp [RawOb.isPure, RawMor.isPure, hYp, hXp]
  have hSynEq : ∀ z : GlueCarrier Z, glueOb Z z z →
      RawPureRel .top (.exp Y X) (.comp .top Z (.exp Y X) g (glueSyn Z z))
        (.comp .top Z (.exp Y X) (.curry X Y Z f) (glueSyn Z z)) := by
    intro z hzz
    have hzR := glueOb_pureRel Z hzz
    let topX := rawProd .top X
    let prodZX := rawProd Z X
    let prodExpX := rawProd (.exp Y X) X
    let σ := rawProdMap .top X Z X (glueSyn Z z) (.id X)
    have hσWf : WfMor σ topX prodZX := RawPureRel.prodMap_wf hzR.wf_left (.id hX)
    have hσP : σ.isPure = true := RawPureRel.prodMap_isPure rfl hXp hZp hXp hzR.isPure_left hXp
    let f' := RawMor.comp topX prodZX Y f σ
    have hf'Wf : WfMor f' topX Y := .comp hf hσWf
    have hf'P : f'.isPure = true := by
      simp [f', topX, prodZX, RawOb.isPure, RawMor.isPure, hXp, hZp, hYp, hfp, hσP]
    -- Part 1: g ∘ z ≈ curry f'
    let g1 := RawMor.comp .top Z (.exp Y X) g (glueSyn Z z)
    have hg1Wf : WfMor g1 .top (.exp Y X) := .comp hg hzR.wf_left
    have hg1P : g1.isPure = true := by simp [g1, RawOb.isPure, RawMor.isPure, hZp, hYp, hXp, hgp, hzR.isPure_left]
    let q1 : RawProof := .term topX
      (.comp topX (.exp Y X) .top (.bang (.exp Y X)) (.comp topX .top (.exp Y X) g1 (.pi1 .top X .top (.bang .top) (.bang X))))
      (.comp topX X .top (.bang X) (.pi2 .top X .top (.bang .top) (.bang X)))
    have hq1Wf : WfProof q1 topX .top _ _ :=
      .term (.comp (.bang hExpB) (.comp hg1Wf hp1TopWf)) (.comp (.bang hX) hp2TopWf)
    have hq1P : q1.isPure = true := by
      simp [q1, topX, RawProof.isPure, RawMor.isPure, RawOb.isPure, hXp, hYp, hg1P]
    let fib1 := RawMor.fib (.exp Y X) X .top topX (.bang (.exp Y X)) (.bang X)
      (.comp topX .top (.exp Y X) g1 (.pi1 .top X .top (.bang .top) (.bang X)))
      (.pi2 .top X .top (.bang .top) (.bang X)) q1
    have hfib1Wf : WfMor fib1 topX prodExpX :=
      .fib (.bang hExpB) (.bang hX) (.comp hg1Wf hp1TopWf) hp2TopWf hq1Wf
    have hfib1P : fib1.isPure = true := by
      simp [fib1, topX, RawMor.isPure, RawOb.isPure, hXp, hYp, hg1P, hq1P]
    let fibOrig := RawMor.fib (.exp Y X) X .top prodZX (.bang (.exp Y X)) (.bang X)
      (.comp prodZX Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
      (.pi2 Z X .top (.bang Z) (.bang X)) q
    have hfibOrigWf : WfMor fibOrig prodZX prodExpX :=
      .fib (.bang hExpB) (.bang hX) (.comp hg hp1ZWf) hp2ZWf hq
    have hfibOrigP : fibOrig.isPure = true := by
      simp [fibOrig, prodZX, RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hgp, hqp]
    have hfib_pi1 : RawPureRel topX (.exp Y X)
        (.comp topX prodExpX (.exp Y X) (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) fib1)
        (.comp topX prodExpX (.exp Y X) (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X))
          (.comp topX prodZX prodExpX fibOrig σ)) := by
      have ha := RawPureRel.fib1_with (.bang hExpB) (.bang hX) (.comp hg1Wf hp1TopWf) hp2TopWf hq1Wf
        hExpP hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hg1P]) hp1TopP hq1P
      have hb := RawPureRel.ass hg hzR.wf_left hp1TopWf hgp hzR.isPure_left hp1TopP
      have hσ1 := (RawPureRel.fib1_with (.bang hZ) (.bang hX) (.comp hzR.wf_left hp1TopWf)
        (.comp (.id hX) hp2TopWf)
        (.term (.comp (.bang hZ) (.comp hzR.wf_left hp1TopWf)) (.comp (.bang hX) (.comp (.id hX) hp2TopWf)))
        hZp hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])
        (by simp [RawMor.isPure, RawOb.isPure, hXp])
        (by simp [RawProof.isPure, RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])).sym
      have hc := RawPureRel.comp_r hg hgp hσ1
      have hd := RawPureRel.ass_sym hg hp1ZWf hσWf hgp hp1ZP hσP
      have he := RawPureRel.comp_l (RawPureRel.fib1_with (.bang hExpB) (.bang hX) (.comp hg hp1ZWf) hp2ZWf hq
        hExpP hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hgp]) hp2ZP hqp).sym
        hσWf hσP
      have hf1 := RawPureRel.ass hp1EWf hfibOrigWf hσWf hp1EP hfibOrigP hσP
      exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans hf1))))
    have hfib_pi2 : RawPureRel topX X
        (.comp topX prodExpX X (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) fib1)
        (.comp topX prodExpX X (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X))
          (.comp topX prodZX prodExpX fibOrig σ)) := by
      have ha := RawPureRel.fib2_with (.bang hExpB) (.bang hX) (.comp hg1Wf hp1TopWf) hp2TopWf hq1Wf
        hExpP hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hg1P]) hp1TopP hq1P
      have hσ2 := (RawPureRel.fib2_with (.bang hZ) (.bang hX) (.comp hzR.wf_left hp1TopWf)
        (.comp (.id hX) hp2TopWf)
        (.term (.comp (.bang hZ) (.comp hzR.wf_left hp1TopWf)) (.comp (.bang hX) (.comp (.id hX) hp2TopWf)))
        hZp hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])
        (by simp [RawMor.isPure, RawOb.isPure, hXp])
        (by simp [RawProof.isPure, RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])).sym
      have hb := (RawPureRel.leftId hp2TopWf hp2TopP).sym.trans hσ2
      have hc := RawPureRel.comp_l (RawPureRel.fib2_with (.bang hExpB) (.bang hX) (.comp hg hp1ZWf) hp2ZWf hq
        hExpP hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hgp]) hp2ZP hqp).sym
        hσWf hσP
      have hd := RawPureRel.ass hp2EWf hfibOrigWf hσWf hp2EP hfibOrigP hσP
      exact ha.trans (hb.trans (hc.trans hd))
    have hfib1Eq := RawPureRel.pairUnique hfib1Wf (.comp hfibOrigWf hσWf) hfib1P
      (by simp [topX, prodZX, RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hfibOrigP, hσP]) hfib_pi1 hfib_pi2
    have hEval1 : RawPureRel topX Y (.comp topX prodExpX Y (.eval X Y) fib1) f' :=
      (RawPureRel.comp_r hEvalWf hEvalP hfib1Eq).trans
        ((RawPureRel.ass_sym hEvalWf hfibOrigWf hσWf hEvalP hfibOrigP hσP).trans
          (RawPureRel.comp_l ⟨p, hp, hpp⟩ hσWf hσP))
    have hG1Eq : RawPureRel .top (.exp Y X) g1 (.curry X Y .top f') :=
      ⟨.curryUnique X Y .top f' g1 q1 hEval1.choose,
       .curryUnique hX hY .top hf'Wf hg1Wf hq1Wf hEval1.choose_spec.1,
       by simp [RawOb.isPure, RawProof.isPure, hXp, hYp, hf'P, hg1P, hq1P, hEval1.choose_spec.2]⟩
    -- Part 2: curry f ∘ z ≈ curry f'
    let g2 := RawMor.comp .top Z (.exp Y X) (.curry X Y Z f) (glueSyn Z z)
    have hg2Wf : WfMor g2 .top (.exp Y X) := .comp hCurryWf hzR.wf_left
    have hg2P : g2.isPure = true := by simp [g2, RawOb.isPure, RawMor.isPure, hZp, hYp, hXp, hfp, hzR.isPure_left]
    let q2 : RawProof := .term topX
      (.comp topX (.exp Y X) .top (.bang (.exp Y X)) (.comp topX .top (.exp Y X) g2 (.pi1 .top X .top (.bang .top) (.bang X))))
      (.comp topX X .top (.bang X) (.pi2 .top X .top (.bang .top) (.bang X)))
    have hq2Wf : WfProof q2 topX .top _ _ :=
      .term (.comp (.bang hExpB) (.comp hg2Wf hp1TopWf)) (.comp (.bang hX) hp2TopWf)
    have hq2P : q2.isPure = true := by
      simp [q2, topX, RawProof.isPure, RawMor.isPure, RawOb.isPure, hXp, hYp, hg2P]
    let fib2 := RawMor.fib (.exp Y X) X .top topX (.bang (.exp Y X)) (.bang X)
      (.comp topX .top (.exp Y X) g2 (.pi1 .top X .top (.bang .top) (.bang X)))
      (.pi2 .top X .top (.bang .top) (.bang X)) q2
    have hfib2Wf : WfMor fib2 topX prodExpX :=
      .fib (.bang hExpB) (.bang hX) (.comp hg2Wf hp1TopWf) hp2TopWf hq2Wf
    have hfib2P : fib2.isPure = true := by
      simp [fib2, topX, RawMor.isPure, RawOb.isPure, hXp, hYp, hg2P, hq2P]
    let pairExp := rawPair topX (.exp Y X) X
      (.comp topX Z (.exp Y X) (.curry X Y Z f) (.comp topX .top Z (glueSyn Z z) (.pi1 .top X .top (.bang .top) (.bang X))))
      (.pi2 .top X .top (.bang .top) (.bang X))
    have hPairExp1 : RawPureRel topX (.exp Y X)
        (.comp topX prodExpX (.exp Y X) (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) fib2)
        (.comp topX prodExpX (.exp Y X) (.pi1 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) pairExp) :=
      (RawPureRel.fib1_with (.bang hExpB) (.bang hX) (.comp hg2Wf hp1TopWf) hp2TopWf hq2Wf
        hExpP hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hg2P]) hp1TopP hq2P).trans
      ((RawPureRel.ass hCurryWf hzR.wf_left hp1TopWf hCurryP hzR.isPure_left hp1TopP).trans
        (RawPureRel.pair1 (.comp hCurryWf (.comp hzR.wf_left hp1TopWf)) hp2TopWf
          (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hfp, hzR.isPure_left]) hp2TopP).sym)
    have hPairExp2 : RawPureRel topX X
        (.comp topX prodExpX X (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) fib2)
        (.comp topX prodExpX X (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) pairExp) :=
      (RawPureRel.fib2_with (.bang hExpB) (.bang hX) (.comp hg2Wf hp1TopWf) hp2TopWf hq2Wf
        hExpP hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hg2P]) hp1TopP hq2P).trans
      (RawPureRel.pair2 (.comp hCurryWf (.comp hzR.wf_left hp1TopWf)) hp2TopWf
        (by simp [RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hfp, hzR.isPure_left]) hp2TopP).sym
    have hfib2Eq := RawPureRel.pairUnique hfib2Wf
      (RawPureRel.pair_wf (.comp hCurryWf (.comp hzR.wf_left hp1TopWf)) hp2TopWf)
      hfib2P (RawPureRel.pair_isPure (by simp [topX, RawOb.isPure, RawMor.isPure, hXp]) hExpP hXp
        (by simp [topX, RawMor.isPure, RawOb.isPure, hXp, hYp, hZp, hfp, hzR.isPure_left]) hp2TopP)
      hPairExp1 hPairExp2
    have hPairSig : RawPureRel topX prodZX
        (rawPair topX Z X (.comp topX .top Z (glueSyn Z z) (.pi1 .top X .top (.bang .top) (.bang X)))
          (.pi2 .top X .top (.bang .top) (.bang X)))
        σ := by
      have hp1 := RawPureRel.pair1 (.comp hzR.wf_left hp1TopWf) hp2TopWf
        (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left]) hp2TopP
      have hp2 := RawPureRel.pair2 (.comp hzR.wf_left hp1TopWf) hp2TopWf
        (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left]) hp2TopP
      have hσ1 := RawPureRel.fib1_with (.bang hZ) (.bang hX) (.comp hzR.wf_left hp1TopWf) (.comp (.id hX) hp2TopWf)
        (.term (.comp (.bang hZ) (.comp hzR.wf_left hp1TopWf)) (.comp (.bang hX) (.comp (.id hX) hp2TopWf)))
        hZp hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])
        (by simp [RawMor.isPure, RawOb.isPure, hXp])
        (by simp [RawProof.isPure, RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])
      have hσ2 := (RawPureRel.fib2_with (.bang hZ) (.bang hX) (.comp hzR.wf_left hp1TopWf) (.comp (.id hX) hp2TopWf)
        (.term (.comp (.bang hZ) (.comp hzR.wf_left hp1TopWf)) (.comp (.bang hX) (.comp (.id hX) hp2TopWf)))
        hZp hXp (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])
        (by simp [RawMor.isPure, RawOb.isPure, hXp])
        (by simp [RawProof.isPure, RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left])).trans
        (RawPureRel.leftId hp2TopWf hp2TopP)
      exact RawPureRel.pairUnique
        (RawPureRel.pair_wf (.comp hzR.wf_left hp1TopWf) hp2TopWf) hσWf
        (RawPureRel.pair_isPure (by simp [topX, RawOb.isPure, RawMor.isPure, hXp]) hZp hXp
          (by simp [topX, RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left]) hp2TopP)
        hσP (hp1.trans hσ1.sym) (hp2.trans hσ2.sym)
    have hBeta := RawPureRel.betaExp hf (.comp hzR.wf_left hp1TopWf) hp2TopWf hfp
      (by simp [RawMor.isPure, RawOb.isPure, hXp, hZp, hzR.isPure_left]) hp2TopP
    have hEval2 : RawPureRel topX Y (.comp topX prodExpX Y (.eval X Y) fib2) f' :=
      (RawPureRel.comp_r hEvalWf hEvalP hfib2Eq).trans (hBeta.trans (RawPureRel.comp_r hf hfp hPairSig))
    have hG2Eq : RawPureRel .top (.exp Y X) g2 (.curry X Y .top f') :=
      ⟨.curryUnique X Y .top f' g2 q2 hEval2.choose,
       .curryUnique hX hY .top hf'Wf hg2Wf hq2Wf hEval2.choose_spec.1,
       by simp [RawOb.isPure, RawProof.isPure, hXp, hYp, hf'P, hg2P, hq2P, hEval2.choose_spec.2]⟩
    exact hG1Eq.trans hG2Eq.sym
  intro z₁ z₂ hz
  have hz1 := glueOb_refl_left hz
  have hz2 := glueOb_refl_right hz
  have hz1R := glueOb_pureRel Z hz1
  have hz2R := glueOb_pureRel Z hz2
  have hG1 := hsg z₁ z₁ hz1
  have hC2 := hCurryMor z₂ z₂ hz2
  have hGamma : RawPureRel .top (.exp Y X) (glueSyn (.exp Y X) (glueMor g Z (.exp Y X) z₁))
      (glueSyn (.exp Y X) (glueMor (.curry X Y Z f) Z (.exp Y X) z₂)) :=
    hG1.2.1.trans ((hSynEq z₁ hz1).trans ((RawPureRel.comp_r hCurryWf hCurryP (glueOb_pureRel Z hz)).trans hC2.2.1.sym))
  have h1Exp := hG1.1
  have h2Exp := hC2.1
  rw [glueOb_exp] at h1Exp h2Exp ⊢
  refine ⟨hGamma, fun a₁ a₂ ha => ?_⟩
  have ha1 := glueOb_refl_left ha
  have ha2 := glueOb_refl_right ha
  have ha1R := glueOb_pureRel X ha1
  have ha2R := glueOb_pureRel X ha2
  have p1 := h1Exp.2 a₁ a₂ ha
  have p2 := h2Exp.2 a₁ a₂ ha
  have u1Pair := RawPureRel.pair1 hz1R.wf_left ha1R.wf_left hz1R.isPure_left ha1R.isPure_left
  have u2Pair := RawPureRel.pair2 hz1R.wf_left ha1R.wf_left hz1R.isPure_left ha1R.isPure_left
  have v1Pair := RawPureRel.pair1 hz2R.wf_left ha2R.wf_left hz2R.isPure_left ha2R.isPure_left
  have v2Pair := RawPureRel.pair2 hz2R.wf_left ha2R.wf_left hz2R.isPure_left ha2R.isPure_left
  have huv : glueOb (rawProd Z X)
      (rawPair .top Z X (glueSyn Z z₁) (glueSyn X a₁), z₁, a₁)
      (rawPair .top Z X (glueSyn Z z₂) (glueSyn X a₂), z₂, a₂) := by
    rw [glueOb_fib]
    exact ⟨RawPureRel.pairCong (glueOb_pureRel Z hz) (glueOb_pureRel X ha),
      u1Pair, u2Pair, v1Pair, v2Pair, hz, ha,
      (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  have hP := hsp _ _ huv
  cases hGVal : glueMor g Z (.exp Y X) z₁ with
  | mk γ₁ fn₁ =>
    rw [hGVal] at p1
    have hLhsEq : glueMor (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
        (rawProd Z X) Y (rawPair .top Z X (glueSyn Z z₁) (glueSyn X a₁), z₁, a₁) = fn₁ a₁ := by
      rw [glueMor_comp, glueMor_fib, glueMor_comp, glueMor_pi1, glueMor_pi2, hGVal]
      dsimp only [rawProd]
      rw [glueMor_eval_fib]
    rw [hLhsEq] at hP
    rw [glueMor_curry] at p2 ⊢
    exact ⟨p1.1, p2.2.1, hP, p1.2.2.2.1, p2.2.2.2.2⟩

private theorem glueSound_recZ {X : RawOb} (z s : RawMor) (hsz : GlueSoundMor z .top X) :
    GlueSoundProof .top X (.comp .top .nat X (.natRec X z s) .zero) z := by
  intro () () h
  simpa [glueMor_comp, glueMor_zero, glueMor_natRec] using (hsz () () h).1

private theorem glueSound_recS {X : RawOb} (z s : RawMor)
    (hsz : GlueSoundMor z .top X) (hss : GlueSoundMor s X X) :
    GlueSoundProof .nat X (.comp .nat .nat X (.natRec X z s) .suc) (.comp .nat X X s (.natRec X z s)) := by
  intro m n h
  have hEq : m = n := (glueOb_nat m n).mp h
  subst hEq
  rw [glueMor_comp, glueMor_comp, glueMor_suc, glueMor_natRec, glueMor_natRec]
  have hSelf : ∀ k : Nat, glueOb X (Nat.rec (glueMor z .top X ()) (fun _ acc => glueMor s X X acc) k)
      (Nat.rec (glueMor z .top X ()) (fun _ acc => glueMor s X X acc) k) := by
    intro k
    induction k with
    | zero => exact (hsz () () ((glueOb_top () ()).mpr trivial)).1
    | succ k' ih => exact (hss _ _ ih).1
  exact (hss _ _ (hSelf m)).1

private theorem glueSound_recUnique {X : RawOb} {z s f : RawMor}
    (hss : GlueSoundMor s X X)
    (hspz : GlueSoundProof .top X (.comp .top .nat X f .zero) z)
    (hsps : GlueSoundProof .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f)) :
    GlueSoundProof .nat X f (.natRec X z s) := by
  intro m n h
  have hEq : m = n := (glueOb_nat m n).mp h
  subst hEq
  clear h
  rw [glueMor_natRec]
  induction m with
  | zero =>
    simpa [glueMor_comp, glueMor_zero] using hspz () () ((glueOb_top () ()).mpr trivial)
  | succ k ih =>
    have hs1 := hsps k k ((glueOb_nat k k).mpr rfl)
    rw [glueMor_comp, glueMor_comp, glueMor_suc] at hs1
    exact glueOb_trans X hs1 (hss _ _ ih).1

private theorem glueSound_chiComm {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (hf : WfMor f X Y)
    (hMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (hfp : f.isPure = true) (hmp : mono.isPure = true)
    (hsf : GlueSoundMor f X Y) :
    GlueSoundProof X .omega (.comp X Y .omega (.chi X Y f mono) f) (.comp X .top .omega .true (.bang X)) := by
  intro x₁ _ h
  have hx1 := glueOb_refl_left h
  have hx1R := glueOb_pureRel X hx1
  have ⟨hX, hY⟩ := wfMor_endpoints_isPure hf hfp
  have hChiWf : WfMor (.chi X Y f mono) Y .omega := .chi hf hMono
  have hChiP : (RawMor.chi X Y f mono).isPure = true := by simp [RawMor.isPure, hX, hY, hfp, hmp]
  have hFx := hsf x₁ x₁ hx1
  have hSyn : RawPureRel .top .omega (.comp .top Y .omega (.chi X Y f mono) (glueSyn Y (glueMor f X Y x₁))) .true := by
    have ha := RawPureRel.comp_r hChiWf hChiP hFx.2.1
    have hb := RawPureRel.ass_sym hChiWf hf hx1R.wf_left hChiP hfp hx1R.isPure_left
    have hc := RawPureRel.comp_l (RawPureRel.chiComm hf hMono hfp hmp) hx1R.wf_left hx1R.isPure_left
    have hd := RawPureRel.ass .true (.bang (Protop.Eff.wfOb_of_wfMor hf).1) hx1R.wf_left rfl hX hx1R.isPure_left
    have he := RawPureRel.comp_r .true rfl
      (RawPureRel.term (.comp (.bang (Protop.Eff.wfOb_of_wfMor hf).1) hx1R.wf_left) (.id .top)
        (by simp [RawOb.isPure, RawMor.isPure, hX, hx1R.isPure_left]) rfl)
    exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans (RawPureRel.rightId .true rfl)))))
  rw [glueMor_comp, glueMor_chi, glueMor_comp, glueMor_bang, glueMor_true, glueOb_omega]
  refine ⟨hSyn, ⟨fun _ => trivial, fun _ => ⟨x₁, hx1, hFx.1⟩⟩, fun _ => hSyn⟩

private theorem glueSound_omegaFactor {X Y : RawOb} {f : RawMor} {mono : RawProof} :
    GlueSoundProof (.fib Y .top .omega (.chi X Y f mono) .true) Y
      (.comp (.fib Y .top .omega (.chi X Y f mono) .true) X Y f (.omega X Y f mono))
      (.pi1 Y .top .omega (.chi X Y f mono) .true) := by
  rintro ⟨γ₁, y₁, ⟨⟩⟩ ⟨γ₂, y₂, ⟨⟩⟩ h
  have h1 := glueOb_refl_left h
  rw [glueOb_fib] at h h1
  have hEx : ∃ x : GlueCarrier X, glueOb X x x ∧ glueOb Y (glueMor f X Y x) y₁ := by
    have hOm := h1.2.2.2.2.2.2.2.1
    rw [glueMor_chi, glueMor_true, glueOb_omega] at hOm
    exact hOm.2.1.mpr trivial
  have hSpec := Classical.epsilon_spec hEx
  rw [glueMor_comp, glueMor_omega, glueMor_pi1]
  exact glueOb_trans Y hSpec.2 h.2.2.2.2.2.1

private theorem glueSound_chiUnique {Y : RawOb} {f g u v : RawMor} {p₁ p₂ : RawProof}
    (hf : WfMor f Y .omega) (hg : WfMor g Y .omega)
    (hu : WfMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true))
    (hv : WfMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true))
    (hp₁ : WfProof p₁ (.fib Y .top .omega f .true) Y
      (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y (.pi1 Y .top .omega g .true) u)
      (.pi1 Y .top .omega f .true))
    (hp₂ : WfProof p₂ (.fib Y .top .omega g .true) Y
      (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y (.pi1 Y .top .omega f .true) v)
      (.pi1 Y .top .omega g .true))
    (hfp : f.isPure = true) (hgp : g.isPure = true)
    (hup : u.isPure = true) (hvp : v.isPure = true)
    (hp₁p : p₁.isPure = true) (hp₂p : p₂.isPure = true)
    (hsf : GlueSoundMor f Y .omega) (hsg : GlueSoundMor g Y .omega)
    (hsu : GlueSoundMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true))
    (hsv : GlueSoundMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true))
    (hsp₁ : GlueSoundProof (.fib Y .top .omega f .true) Y
      (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y (.pi1 Y .top .omega g .true) u)
      (.pi1 Y .top .omega f .true))
    (hsp₂ : GlueSoundProof (.fib Y .top .omega g .true) Y
      (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y (.pi1 Y .top .omega f .true) v)
      (.pi1 Y .top .omega g .true)) :
    GlueSoundProof Y .omega f g := by
  have hY := (wfMor_endpoints_isPure hf hfp).1
  have hFG : RawPureRel Y .omega f g :=
    RawPureRel.chiUnique hf hg hu hv hfp hgp hup hvp ⟨p₁, hp₁, hp₁p⟩ ⟨p₂, hp₂, hp₂p⟩
  intro y₁ y₂ hy
  have hy1 := glueOb_refl_left hy
  have hy2 := glueOb_refl_right hy
  have hy1R := glueOb_pureRel Y hy1
  have hF1 := hsf y₁ y₁ hy1
  have hG2 := hsg y₂ y₂ hy2
  cases hFVal : glueMor f Y .omega y₁ with
  | mk γf P =>
    cases hGVal : glueMor g Y .omega y₂ with
    | mk γg Q =>
      rw [hFVal] at hF1
      rw [hGVal] at hG2
      have hSynRel : RawPureRel .top .omega γf γg :=
        hF1.2.1.trans ((RawPureRel.comp_l hFG hy1R.wf_left hy1R.isPure_left).trans
          ((RawPureRel.comp_r hg hgp (glueOb_pureRel Y hy)).trans hG2.2.1.sym))
      have hFTrue : P → RawPureRel .top .omega γf .true :=
        ((glueOb_omega _ _ _ _).mp hF1.1).2.2
      have hGTrue : Q → RawPureRel .top .omega γg .true :=
        ((glueOb_omega _ _ _ _).mp hG2.1).2.2
      have fwd : P → Q := fun hp => by
        have hEqTop : RawPureRel .top .omega (.comp .top Y .omega f (glueSyn Y y₁)) (.comp .top .top .omega .true (.id .top)) :=
          hF1.2.1.sym.trans ((hFTrue hp).trans (RawPureRel.rightId .true rfl).sym)
        let γa : RawMor := .fib Y .top .omega .top f .true (glueSyn Y y₁) (.id .top) hEqTop.choose
        let a : GlueCarrier (.fib Y .top .omega f .true) := (γa, y₁, ())
        have haa : glueOb (.fib Y .top .omega f .true) a a := by
          have hp1 := RawPureRel.fib1_with hf .true hy1R.wf_left (.id .top) hEqTop.choose_spec.1
            hfp rfl hy1R.isPure_left rfl hEqTop.choose_spec.2
          have hp2 := RawPureRel.fib2_with hf .true hy1R.wf_left (.id .top) hEqTop.choose_spec.1
            hfp rfl hy1R.isPure_left rfl hEqTop.choose_spec.2
          have hγaWf : WfMor γa .top (.fib Y .top .omega f .true) :=
            .fib hf .true hy1R.wf_left (.id .top) hEqTop.choose_spec.1
          have hγaP : γa.isPure = true := by
            simp [γa, RawOb.isPure, RawMor.isPure, hY, hfp, hy1R.isPure_left, hEqTop.choose_spec.2]
          have hOm : glueOb .omega (γf, P) (.true, True) := by
            rw [glueOb_omega]
            exact ⟨hFTrue hp, ⟨fun _ => trivial, fun _ => hp⟩, hFTrue⟩
          rw [glueOb_fib]
          exact ⟨RawPureRel.refl hγaWf hγaP, hp1, hp2, hp1, hp2, hy1, (glueOb_top _ _).mpr trivial,
            by simpa [hFVal, glueMor_true] using hOm, by simpa [hFVal, glueMor_true] using hOm⟩
        have hu1 := (hsu a a haa).1
        have hp1 := hsp₁ a a haa
        cases hua : glueMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) a with
        | mk γu pu =>
          cases pu with
          | mk y₁' uUnit =>
            cases uUnit
            rw [hua, glueOb_fib] at hu1
            rw [glueMor_comp, hua, glueMor_pi1, glueMor_pi1] at hp1
            have hOmG : glueOb .omega (glueMor g Y .omega y₁') (.true, True) := by
              simpa [glueMor_true] using hu1.2.2.2.2.2.2.2.1
            have hQ1' : (glueMor g Y .omega y₁').2 := ((glueOb_omega _ _ _ _).mp hOmG).2.1.mpr trivial
            have hy12 := (hsg y₁' y₂ (glueOb_trans Y hp1 hy)).1
            cases hG1' : glueMor g Y .omega y₁' with
            | mk γg1' Q1' =>
              rw [hG1', hGVal, glueOb_omega] at hy12
              rw [hG1'] at hQ1'
              exact hy12.2.1.mp hQ1'
      have bwd : Q → P := fun hq => by
        have hy2R := glueOb_pureRel Y hy2
        have hEqTop : RawPureRel .top .omega (.comp .top Y .omega g (glueSyn Y y₂)) (.comp .top .top .omega .true (.id .top)) :=
          hG2.2.1.sym.trans ((hGTrue hq).trans (RawPureRel.rightId .true rfl).sym)
        let γb : RawMor := .fib Y .top .omega .top g .true (glueSyn Y y₂) (.id .top) hEqTop.choose
        let b : GlueCarrier (.fib Y .top .omega g .true) := (γb, y₂, ())
        have hbb : glueOb (.fib Y .top .omega g .true) b b := by
          have hp1 := RawPureRel.fib1_with hg .true hy2R.wf_left (.id .top) hEqTop.choose_spec.1
            hgp rfl hy2R.isPure_left rfl hEqTop.choose_spec.2
          have hp2 := RawPureRel.fib2_with hg .true hy2R.wf_left (.id .top) hEqTop.choose_spec.1
            hgp rfl hy2R.isPure_left rfl hEqTop.choose_spec.2
          have hγbWf : WfMor γb .top (.fib Y .top .omega g .true) :=
            .fib hg .true hy2R.wf_left (.id .top) hEqTop.choose_spec.1
          have hγbP : γb.isPure = true := by
            simp [γb, RawOb.isPure, RawMor.isPure, hY, hgp, hy2R.isPure_left, hEqTop.choose_spec.2]
          have hOm : glueOb .omega (γg, Q) (.true, True) := by
            rw [glueOb_omega]
            exact ⟨hGTrue hq, ⟨fun _ => trivial, fun _ => hq⟩, hGTrue⟩
          rw [glueOb_fib]
          exact ⟨RawPureRel.refl hγbWf hγbP, hp1, hp2, hp1, hp2, hy2, (glueOb_top _ _).mpr trivial,
            by simpa [hGVal, glueMor_true] using hOm, by simpa [hGVal, glueMor_true] using hOm⟩
        have hv1 := (hsv b b hbb).1
        have hp2 := hsp₂ b b hbb
        cases hvb : glueMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) b with
        | mk γv pv =>
          cases pv with
          | mk y₂' vUnit =>
            cases vUnit
            rw [hvb, glueOb_fib] at hv1
            rw [glueMor_comp, hvb, glueMor_pi1, glueMor_pi1] at hp2
            have hOmF : glueOb .omega (glueMor f Y .omega y₂') (.true, True) := by
              simpa [glueMor_true] using hv1.2.2.2.2.2.2.2.1
            have hP2' : (glueMor f Y .omega y₂').2 := ((glueOb_omega _ _ _ _).mp hOmF).2.1.mpr trivial
            have hy21 := (hsf y₂' y₁ (glueOb_trans Y hp2 (glueOb_sym Y hy))).1
            cases hF2' : glueMor f Y .omega y₂' with
            | mk γf2' P2' =>
              rw [hF2', hFVal, glueOb_omega] at hy21
              rw [hF2'] at hP2'
              exact hy21.2.1.mp hP2'
      rw [glueOb_omega]
      exact ⟨hSynRel, ⟨fwd, bwd⟩, hFTrue⟩

private theorem glueSound_imIntro {E B : RawOb} {p : RawMor}
    (hp : WfMor p E B) (hpp : p.isPure = true) (hsp : GlueSoundMor p E B) :
    GlueSoundProof E .omega (.comp E B .omega (.im E B p) p) (.comp E .top .omega .true (.bang E)) := by
  intro e₁ _ h
  have he1 := glueOb_refl_left h
  have he1R := glueOb_pureRel E he1
  have ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  have hImWf : WfMor (.im E B p) B .omega := .im hp
  have hImP : (RawMor.im E B p).isPure = true := by simp [RawMor.isPure, hE, hB, hpp]
  have hPe := hsp e₁ e₁ he1
  have hSyn : RawPureRel .top .omega (.comp .top B .omega (.im E B p) (glueSyn B (glueMor p E B e₁))) .true := by
    have ha := RawPureRel.comp_r hImWf hImP hPe.2.1
    have hb := RawPureRel.ass_sym hImWf hp he1R.wf_left hImP hpp he1R.isPure_left
    have hc := RawPureRel.comp_l (RawPureRel.imIntro hp hpp) he1R.wf_left he1R.isPure_left
    have hd := RawPureRel.ass .true (.bang (Protop.Eff.wfOb_of_wfMor hp).1) he1R.wf_left rfl hE he1R.isPure_left
    have he := RawPureRel.comp_r .true rfl
      (RawPureRel.term (.comp (.bang (Protop.Eff.wfOb_of_wfMor hp).1) he1R.wf_left) (.id .top)
        (by simp [RawOb.isPure, RawMor.isPure, hE, he1R.isPure_left]) rfl)
    exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans (RawPureRel.rightId .true rfl)))))
  rw [glueMor_comp, glueMor_im, glueMor_comp, glueMor_bang, glueMor_true, glueOb_omega]
  refine ⟨hSyn, ⟨fun _ => trivial, fun _ => ⟨e₁, he1, hPe.1⟩⟩, fun _ => hSyn⟩

private theorem glueSound_imElim {E B : RawOb} {p ψ : RawMor}
    (hp : WfMor p E B) (hψ : WfMor ψ B .omega)
    (hpp : p.isPure = true) (hψp : ψ.isPure = true)
    (hh : RawPureRel E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E)))
    (hsp : GlueSoundMor p E B) (hsψ : GlueSoundMor ψ B .omega)
    (hsh : GlueSoundProof E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E))) :
    GlueSoundProof (rawImComp E B p) .omega
      (.comp (rawImComp E B p) B .omega ψ (.pi1 B .top .omega (.im E B p) .true))
      (.comp (rawImComp E B p) .top .omega .true (.bang (rawImComp E B p))) := by
  rintro ⟨γ₁, b₁, ⟨⟩⟩ _ h
  have h1 := glueOb_refl_left h
  have hw := imWitness_spec h1
  let e := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) b₁)
  have heR := glueOb_pureRel E hw.1
  have hb1 := (glueOb_fib B .top .omega _ _ _ _ _ _ _ _).mp h1
  have hb1Self := hb1.2.2.2.2.2.1
  have hPsiB1 := hsψ b₁ b₁ hb1Self
  have hPsiPe := (hsψ _ _ hw.2).1
  have hHe := hsh _ _ hw.1
  rw [glueMor_comp, glueMor_comp, glueMor_bang, glueMor_true] at hHe
  rw [glueMor_comp, glueMor_pi1, glueMor_comp, glueMor_bang, glueMor_true]
  have hEquiv : (glueMor ψ B .omega b₁).2 ↔ True := by
    have hA : (glueMor ψ B .omega (glueMor p E B e)).2 ↔ (glueMor ψ B .omega b₁).2 := by
      cases h1' : glueMor ψ B .omega (glueMor p E B e)
      cases h2' : glueMor ψ B .omega b₁
      rw [h1', h2', glueOb_omega] at hPsiPe
      exact hPsiPe.2.1
    have hB : (glueMor ψ B .omega (glueMor p E B e)).2 ↔ True := by
      cases h1' : glueMor ψ B .omega (glueMor p E B e)
      rw [h1', glueOb_omega] at hHe
      exact hHe.2.1
    exact hA.symm.trans hB
  have hE := (wfMor_endpoints_isPure hp hpp).1
  have hSyn : RawPureRel .top .omega (glueSyn .omega (glueMor ψ B .omega b₁)) .true := by
    have hPeSyn : RawPureRel .top B (.comp .top E B p (glueSyn E e)) (glueSyn B b₁) :=
      (glueSoundMor_syn_left hsp hw.1).sym.trans (glueOb_pureRel B hw.2)
    have ha := hPsiB1.2.1
    have hb := RawPureRel.comp_r hψ hψp hPeSyn.sym
    have hc := RawPureRel.ass_sym hψ hp heR.wf_left hψp hpp heR.isPure_left
    have hd := RawPureRel.comp_l hh heR.wf_left heR.isPure_left
    have he := RawPureRel.ass .true (.bang (Protop.Eff.wfOb_of_wfMor hp).1) heR.wf_left rfl hE heR.isPure_left
    have hf := RawPureRel.comp_r .true rfl
      (RawPureRel.term (.comp (.bang (Protop.Eff.wfOb_of_wfMor hp).1) heR.wf_left) (.id .top)
        (by simp [RawOb.isPure, RawMor.isPure, hE, heR.isPure_left]) rfl)
    exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans (hf.trans (RawPureRel.rightId .true rfl))))))
  cases hPsiVal : glueMor ψ B .omega b₁ with
  | mk γψ P =>
    rw [hPsiVal] at hEquiv hSyn
    rw [glueOb_omega]
    exact ⟨hSyn, hEquiv, fun _ => hSyn⟩

private theorem glueSound_imElimParam {P E B : RawOb} {p ρ : RawMor}
    (hP : WfOb P) (hp : WfMor p E B) (hρ : WfMor ρ (rawProd P (rawImComp E B p)) .omega)
    (hPp : P.isPure = true) (hpp : p.isPure = true) (hρp : ρ.isPure = true)
    (hh : RawPureRel (rawProd P E) .omega
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
      (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))))
    (hsp : GlueSoundMor p E B) (hsρ : GlueSoundMor ρ (rawProd P (rawImComp E B p)) .omega)
    (hsh : GlueSoundProof (rawProd P E) .omega
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
      (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E)))) :
    GlueSoundProof (rawProd P (rawImComp E B p)) .omega
      ρ
      (.comp (rawProd P (rawImComp E B p)) .top .omega .true (.bang (rawProd P (rawImComp E B p)))) := by
  rintro ⟨γ₁, xP₁, ⟨γI₁, b₁, ⟨⟩⟩⟩ _ h
  have ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  have ⟨hEb, _⟩ := Protop.Eff.wfOb_of_wfMor hp
  have h1 := glueOb_refl_left h
  have h1Fib := h1
  rw [glueOb_fib] at h1Fib
  rcases h1Fib with ⟨hγ1R, hγ1_1, hγ1_2, _, _, hxP, hI, _, _⟩
  have hw := imWitness_spec hI
  let e := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) b₁)
  have hxR := glueOb_pureRel P hxP
  have heR := glueOb_pureRel E hw.1
  let pairPE : GlueCarrier (rawProd P E) := (rawPair .top P E (glueSyn P xP₁) (glueSyn E e), xP₁, e)
  have hPairPE : glueOb (rawProd P E) pairPE pairPE := by
    have hp1 := RawPureRel.pair1 hxR.wf_left heR.wf_left hxR.isPure_left heR.isPure_left
    have hp2 := RawPureRel.pair2 hxR.wf_left heR.wf_left hxR.isPure_left heR.isPure_left
    rw [glueOb_fib]
    exact ⟨RawPureRel.refl (RawPureRel.pair_wf hxR.wf_left heR.wf_left)
        (RawPureRel.pair_isPure rfl hPp hE hxR.isPure_left heR.isPure_left),
      hp1, hp2, hp1, hp2, hxP, hw.1, (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  have hpe : RawPureRel .top B (.comp .top E B p (glueSyn E e)) (glueSyn B b₁) :=
    (glueSoundMor_syn_left hsp hw.1).sym.trans (glueOb_pureRel B hw.2)
  have hIR := glueOb_pureRel (rawImComp E B p) hI
  rw [glueOb_fib] at hI
  have hI1 := hI.2.1
  have hLiftPi1 : RawPureRel .top B
      (.comp .top (rawImComp E B p) B (.pi1 B .top .omega (.im E B p) .true)
        (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)))
      (.comp .top (rawImComp E B p) B (.pi1 B .top .omega (.im E B p) .true) γI₁) := by
    have ha := RawPureRel.ass_sym (.pi1 (.im hp) .true) (RawPureRel.imLift_wf hp) heR.wf_left
      (by simp [RawOb.isPure, RawMor.isPure, hE, hB, hpp]) (RawPureRel.imLift_isPure hE hB hpp) heR.isPure_left
    have hb := RawPureRel.comp_l (RawPureRel.fib1_with (.im hp) .true hp (.bang hEb) (.imIntro hp)
      (by simp [RawMor.isPure, hE, hB, hpp]) rfl hpp hE (by simp [RawProof.isPure, hE, hB, hpp]))
      heR.wf_left heR.isPure_left
    exact ha.trans (hb.trans (hpe.trans hI1.sym))
  have hLiftPi2 : RawPureRel .top .top
      (.comp .top (rawImComp E B p) .top (.pi2 B .top .omega (.im E B p) .true)
        (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)))
      (.comp .top (rawImComp E B p) .top (.pi2 B .top .omega (.im E B p) .true) γI₁) :=
    RawPureRel.term
      (.comp (.pi2 (.im hp) .true) (.comp (RawPureRel.imLift_wf hp) heR.wf_left))
      (.comp (.pi2 (.im hp) .true) hIR.wf_left)
      (by simp [e, RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left])
      (by simp [RawOb.isPure, RawMor.isPure, hE, hB, hpp, hIR.isPure_left])
  have hLiftEq := RawPureRel.fibUnique (.im hp) .true
    (.comp (RawPureRel.imLift_wf hp) heR.wf_left) hIR.wf_left
    (by simp [RawMor.isPure, hE, hB, hpp]) rfl
    (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left]) hIR.isPure_left
    hLiftPi1 hLiftPi2
  have hImCompP := RawPureRel.imComp_isPure hE hB hpp
  have hPairDomEq : RawPureRel .top (rawProd P (rawImComp E B p))
      (rawPair .top P (rawImComp E B p) (glueSyn P xP₁)
        (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)))
      γ₁ := by
    have hp1 := RawPureRel.pair1 hxR.wf_left (.comp (RawPureRel.imLift_wf hp) heR.wf_left)
      hxR.isPure_left (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left])
    have hp2 := RawPureRel.pair2 hxR.wf_left (.comp (RawPureRel.imLift_wf hp) heR.wf_left)
      hxR.isPure_left (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left])
    exact RawPureRel.pairUnique
      (RawPureRel.pair_wf hxR.wf_left (.comp (RawPureRel.imLift_wf hp) heR.wf_left)) hγ1R.wf_left
      (RawPureRel.pair_isPure rfl hPp hImCompP hxR.isPure_left
        (by simp [e, RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left]))
      hγ1R.isPure_left
      (hp1.trans hγ1_1.sym) (hp2.trans (hLiftEq.trans hγ1_2.sym))
  have hMapR : RawPureRel .top (rawProd P (rawImComp E B p))
      (.comp .top (rawProd P E) (rawProd P (rawImComp E B p)) (rawImParamMap P E B p) pairPE.1)
      γ₁ :=
    (RawPureRel.imParamMap_pair hP hp hxR.wf_left heR.wf_left hPp hpp hxR.isPure_left heR.isPure_left).trans hPairDomEq
  have hImCompWf := RawPureRel.imComp_wf hp
  have hMapGl : glueOb (rawProd P (rawImComp E B p))
      (glueMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) pairPE)
      (γ₁, xP₁, (γI₁, b₁, ())) := by
    have hGm : glueMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) pairPE =
        (.comp .top (rawProd P E) (rawProd P (rawImComp E B p)) (rawImParamMap P E B p) pairPE.1,
         xP₁, (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e), glueMor p E B e, ())) := by
      dsimp only [pairPE, rawImParamMap, rawProd, rawImComp, rawImLift]
      rw [glueMor_fib, glueMor_comp, glueMor_id, glueMor_pi1, glueMor_comp, glueMor_pi2, glueMor_fib, glueMor_bang]
    rw [hGm, glueOb_fib]
    have hLiftI : glueOb (rawImComp E B p)
        (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e), glueMor p E B e, ())
        (γI₁, b₁, ()) := by
      have hp1 := RawPureRel.ass_sym (.pi1 (.im hp) .true) (RawPureRel.imLift_wf hp) heR.wf_left
        (by simp [RawOb.isPure, RawMor.isPure, hE, hB, hpp]) (RawPureRel.imLift_isPure hE hB hpp) heR.isPure_left
        |>.trans (RawPureRel.comp_l (RawPureRel.fib1_with (.im hp) .true hp (.bang hEb) (.imIntro hp)
          (by simp [RawMor.isPure, hE, hB, hpp]) rfl hpp hE (by simp [RawProof.isPure, hE, hB, hpp]))
          heR.wf_left heR.isPure_left)
        |>.trans (glueSoundMor_syn_left hsp hw.1).sym
      have hp2 := RawPureRel.term
        (.comp (.pi2 (.im hp) .true) (.comp (RawPureRel.imLift_wf hp) heR.wf_left)) (.id .top)
        (by simp [RawOb.isPure, RawMor.isPure, RawProof.isPure, hE, hB, hpp, heR.isPure_left]) rfl
      have hOm : glueOb .omega (glueMor (.im E B p) B .omega (glueMor p E B e)) (glueMor .true .top .omega ()) := by
        rw [glueMor_true]
        simpa [glueMor_comp, glueMor_bang, glueMor_true] using
          (glueSound_imIntro hp hpp hsp) e e hw.1
      rw [glueOb_fib]
      exact ⟨hLiftEq, hp1, hp2, hI1, hI.2.2.1, hw.2, (glueOb_top _ _).mpr trivial, hOm, hI.2.2.2.2.2.2.2.1⟩
    have hm1 := RawPureRel.comp_r (.pi1 (.bang hP) (.bang hImCompWf))
      (by simp [RawOb.isPure, RawMor.isPure, hPp, hE, hB, hpp]) hMapR |>.trans hγ1_1
    have hm2 : RawPureRel .top (rawImComp E B p)
        (.comp .top (rawProd P (rawImComp E B p)) (rawImComp E B p) (.pi2 P (rawImComp E B p) .top (.bang P) (.bang (rawImComp E B p)))
          (.comp .top (rawProd P E) (rawProd P (rawImComp E B p)) (rawImParamMap P E B p) pairPE.1))
        (.comp .top E (rawImComp E B p) (rawImLift E B p) (glueSyn E e)) :=
      (RawPureRel.comp_r (.pi2 (.bang hP) (.bang hImCompWf))
        (by simp [RawOb.isPure, RawMor.isPure, hPp, hE, hB, hpp]) hMapR |>.trans hγ1_2).trans hLiftEq.sym
    exact ⟨hMapR, hm1, hm2, hγ1_1, hγ1_2, hxP, hLiftI,
      (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  have hRho := (hsρ _ _ hMapGl).1
  have hH := hsh _ _ hPairPE
  rw [glueMor_comp, glueMor_comp, glueMor_bang, glueMor_true] at hH
  have hRho1 := hsρ _ _ h1
  have hPairSyn := hRho1.2.1.trans (RawPureRel.comp_r hρ hρp hMapR.sym)
  have hFullSyn : RawPureRel .top .omega (glueSyn .omega (glueMor ρ (rawProd P (rawImComp E B p)) .omega (γ₁, xP₁, (γI₁, b₁, ())))) .true := by
    have hPeWf : WfMor pairPE.1 .top (rawProd P E) := RawPureRel.pair_wf hxR.wf_left heR.wf_left
    have hPeP : pairPE.1.isPure = true := RawPureRel.pair_isPure rfl hPp hE hxR.isPure_left heR.isPure_left
    have ha := hPairSyn
    have hb := RawPureRel.ass_sym hρ (RawPureRel.imParamMap_wf hP hp) hPeWf hρp (RawPureRel.imParamMap_isPure hPp hE hB hpp) hPeP
    have hc := RawPureRel.comp_l hh hPeWf hPeP
    have hd := RawPureRel.ass .true (.bang (RawPureRel.prod_wf hP hEb)) hPeWf rfl
      (RawPureRel.prod_isPure hPp hE) hPeP
    have he := RawPureRel.comp_r .true rfl
      (RawPureRel.term (.comp (.bang (RawPureRel.prod_wf hP hEb)) hPeWf) (.id .top)
        (by simp [RawOb.isPure, RawMor.isPure, hPp, hE, hPeP]) rfl)
    exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans (RawPureRel.rightId .true rfl)))))
  rw [glueMor_comp, glueMor_bang, glueMor_true]
  cases hR1 : glueMor ρ (rawProd P (rawImComp E B p)) .omega (γ₁, xP₁, (γI₁, b₁, ())) with
  | mk γρ R1 =>
    cases hR0 : glueMor ρ (rawProd P (rawImComp E B p)) .omega (glueMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) pairPE) with
    | mk γ0 R0 =>
      rw [hR0, hR1, glueOb_omega] at hRho
      rw [hR0, glueOb_omega] at hH
      rw [hR1] at hFullSyn
      rw [glueOb_omega]
      exact ⟨hFullSyn, hRho.2.1.symm.trans hH.2.1, fun _ => hFullSyn⟩

private theorem glueSound_imDescParamBeta {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hp : WfMor p E B) (hPp : P.isPure = true) (hpp : p.isPure = true)
    (hsp : GlueSoundMor p E B) (hsf : GlueSoundMor f (rawProd P E) Z)
    (hsResp : GlueSoundProof (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p)))) :
    GlueSoundProof (rawProd P E) Z
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
      f := by
  rintro ⟨γ₁, xP₁, e₁⟩ ⟨γ₂, xP₂, e₂⟩ h
  have ⟨hE, hB⟩ := wfMor_endpoints_isPure hp hpp
  have h1 := glueOb_refl_left h
  have h2 := glueOb_refl_right h
  rw [glueOb_fib] at h h1 h2
  have hxP := h.2.2.2.2.2.1
  have he := h.2.2.2.2.2.2.1
  have hx1 := h1.2.2.2.2.2.1
  have he1 := h1.2.2.2.2.2.2.1
  have he2 := h2.2.2.2.2.2.2.1
  have hEx : ∃ e : GlueCarrier E, glueOb E e e ∧ glueOb B (glueMor p E B e) (glueMor p E B e₁) :=
    ⟨e₁, he1, (hsp e₁ e₁ he1).1⟩
  have hSpec := Classical.epsilon_spec hEx
  let e' := Classical.epsilon (fun e : GlueCarrier E => glueOb E e e ∧ glueOb B (glueMor p E B e) (glueMor p E B e₁))
  have hpe'2 : glueOb B (glueMor p E B e') (glueMor p E B e₂) :=
    glueOb_trans B hSpec.2 (hsp e₁ e₂ he).1
  have he'R := glueOb_pureRel E hSpec.1
  have he2R := glueOb_pureRel E he2
  have hpeSyn : RawPureRel .top B (.comp .top E B p (glueSyn E e')) (.comp .top E B p (glueSyn E e₂)) :=
    (glueSoundMor_syn_left hsp hSpec.1).sym.trans ((glueOb_pureRel B hpe'2).trans (glueSoundMor_syn_left hsp he2))
  let γk : RawMor := .fib E E B .top p p (glueSyn E e') (glueSyn E e₂) hpeSyn.choose
  let k : GlueCarrier (.fib E E B p p) := (γk, e', e₂)
  have hkk : glueOb (.fib E E B p p) k k := by
    have hp1 := RawPureRel.fib1_with hp hp he'R.wf_left he2R.wf_left hpeSyn.choose_spec.1
      hpp hpp he'R.isPure_left he2R.isPure_left hpeSyn.choose_spec.2
    have hp2 := RawPureRel.fib2_with hp hp he'R.wf_left he2R.wf_left hpeSyn.choose_spec.1
      hpp hpp he'R.isPure_left he2R.isPure_left hpeSyn.choose_spec.2
    have hγkWf : WfMor γk .top (.fib E E B p p) :=
      .fib hp hp he'R.wf_left he2R.wf_left hpeSyn.choose_spec.1
    have hγkP : γk.isPure = true := by
      simp [γk, e', RawOb.isPure, RawMor.isPure, hE, hB, hpp, he'R.isPure_left, he2R.isPure_left, hpeSyn.choose_spec.2]
    rw [glueOb_fib]
    exact ⟨RawPureRel.refl hγkWf hγkP, hp1, hp2, hp1, hp2, hSpec.1, he2, hpe'2, hpe'2⟩
  let K := RawOb.fib E E B p p
  let u₁ : GlueCarrier (rawProd P K) := (rawPair .top P K (glueSyn P xP₁) γk, xP₁, k)
  let u₂ : GlueCarrier (rawProd P K) := (rawPair .top P K (glueSyn P xP₂) γk, xP₂, k)
  have hu₁₂ : glueOb (rawProd P K) u₁ u₂ := by
    have hx₁R := glueOb_pureRel P (glueOb_refl_left hxP)
    have hx₂R := glueOb_pureRel P (glueOb_refl_right hxP)
    have hkR := glueOb_pureRel K hkk
    have hPairEq := RawPureRel.pairCong (glueOb_pureRel P hxP) (RawPureRel.refl hkR.wf_left hkR.isPure_left)
    have hp1a := RawPureRel.pair1 hx₁R.wf_left hkR.wf_left hx₁R.isPure_left hkR.isPure_left
    have hp2a := RawPureRel.pair2 hx₁R.wf_left hkR.wf_left hx₁R.isPure_left hkR.isPure_left
    have hp1b := RawPureRel.pair1 hx₂R.wf_left hkR.wf_left hx₂R.isPure_left hkR.isPure_left
    have hp2b := RawPureRel.pair2 hx₂R.wf_left hkR.wf_left hx₂R.isPure_left hkR.isPure_left
    rw [glueOb_fib]
    exact ⟨hPairEq, hp1a, hp2a, hp1b, hp2b, hxP, hkk, (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  have hResp12 := hsResp u₁ u₂ hu₁₂
  rw [glueMor_comp, glueMor_comp] at hResp12
  have hMap1 := glueOb_prod_fib_map hP hp hPp hpp true hx1 hkk
  have hMap2 := glueOb_prod_fib_map hP hp hPp hpp false (glueOb_refl_right hxP) hkk
  have hF1 := (hsf _ _ hMap1).1
  have hv2Equiv : glueOb (rawProd P E)
      (rawPair .top P E (glueSyn P xP₂) (glueSyn E e₂), xP₂, e₂)
      (γ₂, xP₂, e₂) := by
    have hx2R := glueOb_pureRel P (glueOb_refl_right hxP)
    have hp1 := RawPureRel.pair1 hx2R.wf_left he2R.wf_left hx2R.isPure_left he2R.isPure_left
    have hp2 := RawPureRel.pair2 hx2R.wf_left he2R.wf_left hx2R.isPure_left he2R.isPure_left
    have hPairR := RawPureRel.pairUnique (RawPureRel.pair_wf hx2R.wf_left he2R.wf_left) h2.1.wf_left
      (RawPureRel.pair_isPure rfl hPp hE hx2R.isPure_left he2R.isPure_left) h2.1.isPure_left
      (hp1.trans h2.2.1.sym) (hp2.trans h2.2.2.1.sym)
    rw [glueOb_fib]
    exact ⟨hPairR, hp1, hp2, h2.2.1, h2.2.2.1, glueOb_refl_right hxP, he2,
      (glueOb_top _ _).mpr trivial, (glueOb_top _ _).mpr trivial⟩
  have hF2 := (hsf _ _ (glueOb_trans (rawProd P E) hMap2 hv2Equiv)).1
  have hLhsDef :
      glueMor (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
        (rawProd P E) Z (γ₁, xP₁, e₁) =
      glueMor f (rawProd P E) Z (rawPair .top P E (glueSyn P xP₁) (glueSyn E e'), xP₁, e') := by
    rw [glueMor_comp]
    dsimp only [rawImParamMap, rawProd, rawImComp, rawImLift]
    rw [glueMor_fib, glueMor_comp, glueMor_id, glueMor_pi1, glueMor_comp, glueMor_pi2, glueMor_fib,
      glueMor_bang, glueMor_imDescParam]
  rw [hLhsDef]
  exact glueOb_trans Z (glueOb_sym Z hF1) (glueOb_trans Z hResp12 hF2)

private theorem glueSound_diagElim {Γ X : RawOb} {mono : RawProof} {t u : RawMor}
    (hsu : GlueSoundMor u Γ X)
    (hsh : GlueSoundProof Γ .omega
      (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
      (.comp Γ .top .omega .true (.bang Γ))) :
    GlueSoundProof Γ X t u := by
  intro g₁ g₂ h
  have h1 := glueOb_refl_left h
  have hOm := hsh g₁ g₁ h1
  rw [glueMor_comp, glueMor_comp, glueMor_bang, glueMor_true, rawPair, glueMor_fib,
    glueMor_chi, glueOb_omega] at hOm
  rcases hOm.2.1.mpr trivial with ⟨z, _, hDiag⟩
  rw [rawDiag, rawPair, glueMor_fib, glueMor_id, glueOb_fib] at hDiag
  have hzt := hDiag.2.2.2.2.2.1
  have hzu := hDiag.2.2.2.2.2.2.1
  exact glueOb_trans X (glueOb_sym X hzt) (glueOb_trans X hzu (hsu g₁ g₂ h).1)

-- Mutual structural theorem --------------------------------------------

mutual
  theorem wfMor_glueSound : ∀ {f : RawMor} {X Y : RawOb}, WfMor f X Y → f.isPure = true → GlueSoundMor f X Y
    | _, _, _, .id _, _ => glueSound_id _
    | _, _, _, .comp hf hg, hPure =>
      let hfP := bool_and_right (bool_and_left hPure)
      let hgP := bool_and_right hPure
      glueSound_comp hf hg hfP hgP (wfMor_glueSound hf hfP) (wfMor_glueSound hg hgP)
    | _, _, _, .bang _, _ => glueSound_bang _
    | _, _, _, .pi1 _ _, _ => glueSound_pi1 _ _ _ _ _
    | _, _, _, .pi2 _ _, _ => glueSound_pi2 _ _ _ _ _
    | _, _, _, .fib hf hg hu hv hp, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let hfP := bool_and_right h4
      let hgP := bool_and_right h3
      let huP := bool_and_right h2
      let hvP := bool_and_right h1
      let hpP := bool_and_right hPure
      glueSound_fib hf hg hu hv hp hfP hgP huP hvP hpP
        (wfMor_glueSound hu huP) (wfMor_glueSound hv hvP) (wfProof_glueSound hp hpP)
    | _, _, _, .eval hX hY, hPure =>
      glueSound_eval _ _ hX hY (bool_and_left hPure) (bool_and_right hPure)
    | _, _, _, .curry hX hY hZ hf, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let hXp := bool_and_left h2
      let hYp := bool_and_right h2
      let hZp := bool_and_right h1
      let hfp := bool_and_right hPure
      glueSound_curry hX hY hZ hf hXp hYp hZp hfp (wfMor_glueSound hf hfp)
    | _, _, _, .zero, _ => glueSound_zero
    | _, _, _, .suc, _ => glueSound_suc
    | _, _, _, .natRec hz hs, hPure =>
      let hzP := bool_and_right (bool_and_left hPure)
      let hsP := bool_and_right hPure
      glueSound_natRec hz hs hzP hsP (wfMor_glueSound hz hzP) (wfMor_glueSound hs hsP)
    | _, _, _, .true, _ => glueSound_true
    | _, _, _, .chi hf hMono, hPure =>
      let hfP := bool_and_right (bool_and_left hPure)
      let hmP := bool_and_right hPure
      glueSound_chi hf hMono hfP hmP (wfMor_glueSound hf hfP)
    | _, _, _, .omega hf hMono, hPure =>
      let hfP := bool_and_right (bool_and_left hPure)
      let hmP := bool_and_right hPure
      glueSound_omega hf hMono hfP hmP (wfMor_glueSound hf hfP) (wfProof_glueSound hMono hmP)
    | _, _, _, .im hp, hPure =>
      let hpP := bool_and_right hPure
      glueSound_im hp hpP (wfMor_glueSound hp hpP)
    | _, _, _, .imDescParam hP hZ hp hf hResp, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let h5 := bool_and_left h4
      let hPp := bool_and_left h5
      let hZp := bool_and_right h3
      let hpp := bool_and_right h2
      let hfp := bool_and_right h1
      let hRespp := bool_and_right hPure
      glueSound_imDescParam hP hZ hp hf hResp hPp hZp hpp hfp hRespp
        (wfMor_glueSound hp hpp) (wfMor_glueSound hf hfp) (wfProof_glueSound hResp hRespp)

  theorem wfProof_glueSound : ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor},
      WfProof p X Y f g → p.isPure = true → GlueSoundProof X Y f g
    | _, _, _, _, _, .refl hf, hPure =>
      let hsm := wfMor_glueSound hf (bool_and_right hPure)
      fun x₁ x₂ h => (hsm x₁ x₂ h).1
    | _, _, _, _, _, .sym hp, hPure =>
      let hsp := wfProof_glueSound hp (bool_and_right hPure)
      fun x₁ x₂ h => glueOb_sym _ (hsp x₂ x₁ (glueOb_sym _ h))
    | _, _, _, _, _, .trans hp hq, hPure =>
      let hpP := bool_and_right (bool_and_left hPure)
      let hqP := bool_and_right hPure
      let hsp := wfProof_glueSound hp hpP
      let hsq := wfProof_glueSound hq hqP
      fun x₁ x₂ h => glueOb_trans _ (hsp x₁ x₁ (glueOb_refl_left h)) (hsq x₁ x₂ h)
    | _, _, _, _, _, .cong hp hq, hPure =>
      let hpP := bool_and_right (bool_and_left hPure)
      let hqP := bool_and_right hPure
      let hsp := wfProof_glueSound hp hpP
      let hsq := wfProof_glueSound hq hqP
      fun x₁ x₂ h => by
        rw [glueMor_comp, glueMor_comp]
        exact hsp _ _ (hsq x₁ x₂ h)
    | _, _, _, _, _, .ass hf hg hh, hPure =>
      let h1 := bool_and_left hPure
      let hfP := bool_and_right (bool_and_left h1)
      let hgP := bool_and_right h1
      let hhP := bool_and_right hPure
      let hsf := wfMor_glueSound hf hfP
      let hsg := wfMor_glueSound hg hgP
      let hsh := wfMor_glueSound hh hhP
      fun x₁ x₂ h => by
        rw [glueMor_comp, glueMor_comp, glueMor_comp, glueMor_comp]
        exact (hsf _ _ (hsg _ _ (hsh x₁ x₂ h).1).1).1
    | _, _, _, _, _, .leftId hf, hPure =>
      let hsf := wfMor_glueSound hf (bool_and_right hPure)
      fun x₁ x₂ h => by
        rw [glueMor_comp, glueMor_id]
        exact (hsf x₁ x₂ h).1
    | _, _, _, _, _, .rightId hf, hPure =>
      let hsf := wfMor_glueSound hf (bool_and_right hPure)
      fun x₁ x₂ h => by
        rw [glueMor_comp, glueMor_id]
        exact (hsf x₁ x₂ h).1
    | _, _, _, _, _, .term _ _, _ =>
      fun _ _ _ => (glueOb_top () ()).mpr trivial
    | _, _, _, _, _, .pi1Pi2 hf _, hPure =>
      let hfP := bool_and_right (bool_and_left hPure)
      glueSound_pi1Pi2_with (wfMor_glueSound hf hfP)
    | _, _, _, _, _, .fib1 _ _ hu _ _, hPure =>
      let huP := bool_and_right (bool_and_left (bool_and_left hPure))
      let hsu := wfMor_glueSound hu huP
      fun x₁ x₂ h => by
        rw [glueMor_comp, glueMor_fib, glueMor_pi1]
        exact (hsu x₁ x₂ h).1
    | _, _, _, _, _, .fib2 _ _ _ hv _, hPure =>
      let hvP := bool_and_right (bool_and_left hPure)
      let hsv := wfMor_glueSound hv hvP
      fun x₁ x₂ h => by
        rw [glueMor_comp, glueMor_fib, glueMor_pi2]
        exact (hsv x₁ x₂ h).1
    | _, _, _, _, _, .fibUnique hf hg ha hb hp₁ hp₂, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let h5 := bool_and_left h4
      let hfP := bool_and_right h5
      let hgP := bool_and_right h4
      let haP := bool_and_right h3
      let hbP := bool_and_right h2
      let hp₁P := bool_and_right h1
      let hp₂P := bool_and_right hPure
      glueSound_fibUnique hf hg hfP hgP
        (wfMor_glueSound ha haP) (wfMor_glueSound hb hbP)
        (wfProof_glueSound hp₁ hp₁P) (wfProof_glueSound hp₂ hp₂P)
    | _, _, _, _, _, .curryEval hX _ hZ hf _, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let hXp := bool_and_left h3
      let hZp := bool_and_right h2
      let hfP := bool_and_right h1
      glueSound_curryEval hX hZ hXp hZp (wfMor_glueSound hf hfP)
    | _, _, _, _, _, .curryUnique hX hY hZ hf hg hq hp, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let h5 := bool_and_left h4
      let hXp := bool_and_left h5
      let hYp := bool_and_right h5
      let hZp := bool_and_right h4
      let hfP := bool_and_right h3
      let hgP := bool_and_right h2
      let hqP := bool_and_right h1
      let hpP := bool_and_right hPure
      glueSound_curryUnique hX hY hZ hf hg hq hp hXp hYp hZp hfP hgP hqP hpP
        (wfMor_glueSound hf hfP) (wfMor_glueSound hg hgP) (wfProof_glueSound hp hpP)
    | _, _, _, _, _, .recZ hz _, hPure =>
      let hzP := bool_and_right (bool_and_left hPure)
      glueSound_recZ _ _ (wfMor_glueSound hz hzP)
    | _, _, _, _, _, .recS hz hs, hPure =>
      let h1 := bool_and_left hPure
      let hzP := bool_and_right h1
      let hsP := bool_and_right hPure
      glueSound_recS _ _ (wfMor_glueSound hz hzP) (wfMor_glueSound hs hsP)
    | _, _, _, _, _, .recUnique _ hs _ hpz hps, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let hsP := bool_and_right h3
      let hpzP := bool_and_right h1
      let hpsP := bool_and_right hPure
      glueSound_recUnique (wfMor_glueSound hs hsP)
        (wfProof_glueSound hpz hpzP) (wfProof_glueSound hps hpsP)
    | _, _, _, _, _, .chiComm hf hMono, hPure =>
      let hfP := bool_and_right (bool_and_left hPure)
      let hmP := bool_and_right hPure
      glueSound_chiComm hf hMono hfP hmP (wfMor_glueSound hf hfP)
    | _, _, _, _, _, .omegaFactor _ _, _ =>
      glueSound_omegaFactor
    | _, _, _, _, _, .chiUnique hf hg hu hv hp₁ hp₂, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let h5 := bool_and_left h4
      let hfP := bool_and_right h5
      let hgP := bool_and_right h4
      let huP := bool_and_right h3
      let hvP := bool_and_right h2
      let hp₁P := bool_and_right h1
      let hp₂P := bool_and_right hPure
      glueSound_chiUnique hf hg hu hv hp₁ hp₂ hfP hgP huP hvP hp₁P hp₂P
        (wfMor_glueSound hf hfP) (wfMor_glueSound hg hgP)
        (wfMor_glueSound hu huP) (wfMor_glueSound hv hvP)
        (wfProof_glueSound hp₁ hp₁P) (wfProof_glueSound hp₂ hp₂P)
    | _, _, _, _, _, .imIntro hp, hPure =>
      let hpP := bool_and_right hPure
      glueSound_imIntro hp hpP (wfMor_glueSound hp hpP)
    | _, _, _, _, _, .imElim hp hψ hh, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let hpP := bool_and_right h2
      let hψP := bool_and_right h1
      let hhP := bool_and_right hPure
      glueSound_imElim hp hψ hpP hψP ⟨_, hh, hhP⟩
        (wfMor_glueSound hp hpP) (wfMor_glueSound hψ hψP) (wfProof_glueSound hh hhP)
    | _, _, _, _, _, .imElimParam hP hp hρ hh, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let hPp := bool_and_left h4
      let hpp := bool_and_right h2
      let hρp := bool_and_right h1
      let hhP := bool_and_right hPure
      glueSound_imElimParam hP hp hρ hPp hpp hρp ⟨_, hh, hhP⟩
        (wfMor_glueSound hp hpp) (wfMor_glueSound hρ hρp) (wfProof_glueSound hh hhP)
    | _, _, _, _, _, .imDescParamBeta hP _ hp hf hResp, hPure =>
      let h1 := bool_and_left hPure
      let h2 := bool_and_left h1
      let h3 := bool_and_left h2
      let h4 := bool_and_left h3
      let h5 := bool_and_left h4
      let hPp := bool_and_left h5
      let hpp := bool_and_right h2
      let hfp := bool_and_right h1
      let hRespp := bool_and_right hPure
      glueSound_imDescParamBeta hP hp hPp hpp
        (wfMor_glueSound hp hpp) (wfMor_glueSound hf hfp) (wfProof_glueSound hResp hRespp)
    | _, _, _, _, _, .diagElim _ _ _ _ hu hh, hPure =>
      let huP := bool_and_right (bool_and_left hPure)
      let hhP := bool_and_right hPure
      glueSound_diagElim (wfMor_glueSound hu huP) (wfProof_glueSound hh hhP)
    | _, _, _, _, _, .acNat _ _, hPure => Bool.noConfusion hPure
end

end FundamentalGluing

-- ============================================================
-- Section 6: Public Track B Pure Canonicity Theorems
-- ============================================================

section PublicCanonicity

open scoped Classical

theorem pure_canonicity_nat (pt : Ob.top ⟶ Ob.nat) (hp : pt.isPure = true) :
    ∃ n : Nat, ∃ p : pt ≅ Mor.numeral n, p.isPure = true := by
  have hGS := wfMor_glueSound pt.wf hp
  have h0 := (hGS () () ((glueOb_top () ()).mpr trivial)).2.1
  let n : Nat := glueMor pt.raw .top .nat ()
  have hRel : RawPureRel .top .nat pt.raw (rawNumeral n) :=
    (RawPureRel.rightId pt.wf hp).sym.trans h0.sym
  have hRelNum : RawPureRel .top .nat pt.raw (Mor.numeral n).raw := by
    rw [numeral_raw n]; exact hRel
  let prf := hRelNum.choose
  have hWf : WfProof prf Ob.top.raw Ob.nat.raw pt.raw (Mor.numeral n).raw := hRelNum.choose_spec.1
  have hPrfPure : prf.isPure = true := hRelNum.choose_spec.2
  let p' := Proof.ofPureRawTyped prf hWf hPrfPure
  exact ⟨n, p'.1, p'.2.2⟩

theorem pure_canonicity_nat_eq_sem (pt : Ob.top ⟶ Ob.nat) (hp : pt.isPure = true) :
    ∃ p : pt ≅ Mor.numeral (Protop.Eff.semMor pt.raw .top .nat ()), p.isPure = true := by
  rcases pure_canonicity_nat pt hp with ⟨n, p, hp⟩
  have hSem : Protop.Eff.semMor pt.raw .top .nat () = n := by
    have h := Protop.Eff.proof_sound_nat p (x₁ := ()) (x₂ := ()) (e := .unit)
      (by change Protop.Eff.semOb .top () () .unit; simp)
    change Protop.Eff.semMor pt.raw .top .nat () = Protop.Eff.semMor (Mor.numeral n).raw .top .nat () at h
    rwa [Protop.Eff.semMor_numeral] at h
  rw [hSem]
  exact ⟨p, hp⟩

theorem pure_eval_reflects {pt : Ob.top ⟶ Ob.nat} (hp : pt.isPure = true)
    {fuel n : Nat} (heval : Protop.VM.evalNat fuel pt = .ok n) :
    ∃ p : pt ≅ Mor.numeral n, p.isPure = true := by
  rcases Protop.Eff.adequacy_nat pt with ⟨fuelSem, hEvalSem⟩
  have hEq : n = Protop.Eff.semMor pt.raw .top .nat () :=
    Protop.Eff.eval_eq_of_proof (Proof.refl pt) heval hEvalSem
  subst hEq
  exact pure_canonicity_nat_eq_sem pt hp

-- Noncomputable mathematical selection bundle (`semMor` + `Classical.choose`);
-- an executable derivation-emitting readback function is separate work (Track B2).
noncomputable def pureReadbackNat (pt : Ob.top ⟶ Ob.nat) (hp : pt.isPure = true) :
    Σ n : Nat, { p : pt ≅ Mor.numeral n // p.isPure = true } :=
  let n := Protop.Eff.semMor pt.raw .top .nat ()
  let h := pure_canonicity_nat_eq_sem pt hp
  ⟨n, ⟨Classical.choose h, Classical.choose_spec h⟩⟩

noncomputable def pureHomTopNatEquiv : Equiv (PureHom Ob.top Ob.nat) Nat where
  toFun := Quotient.lift
    (fun a : PureMor Ob.top Ob.nat => Protop.Eff.semMor a.1.raw .top .nat ())
    (fun a b ⟨p, _⟩ => Protop.Eff.proof_sound_nat p (x₁ := ()) (x₂ := ()) (e := .unit)
      (by change Protop.Eff.semOb .top () () .unit; simp))
  invFun n := Quotient.mk _ ⟨Mor.numeral n, Mor.numeral_isPure n⟩
  left_inv := Quotient.ind fun a => Quotient.sound (pureEq_symm (pure_canonicity_nat_eq_sem a.1 a.2))
  right_inv n := Protop.Eff.semMor_numeral n

theorem pure_im_existence {E : Ob} (p : E ⟶ Ob.top) (_hp : p.isPure = true)
    (hValid : ∃ q : Mor.im p ≅ (Mor.true ∘ Mor.bang Ob.top), q.isPure = true) :
    ∃ e : Ob.top ⟶ E, e.isPure = true := by
  rcases hValid with ⟨q, hq⟩
  have hGS := wfProof_glueSound q.wf hq
  have hOm := hGS () () ((glueOb_top () ()).mpr trivial)
  change glueOb .omega (glueMor (.im E.raw .top p.raw) .top .omega ())
    (glueMor (.comp .top .top .omega .true (.bang .top)) .top .omega ()) at hOm
  rw [glueMor_im, glueMor_comp, glueMor_bang, glueMor_true, glueOb_omega] at hOm
  rcases hOm.2.1.mpr trivial with ⟨e, he, _⟩
  have hRel := glueOb_pureRel E.raw he
  let e' := Mor.ofPureRawTyped (X := Ob.top) (Y := E) (glueSyn E.raw e) hRel.wf_left hRel.isPure_left
  exact ⟨e'.1, e'.2.2⟩

theorem pure_exists_witness {X : Ob} (P : Protop.Internal.Pred (Ob.top ×ₜ X))
    (hP : P.isPure = true)
    (hValid : ∃ q : Protop.Internal.Valid (Protop.Internal.existsₜ P), q.isPure = true) :
    ∃ x : Ob.top ⟶ X, x.isPure = true ∧
      ∃ q' : Protop.Internal.Valid (P ∘ Mor.pair Mor.id x), q'.isPure = true := by
  have hTopX : (Ob.top ×ₜ X).isPure = true := (wfMor_endpoints_isPure P.wf hP).1
  have hX : X.isPure = true := Protop.Ob.prod_snd_isPure hTopX
  have hInc : (Protop.Internal.compInc P).isPure = true := Protop.Internal.compInc_isPure hP
  have hFst : (Mor.fst (X := Ob.top) (Y := X)).isPure = true := Mor.fst_isPure rfl hX
  have hProjPure : (Mor.fst ∘ Protop.Internal.compInc P).isPure = true :=
    Protop.Mor.comp_isPure hFst hInc
  rcases pure_im_existence (Mor.fst ∘ Protop.Internal.compInc P) hProjPure hValid with ⟨e, he⟩
  let x : Ob.top ⟶ X := Mor.snd ∘ (Protop.Internal.compInc P ∘ e)
  have hx : x.isPure = true := by
    have hSnd : (Mor.snd (X := Ob.top) (Y := X)).isPure = true := Mor.snd_isPure rfl hX
    exact Protop.Mor.comp_isPure hSnd (Protop.Mor.comp_isPure hInc he)
  let pairIdX := Mor.pair (Mor.id (X := Ob.top)) x
  have hPairIdX : pairIdX.isPure = true := Mor.pair_isPure rfl hx
  let hFstPair : (Mor.fst ∘ (Protop.Internal.compInc P ∘ e)) ≅ (Mor.fst ∘ pairIdX) :=
    Protop.Proof.term _ _
  have hFstPairPure : hFstPair.isPure = true :=
    Protop.Proof.term_isPure
      (Protop.Mor.comp_isPure hFst (Protop.Mor.comp_isPure hInc he))
      (Protop.Mor.comp_isPure hFst hPairIdX)
  let hSndPair : (Mor.snd ∘ (Protop.Internal.compInc P ∘ e)) ≅ (Mor.snd ∘ pairIdX) :=
    Protop.Proof.sym (Protop.Proof.pair2 Mor.id x)
  have hSndPairPure : hSndPair.isPure = true :=
    Protop.Proof.sym_isPure (Protop.Proof.pair2_isPure (Mor.id_isPure rfl) hx)
  let hPairEq : (Protop.Internal.compInc P ∘ e) ≅ pairIdX :=
    Protop.Proof.pairUnique hFstPair hSndPair
  have hPairEqPure : hPairEq.isPure = true :=
    Protop.Proof.pairUnique_isPure (Protop.Mor.comp_isPure hInc he) hPairIdX hFstPairPure hSndPairPure
  let eqP : (P ∘ (Protop.Internal.compInc P ∘ e)) ≅ (P ∘ pairIdX) :=
    Protop.Internal.Proof.compCongR P hPairEq
  have eqPPure : eqP.isPure = true :=
    Protop.Internal.Proof.compCongR_isPure hP hPairEqPure
  let qBase : Protop.Internal.Valid ((P ∘ Protop.Internal.compInc P) ∘ e) :=
    Protop.Internal.validSubst e (Protop.Internal.compIncValid P)
  have qBasePure : qBase.isPure = true :=
    Protop.Internal.validSubst_isPure he (Protop.Internal.compIncValid_isPure hP)
  let qAssoc : ((P ∘ Protop.Internal.compInc P) ∘ e) ≅ (P ∘ (Protop.Internal.compInc P ∘ e)) :=
    Protop.Proof.ass P (Protop.Internal.compInc P) e
  have qAssocPure : qAssoc.isPure = true :=
    Protop.Proof.ass_isPure hP hInc he
  let eqFull := qAssoc ⟫ eqP
  have eqFullPure : eqFull.isPure = true :=
    Protop.Proof.trans_isPure qAssocPure eqPPure
  let q' := Protop.Internal.validCong eqFull qBase
  have hq'Pure : q'.isPure = true :=
    Protop.Internal.validCong_isPure eqFullPure qBasePure
  exact ⟨x, hx, q', hq'Pure⟩

theorem pureEq_iff_same_successful_outputs
    (f g : Ob.top ⟶ Ob.nat) (hf : f.isPure = true) (hg : g.isPure = true)
    {fuelF fuelG m n : Nat}
    (ef : Protop.VM.evalNat fuelF f = .ok m)
    (eg : Protop.VM.evalNat fuelG g = .ok n) :
    PureEq f g ↔ m = n := by
  constructor
  · rintro ⟨p, _⟩
    exact Protop.Eff.eval_eq_of_proof p ef eg
  · intro h
    subst n
    exact pureEq_trans (pure_eval_reflects hf ef)
      (pureEq_symm (pure_eval_reflects hg eg))

theorem pure_canonicity_nat_pair
    (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hp : pt.isPure = true) :
    ∃ m n : Nat, ∃ p : pt ≅ Mor.pair (Mor.numeral m) (Mor.numeral n),
      p.isPure = true := by
  have hfst : ((Mor.fst (X := Ob.nat) (Y := Ob.nat)) ∘ pt).isPure = true :=
    Mor.comp_isPure (Mor.fst_isPure rfl rfl) hp
  have hsnd : ((Mor.snd (X := Ob.nat) (Y := Ob.nat)) ∘ pt).isPure = true :=
    Mor.comp_isPure (Mor.snd_isPure rfl rfl) hp
  rcases pure_canonicity_nat (Mor.fst ∘ pt) hfst with ⟨m, pm, hm⟩
  rcases pure_canonicity_nat (Mor.snd ∘ pt) hsnd with ⟨n, pn, hn⟩
  let nf : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat) :=
    Mor.pair (Mor.numeral m) (Mor.numeral n)
  have hnf : nf.isPure = true :=
    Mor.pair_isPure (Mor.numeral_isPure m) (Mor.numeral_isPure n)
  let p1 : (Mor.fst ∘ pt) ≅ (Mor.fst ∘ nf) :=
    pm ⟫ Proof.sym (Proof.pair1 (Mor.numeral m) (Mor.numeral n))
  let p2 : (Mor.snd ∘ pt) ≅ (Mor.snd ∘ nf) :=
    pn ⟫ Proof.sym (Proof.pair2 (Mor.numeral m) (Mor.numeral n))
  have hp1 : p1.isPure = true :=
    Proof.trans_isPure hm (Proof.sym_isPure
      (Proof.pair1_isPure (Mor.numeral_isPure m) (Mor.numeral_isPure n)))
  have hp2 : p2.isPure = true :=
    Proof.trans_isPure hn (Proof.sym_isPure
      (Proof.pair2_isPure (Mor.numeral_isPure m) (Mor.numeral_isPure n)))
  exact ⟨m, n, Proof.pairUnique p1 p2, Proof.pairUnique_isPure hp hnf hp1 hp2⟩

end PublicCanonicity

end Protop.Canonicity
