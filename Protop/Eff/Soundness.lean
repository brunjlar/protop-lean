import Protop.Syntax
import Protop.Combinators
import Protop.VM.Compile
import Protop.Eff.Operational
import Protop.Eff.Semantics

set_option relaxedAutoImplicit false

namespace Protop.Eff

open Protop
open Protop.VM
open scoped Classical

def SoundMor (X Y : RawOb) (f : RawMor) : Prop :=
  ∀ (x₁ x₂ : RawEl X) (e : Val),
    semOb X x₁ x₂ e →
    ∃ e', EvalClosedApp (compileRawMor false f) e e' ∧
      semOb Y (semMor f X Y x₁) (semMor f X Y x₂) e'

def SoundProof (X Y : RawOb) (f g : RawMor) (p : RawProof) : Prop :=
  ∀ (x₁ x₂ : RawEl X) (e : Val),
    semOb X x₁ x₂ e →
    ∃ e', EvalClosedApp (compileRawProof false p) e e' ∧
      semOb Y (semMor f X Y x₁) (semMor g X Y x₂) e'

def SoundMorAt (diag : Bool) (X Y : RawOb) (f : RawMor) : Prop :=
  ∀ (x₁ x₂ : RawEl X) (e : Val),
    (diag = true → x₁ = x₂) →
    semOb X x₁ x₂ e →
    ∃ e', EvalClosedApp (compileRawMor diag f) e e' ∧
      semOb Y (semMor f X Y x₁) (semMor f X Y x₂) e'

def SoundMorFull (X Y : RawOb) (f : RawMor) : Prop :=
  ∀ diag, SoundMorAt diag X Y f

def SoundProofAt (diag : Bool) (X Y : RawOb) (f g : RawMor) (p : RawProof) : Prop :=
  ∀ (x₁ x₂ : RawEl X) (e : Val),
    (diag = true → x₁ = x₂) →
    semOb X x₁ x₂ e →
    ∃ e', EvalClosedApp (compileRawProof diag p) e e' ∧
      semOb Y (semMor f X Y x₁) (semMor g X Y x₂) e'

def ExtEqSound (X Y : RawOb) (f g : RawMor) (p : RawProof) : Prop :=
  isExtEq p = true →
    ∀ (x : RawEl X) (ex : Val), semOb X x x ex → semMor f X Y x = semMor g X Y x

structure SoundProofFull (X Y : RawOb) (f g : RawMor) (p : RawProof) : Prop where
  soundF  : SoundMorFull X Y f
  soundG  : SoundMorFull X Y g
  soundAt : ∀ diag, SoundProofAt diag X Y f g p
  extEq   : ExtEqSound X Y f g p

theorem SoundMorFull.toSoundMor {X Y : RawOb} {f : RawMor} (h : SoundMorFull X Y f) :
    SoundMor X Y f :=
  fun x₁ x₂ e hx => h false x₁ x₂ e (fun hf => Bool.noConfusion hf) hx

theorem SoundProofFull.toSoundProof {X Y : RawOb} {f g : RawMor} {p : RawProof}
    (h : SoundProofFull X Y f g p) : SoundProof X Y f g p :=
  fun x₁ x₂ e hx => h.soundAt false x₁ x₂ e (fun hf => Bool.noConfusion hf) hx

-- ============================================================
-- Basic semOb / pattern / wf inversion helpers
-- ============================================================

theorem semMor_pi1_gen (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y S : RawOb} {f g : RawMor} (p : RawEl (.fib X Y S f g)) :
    semMor (.pi1 X₀ Y₀ S₀ f₀ g₀) (.fib X Y S f g) X p = p.1 := by
  conv => lhs; unfold semMor
  simp

theorem semMor_pi2_gen (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y S : RawOb} {f g : RawMor} (p : RawEl (.fib X Y S f g)) :
    semMor (.pi2 X₀ Y₀ S₀ f₀ g₀) (.fib X Y S f g) Y p = p.2.1 := by
  conv => lhs; unfold semMor
  simp

theorem semMor_eval_gen (X₀ Y₀ X Y : RawOb)
    (p : RawEl (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X))) :
    semMor (.eval X₀ Y₀) (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y p = p.1.1 p.2.1 := by
  conv => lhs; unfold semMor
  simp

theorem semMor_omega_gen (X Y : RawOb) (f : RawMor) (mono : RawProof)
    (c : RawMor) (p : RawEl (.fib Y .top .omega c .true)) :
    semMor (.omega X Y f mono) (.fib Y .top .omega c .true) X p =
      Classical.epsilon (fun x : RawEl X =>
        ∃ vx ef, SndAppEval p.2.2 .unit (.pair vx ef) ∧
          semOb X x x vx ∧ semOb Y (semMor f X Y x) p.1 ef) := by
  rcases p with ⟨y, ⟨⟩, es⟩
  exact semMor_omega X Y f mono c y es

theorem eq_of_isDiscrete {X : RawOb} (hd : isDiscrete X = true)
    {x₁ x₂ : RawEl X} {e : Val} (h : semOb X x₁ x₂ e) : x₁ = x₂ := by
  cases X with
  | top => cases x₁; cases x₂; rfl
  | nat => rw [semOb_nat] at h; exact h.1
  | omega | fib _ _ _ _ _ | exp _ _ => simp [isDiscrete] at hd

theorem diag_or_discrete {diag : Bool} {X : RawOb} {x₁ x₂ : RawEl X} {e : Val}
    (hdiag : diag = true → x₁ = x₂) (h : semOb X x₁ x₂ e) :
    ((diag || isDiscrete X) = true → x₁ = x₂) := by
  intro hd
  cases diag with
  | true => exact hdiag rfl
  | false =>
    simp only [Bool.false_or] at hd
    exact eq_of_isDiscrete hd h

theorem semOb_omega_valId (P : RawEl .omega) : semOb .omega P P (.pair valId valId) := by
  rw [semOb_omega]
  exact ⟨valId, valId, rfl,
    fun a ha => ⟨a, ⟨.var 0, [], rfl, Eval.var rfl⟩, ha⟩,
    fun b hb => ⟨b, ⟨.var 0, [], rfl, Eval.var rfl⟩, hb⟩⟩

theorem eval_valIdOmegaExpr (e : Val) :
    EvalClosedApp valIdOmegaExpr e (.pair valId valId) :=
  EvalClosedApp.of_clam (Eval.pair (Eval.clam _ _) (Eval.clam _ _))

theorem isRawTop_eq {X : RawOb} (h : isRawTop X = true) : X = .top := by
  cases X <;> simp [isRawTop] at h ⊢

theorem isRawOmega_eq {X : RawOb} (h : isRawOmega X = true) : X = .omega := by
  cases X <;> simp [isRawOmega] at h ⊢

theorem isRawId_eq {f : RawMor} (h : isRawId f = true) : ∃ X₀, f = .id X₀ := by
  cases f <;> simp [isRawId] at h ⊢

theorem isRawBang_eq {f : RawMor} (h : isRawBang f = true) : ∃ X₀, f = .bang X₀ := by
  cases f <;> simp [isRawBang] at h ⊢

theorem isRawTrue_eq {f : RawMor} (h : isRawTrue f = true) : f = .true := by
  cases f <;> simp [isRawTrue] at h ⊢

theorem isRawPi1_eq {f : RawMor} (h : isRawPi1 f = true) : ∃ A B S u v, f = .pi1 A B S u v := by
  cases f <;> simp [isRawPi1] at h ⊢

theorem isRawPi2_eq {f : RawMor} (h : isRawPi2 f = true) : ∃ A B S u v, f = .pi2 A B S u v := by
  cases f <;> simp [isRawPi2] at h ⊢

theorem isRawProd_eq {X : RawOb} (h : isRawProd X = true) :
    ∃ A B f₀ g₀, X = .fib A B .top (.bang f₀) (.bang g₀) := by
  cases X with
  | fib A B S f g =>
    simp only [isRawProd, Bool.and_eq_true] at h
    rcases h with ⟨⟨hS, hf⟩, hg⟩
    rcases isRawTop_eq hS with rfl
    rcases isRawBang_eq hf with ⟨b₁, rfl⟩
    rcases isRawBang_eq hg with ⟨b₂, rfl⟩
    exact ⟨A, B, b₁, b₂, rfl⟩
  | top | exp _ _ | nat | omega => simp [isRawProd] at h

theorem isRawDiag_eq {f : RawMor} (h : isRawDiag f = true) :
    ∃ A B Z f₀ g₀ u₀ v₀ p, f = .fib A B .top Z (.bang f₀) (.bang g₀) (.id u₀) (.id v₀) p := by
  cases f with
  | fib A B S Z f g u v p =>
    simp only [isRawDiag, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hS, hf⟩, hg⟩, hu⟩, hv⟩
    rcases isRawTop_eq hS with rfl
    rcases isRawBang_eq hf with ⟨b₁, rfl⟩
    rcases isRawBang_eq hg with ⟨b₂, rfl⟩
    rcases isRawId_eq hu with ⟨i₁, rfl⟩
    rcases isRawId_eq hv with ⟨i₂, rfl⟩
    exact ⟨A, B, Z, b₁, b₂, i₁, i₂, p, rfl⟩
  | id _ | comp _ _ _ _ _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | true | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ =>
    simp [isRawDiag] at h

theorem isRawEqOp_eq {f : RawMor} (h : isRawEqOp f = true) :
    ∃ cX A B f₀ g₀ dX dY dZ b₁ b₂ i₁ i₂ dp mono,
      f = .chi cX (.fib A B .top (.bang f₀) (.bang g₀))
        (.fib dX dY .top dZ (.bang b₁) (.bang b₂) (.id i₁) (.id i₂) dp) mono := by
  cases f with
  | chi cX cY d mono =>
    simp only [isRawEqOp, Bool.and_eq_true] at h
    rcases isRawProd_eq h.1 with ⟨A, B, f₀, g₀, rfl⟩
    rcases isRawDiag_eq h.2 with ⟨dX, dY, dZ, b₁, b₂, i₁, i₂, dp, rfl⟩
    exact ⟨cX, A, B, f₀, g₀, dX, dY, dZ, b₁, b₂, i₁, i₂, dp, mono, rfl⟩
  | id _ | comp _ _ _ _ _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | true | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ =>
    simp [isRawEqOp] at h

theorem isRawCompEqOp_eq {X : RawOb} (h : isRawCompEqOp X = true) :
    ∃ A B f₀ g₀ cX pA pB bf₀ bg₀ dX dY dZ b₁ b₂ i₁ i₂ dp mono,
      X = .fib (.fib A B .top (.bang f₀) (.bang g₀)) .top .omega
        (.chi cX (.fib pA pB .top (.bang bf₀) (.bang bg₀))
          (.fib dX dY .top dZ (.bang b₁) (.bang b₂) (.id i₁) (.id i₂) dp) mono) .true := by
  cases X with
  | fib X₀ Y₀ S₀ f g =>
    simp only [isRawCompEqOp, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hX, hY⟩, hS⟩, hf⟩, hg⟩
    rcases isRawProd_eq hX with ⟨A, B, f₀, g₀, rfl⟩
    rcases isRawTop_eq hY with rfl
    rcases isRawOmega_eq hS with rfl
    rcases isRawEqOp_eq hf with ⟨cX, pA, pB, bf₀, bg₀, dX, dY, dZ, b₁, b₂, i₁, i₂, dp, mono, rfl⟩
    rcases isRawTrue_eq hg with rfl
    exact ⟨A, B, f₀, g₀, cX, pA, pB, bf₀, bg₀, dX, dY, dZ, b₁, b₂, i₁, i₂, dp, mono, rfl⟩
  | top | exp _ _ | nat | omega => simp [isRawCompEqOp] at h

theorem isRawFstCompPi1_eq {f : RawMor} (h : isRawFstCompPi1 f = true) :
    ∃ X Y Z A₁ B₁ S₁ u₁ v₁ A₂ B₂ S₂ u₂ v₂,
      f = .comp X Y Z (.pi1 A₁ B₁ S₁ u₁ v₁) (.pi1 A₂ B₂ S₂ u₂ v₂) := by
  cases f with
  | comp X Y Z f₁ f₂ =>
    simp only [isRawFstCompPi1, Bool.and_eq_true] at h
    rcases isRawPi1_eq h.1 with ⟨A₁, B₁, S₁, u₁, v₁, rfl⟩
    rcases isRawPi1_eq h.2 with ⟨A₂, B₂, S₂, u₂, v₂, rfl⟩
    exact ⟨X, Y, Z, A₁, B₁, S₁, u₁, v₁, A₂, B₂, S₂, u₂, v₂, rfl⟩
  | id _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | true | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ =>
    simp [isRawFstCompPi1] at h

theorem isRawSndCompPi1_eq {f : RawMor} (h : isRawSndCompPi1 f = true) :
    ∃ X Y Z A₁ B₁ S₁ u₁ v₁ A₂ B₂ S₂ u₂ v₂,
      f = .comp X Y Z (.pi2 A₁ B₁ S₁ u₁ v₁) (.pi1 A₂ B₂ S₂ u₂ v₂) := by
  cases f with
  | comp X Y Z f₁ f₂ =>
    simp only [isRawSndCompPi1, Bool.and_eq_true] at h
    rcases isRawPi2_eq h.1 with ⟨A₁, B₁, S₁, u₁, v₁, rfl⟩
    rcases isRawPi1_eq h.2 with ⟨A₂, B₂, S₂, u₂, v₂, rfl⟩
    exact ⟨X, Y, Z, A₁, B₁, S₁, u₁, v₁, A₂, B₂, S₂, u₂, v₂, rfl⟩
  | id _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | true | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ =>
    simp [isRawSndCompPi1] at h

mutual
  theorem wfOb_of_wfMor : ∀ {f : RawMor} {X Y : RawOb}, WfMor f X Y → WfOb X ∧ WfOb Y
    | _, _, _, .id hX => ⟨hX, hX⟩
    | _, _, _, .comp hf hg => ⟨(wfOb_of_wfMor hg).1, (wfOb_of_wfMor hf).2⟩
    | _, _, _, .bang hX => ⟨hX, .top⟩
    | _, _, _, .pi1 hf hg =>
      let ⟨hX, hS⟩ := wfOb_of_wfMor hf
      let ⟨hY, _⟩ := wfOb_of_wfMor hg
      ⟨.fib hX hY hS hf hg, hX⟩
    | _, _, _, .pi2 hf hg =>
      let ⟨hX, hS⟩ := wfOb_of_wfMor hf
      let ⟨hY, _⟩ := wfOb_of_wfMor hg
      ⟨.fib hX hY hS hf hg, hY⟩
    | _, _, _, .fib hf hg hu _ _ =>
      let ⟨hX, hS⟩ := wfOb_of_wfMor hf
      let ⟨hY, _⟩ := wfOb_of_wfMor hg
      let ⟨hZ, _⟩ := wfOb_of_wfMor hu
      ⟨hZ, .fib hX hY hS hf hg⟩
    | _, _, _, .eval hX hY =>
      ⟨.fib (.exp hY hX) hX .top (.bang (.exp hY hX)) (.bang hX), hY⟩
    | _, _, _, .curry hX hY hZ _ => ⟨hZ, .exp hY hX⟩
    | _, _, _, .zero => ⟨.top, .nat⟩
    | _, _, _, .suc => ⟨.nat, .nat⟩
    | _, _, _, .natRec hz _ => ⟨.nat, (wfOb_of_wfMor hz).2⟩
    | _, _, _, .true => ⟨.top, .omega⟩
    | _, _, _, .chi hf _ => ⟨(wfOb_of_wfMor hf).2, .omega⟩
    | _, _, _, .omega hf hm =>
      let ⟨hX, hY⟩ := wfOb_of_wfMor hf
      ⟨.fib hY .top .omega (.chi hf hm) .true, hX⟩
    | _, _, _, .im hp => ⟨(wfOb_of_wfMor hp).2, .omega⟩
    | _, _, _, .imDescParam hP hZ hp _ _ =>
      let ⟨_, hB⟩ := wfOb_of_wfMor hp
      let him := WfMor.im hp
      let hI := WfOb.fib hB .top .omega him .true
      ⟨WfOb.fib hP hI .top (.bang hP) (.bang hI), hZ⟩

  theorem wfProof_wfMor : ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor},
      WfProof p X Y f g → WfMor f X Y ∧ WfMor g X Y
    | _, _, _, _, _, .refl hf => ⟨hf, hf⟩
    | _, _, _, _, _, .sym hp => let h := wfProof_wfMor hp; ⟨h.2, h.1⟩
    | _, _, _, _, _, .trans hp hq => ⟨(wfProof_wfMor hp).1, (wfProof_wfMor hq).2⟩
    | _, _, _, _, _, .cong hp hq =>
      let hp' := wfProof_wfMor hp
      let hq' := wfProof_wfMor hq
      ⟨.comp hp'.1 hq'.1, .comp hp'.2 hq'.2⟩
    | _, _, _, _, _, .ass hf hg hh => ⟨.comp (.comp hf hg) hh, .comp hf (.comp hg hh)⟩
    | _, _, _, _, _, .leftId hf => ⟨.comp (.id (wfOb_of_wfMor hf).2) hf, hf⟩
    | _, _, _, _, _, .rightId hf => ⟨.comp hf (.id (wfOb_of_wfMor hf).1), hf⟩
    | _, _, _, _, _, .term hf hg => ⟨hf, hg⟩
    | _, _, _, _, _, .pi1Pi2 hf hg => ⟨.comp hf (.pi1 hf hg), .comp hg (.pi2 hf hg)⟩
    | _, _, _, _, _, .fib1 hf hg hu hv hp => ⟨.comp (.pi1 hf hg) (.fib hf hg hu hv hp), hu⟩
    | _, _, _, _, _, .fib2 hf hg hu hv hp => ⟨.comp (.pi2 hf hg) (.fib hf hg hu hv hp), hv⟩
    | _, _, _, _, _, .fibUnique _ _ ha hb _ _ => ⟨ha, hb⟩
    | _, _, _, _, _, .curryEval hX hY hZ hf hq =>
      ⟨.comp (.eval hX hY)
        (.fib (.bang (.exp hY hX)) (.bang hX)
          (.comp (.curry hX hY hZ hf) (.pi1 (.bang hZ) (.bang hX)))
          (.pi2 (.bang hZ) (.bang hX)) hq),
       hf⟩
    | _, _, _, _, _, .curryUnique hX hY hZ hf hg _ _ => ⟨hg, .curry hX hY hZ hf⟩
    | _, _, _, _, _, .recZ hz hs => ⟨.comp (.natRec hz hs) .zero, hz⟩
    | _, _, _, _, _, .recS hz hs => ⟨.comp (.natRec hz hs) .suc, .comp hs (.natRec hz hs)⟩
    | _, _, _, _, _, .recUnique hz hs hf _ _ => ⟨hf, .natRec hz hs⟩
    | _, _, _, _, _, .chiComm hf _ =>
      let ⟨hX, _⟩ := wfOb_of_wfMor hf
      ⟨.comp (.chi hf ‹_›) hf, .comp .true (.bang hX)⟩
    | _, _, _, _, _, .omegaFactor hf _ => ⟨.comp hf (.omega hf ‹_›), .pi1 (.chi hf ‹_›) .true⟩
    | _, _, _, _, _, .chiUnique hf hg _ _ _ _ => ⟨hf, hg⟩
    | _, _, _, _, _, .imIntro hp =>
      let ⟨hE, _⟩ := wfOb_of_wfMor hp
      ⟨.comp (.im hp) hp, .comp .true (.bang hE)⟩
    | _, _, _, _, _, .imElim hp hψ _ =>
      let ⟨_, hB⟩ := wfOb_of_wfMor hp
      let him := WfMor.im hp
      ⟨.comp hψ (.pi1 him .true), .comp .true (.bang (.fib hB .top .omega him .true))⟩
    | _, _, _, _, _, .imElimParam hP hp hρ _ =>
      let ⟨_, hB⟩ := wfOb_of_wfMor hp
      let him := WfMor.im hp
      let hI := WfOb.fib hB .top .omega him .true
      ⟨hρ, .comp .true (.bang (.fib hP hI .top (.bang hP) (.bang hI)))⟩
    | _, _, _, _, _, .imDescParamBeta hP hZ hp hf hResp =>
      let ⟨hE, hB⟩ := wfOb_of_wfMor hp
      let him := WfMor.im hp
      let hI := WfOb.fib hB .top .omega him .true
      let hProd := WfOb.fib hP hE .top (.bang hP) (.bang hE)
      let hPImg := WfOb.fib hP hI .top (.bang hP) (.bang hI)
      let hImLift := WfMor.fib him .true hp (.bang hE) (.imIntro hp)
      let hU1 := WfMor.comp (.id hP) (.pi1 (.bang hP) (.bang hE))
      let hV1 := WfMor.comp hImLift (.pi2 (.bang hP) (.bang hE))
      let hMap := WfMor.fib (.bang hP) (.bang hI) hU1 hV1
        (.term (.comp (.bang hP) hU1) (.comp (.bang hI) hV1))
      ⟨.comp (.imDescParam hP hZ hp hf hResp) hMap, hf⟩
    | _, _, _, _, _, .diagElim _ _ _ ht hu _ => ⟨ht, hu⟩
    | _, _, _, _, _, .acNat hp _ =>
      let ⟨hE, hGProd⟩ := wfOb_of_wfMor hp
      match hGProd with
      | .fib hΓ _ _ _ _ =>
        let gProd := WfOb.fib hΓ .nat .top (.bang hΓ) (.bang .nat)
        let hLhs := WfMor.curry .nat gProd (.exp hE .nat) (.comp hp (.eval .nat hE))
        let hRhs := WfMor.curry .nat gProd hΓ (.id gProd)
        ⟨.im (.pi2 hLhs hRhs), .comp .true (.bang hΓ)⟩
end

-- ============================================================
-- Syntactic .clam invariant and structural closure helpers
-- ============================================================

theorem isClam_compExpr (f g : RawMor) (ecf ecg : Expr)
    (hf : ∃ b, ecf = .clam b) (hg : ∃ b, ecg = .clam b) :
    ∃ b, compExpr f g ecf ecg = .clam b := by
  unfold compExpr
  by_cases h1 : isRawId f = true
  · simp [h1, hg]
  · by_cases h2 : isRawId g = true
    · simp [h1, h2, hf]
    · simp [h1, h2]

theorem isClam_compExprL (f : RawMor) (ecf ecg : Expr)
    (hg : ∃ b, ecg = .clam b) :
    ∃ b, compExprL f ecf ecg = .clam b := by
  unfold compExprL
  by_cases h1 : isRawId f = true
  · simp [h1, hg]
  · simp [h1]

theorem isClam_compExprR (g : RawMor) (ecf _ecg : Expr)
    (hf : ∃ b, ecf = .clam b) :
    ∃ b, compExprR g ecf _ecg = .clam b := by
  unfold compExprR
  by_cases h1 : isRawId g = true
  · simp [h1, hf]
  · simp [h1]

theorem isClam_compileDiagEqProj (d : Bool) (Y : RawOb) :
    ∃ b, compileDiagEqProj d Y = .clam b := by
  cases Y <;> simp only [compileDiagEqProj]
  · exact ⟨_, rfl⟩
  · cases d <;> exact ⟨_, rfl⟩
  · cases d <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · cases d <;> exact ⟨_, rfl⟩

private theorem ite_some_isClam {c : Bool} {a : Expr} {rest : Option Expr} {e : Expr}
    (ha : ∃ b, a = .clam b) (hr : rest = some e → ∃ b, e = .clam b)
    (h : (if c = true then some a else rest) = some e) : ∃ b, e = .clam b := by
  cases c with
  | false => change rest = some e at h; exact hr h
  | true => change some a = some e at h; cases h; exact ha

private theorem isClam_accelerateNatComp (X Y : RawOb) (f g : RawMor) (e : Expr)
    (h : accelerateNatComp? X Y f g = some e) : ∃ b, e = .clam b := by
  dsimp only [accelerateNatComp?] at h
  exact ite_some_isClam ⟨_, rfl⟩ (fun h =>
    ite_some_isClam ⟨_, rfl⟩ (fun h =>
      ite_some_isClam ⟨_, rfl⟩ (fun h =>
        ite_some_isClam ⟨_, rfl⟩ (fun h =>
          ite_some_isClam ⟨_, rfl⟩ (fun h =>
            ite_some_isClam ⟨_, rfl⟩ (fun h =>
              ite_some_isClam ⟨_, rfl⟩ (fun h =>
                ite_some_isClam ⟨_, rfl⟩ (fun h =>
                  ite_some_isClam ⟨_, rfl⟩ (fun h =>
                    ite_some_isClam ⟨_, rfl⟩ (fun h => by
                      cases hc : (rawObEq X .top && rawObEq Y .nat && rawMorEq f .suc)
                      · rw [hc] at h; change none = some e at h; cases h
                      · rw [hc] at h
                        change (match matchRawNumeral g with
                          | some n => some (.clam (.natLit (n + 1)))
                          | none => none) = some e at h
                        cases hm : matchRawNumeral g with
                        | some _ => rw [hm] at h; cases h; exact ⟨_, rfl⟩
                        | none => rw [hm] at h; cases h) h) h) h) h) h) h) h) h) h) h

mutual
  theorem isClam_compileRawMor : ∀ (d : Bool) (f : RawMor), ∃ b, compileRawMor d f = .clam b
    | d, .id X => by
      cases X <;> simp only [compileRawMor]
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · cases d <;> exact ⟨_, rfl⟩
    | d, .comp X Y Z f g => by
      cases Z with
      | top => exact ⟨_, rfl⟩
      | omega =>
        simp only [compileRawMor]
        cases h : (d || isDiscrete X) with
        | true => exact ⟨_, rfl⟩
        | false =>
          exact isClam_compExpr f g _ _
            (isClam_compileRawMor _ f)
            (isClam_compileRawMor _ g)
      | nat =>
        simp only [compileRawMor]
        cases hAcc : accelerateNatComp? X Y f g with
        | some fast => exact isClam_accelerateNatComp X Y f g fast hAcc
        | none =>
          cases (d || isDiscrete X) with
          | true =>
            exact isClam_compExpr f g _ _
              (isClam_compileRawMor true f)
              (isClam_compileRawMor true g)
          | false => exact ⟨_, rfl⟩
      | fib _ _ _ _ _ | exp _ _ =>
        simp only [compileRawMor]
        exact isClam_compExpr f g _ _
          (isClam_compileRawMor ((d || isDiscrete X) || isDiscrete Y) f)
          (isClam_compileRawMor (d || isDiscrete X) g)
    | _, .bang _ => ⟨_, rfl⟩
    | d, .pi1 X _ _ _ _ => by
      cases X <;> simp only [compileRawMor]
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · cases d <;> exact ⟨_, rfl⟩
    | d, .pi2 _ Y _ _ _ => by
      cases Y <;> simp only [compileRawMor]
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · cases d <;> exact ⟨_, rfl⟩
    | d, .fib _ _ S Z _ _ _ _ _ => by
      cases S with
      | top => exact ⟨_, rfl⟩
      | nat | omega | fib _ _ _ _ _ | exp _ _ =>
        cases Z with
        | top | nat => exact ⟨_, rfl⟩
        | omega | fib _ _ _ _ _ | exp _ _ =>
          simp only [compileRawMor]
          cases (d || isDiscrete _) <;> exact ⟨_, rfl⟩
    | d, .eval _ Y => by
      cases Y <;> simp only [compileRawMor]
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · cases d <;> exact ⟨_, rfl⟩
    | d, .curry _ _ Z _ => by
      cases Z with
      | top | nat => exact ⟨_, rfl⟩
      | omega | fib _ _ _ _ _ | exp _ _ =>
        simp only [compileRawMor]
        cases d <;> exact ⟨_, rfl⟩
    | _, .zero => ⟨_, rfl⟩
    | _, .suc => ⟨_, rfl⟩
    | _, .natRec X _ _ => by
      cases X with
      | top | nat | fib _ _ _ _ _ | exp _ _ => exact ⟨_, rfl⟩
      | omega => exact ⟨_, rfl⟩
    | _, .true => ⟨_, rfl⟩
    | d, .chi _ Y _ _ => by
      simp only [compileRawMor]
      cases (d || isDiscrete Y) <;> exact ⟨_, rfl⟩
    | d, .omega X _ _ _ => by
      cases X with
      | top | nat => exact ⟨_, rfl⟩
      | omega | fib _ _ _ _ _ | exp _ _ =>
        simp only [compileRawMor]
        cases d <;> exact ⟨_, rfl⟩
    | d, .im _ B _ => by
      simp only [compileRawMor]
      cases (d || isDiscrete B) <;> exact ⟨_, rfl⟩
    | d, .imDescParam P _ B Z _ _ _ => by
      simp only [compileRawMor]
      cases Z with
      | top => exact ⟨_, rfl⟩
      | nat => cases (d || isDiscrete P) <;> exact ⟨_, rfl⟩
      | omega | fib _ _ _ _ _ | exp _ _ => cases d <;> exact ⟨_, rfl⟩

  theorem isClam_compileRawProof : ∀ (d : Bool) (p : RawProof), ∃ b, compileRawProof d p = .clam b
    | d, .refl _ _ f => by simp only [compileRawProof]; exact isClam_compileRawMor d f
    | d, .sym X Y _ g p => by
      simp only [compileRawProof]
      cases Y with
      | top => exact ⟨_, rfl⟩
      | nat => exact isClam_compileRawMor (d || isDiscrete X) g
      | omega =>
        cases he : isExtEq p with
        | true =>
          simp only [↓reduceIte]
          cases hd : (d || isDiscrete X) with
          | true => exact ⟨_, rfl⟩
          | false => exact isClam_compileRawMor false g
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (d || isDiscrete X) <;> exact ⟨_, rfl⟩
      | fib _ _ _ _ _ | exp _ _ =>
        cases he : isExtEq p with
        | true => exact isClam_compileRawMor (d || isDiscrete X) g
        | false => cases (d || isDiscrete X) <;> exact ⟨_, rfl⟩
    | d, .trans X Y f _ h p q => by
      simp only [compileRawProof]
      by_cases hm : matchDiagEqProj X f h = true
      · simp only [hm, ↓reduceIte]
        exact isClam_compileDiagEqProj (d || isDiscrete X) Y
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        cases Y with
        | top => exact ⟨_, rfl⟩
        | nat => exact isClam_compileRawMor (d || isDiscrete X) f
        | omega =>
          cases hep : isExtEq p <;> cases heq : isExtEq q
          · cases (d || isDiscrete X) <;> exact ⟨_, rfl⟩
          · exact isClam_compileRawProof (d || isDiscrete X) p
          · exact isClam_compileRawProof (d || isDiscrete X) q
          · cases hd : (d || isDiscrete X) with
            | true => exact ⟨_, rfl⟩
            | false => exact isClam_compileRawMor false f
        | fib _ _ _ _ _ | exp _ _ =>
          cases hep : isExtEq p <;> cases heq : isExtEq q
          · cases (d || isDiscrete X) <;> exact ⟨_, rfl⟩
          · exact isClam_compileRawProof (d || isDiscrete X) p
          · exact isClam_compileRawProof (d || isDiscrete X) q
          · exact isClam_compileRawMor (d || isDiscrete X) f
    | d, .cong X Y Z f₁ _ g₁ _ p q => by
      simp only [compileRawProof]
      cases Z with
      | top => exact ⟨_, rfl⟩
      | nat =>
        exact isClam_compExpr f₁ g₁ _ _
          (isClam_compileRawMor _ f₁)
          (isClam_compileRawMor _ g₁)
      | omega =>
        cases hep : isExtEq p <;> cases heq : isExtEq q
        · exact ⟨_, rfl⟩
        · exact isClam_compExprR g₁ _ _ (isClam_compileRawProof _ p)
        · exact isClam_compExprL f₁ _ _ (isClam_compileRawProof _ q)
        · cases hd : (d || isDiscrete X) with
          | true => exact ⟨_, rfl⟩
          | false => exact isClam_compExpr f₁ g₁ _ _ (isClam_compileRawMor _ f₁) (isClam_compileRawMor _ g₁)
      | fib _ _ _ _ _ | exp _ _ =>
        cases hep : isExtEq p <;> cases heq : isExtEq q
        · exact ⟨_, rfl⟩
        · exact isClam_compExprR g₁ _ _ (isClam_compileRawProof _ p)
        · exact isClam_compExprL f₁ _ _ (isClam_compileRawProof _ q)
        · exact isClam_compExpr f₁ g₁ _ _ (isClam_compileRawMor _ f₁) (isClam_compileRawMor _ g₁)
    | d, .ass X _ _ U f g h => by
      simp only [compileRawProof]
      cases U with
      | top => exact ⟨_, rfl⟩
      | omega =>
        cases hd : (d || isDiscrete X) with
        | true => exact ⟨_, rfl⟩
        | false =>
          exact isClam_compExprL f _ _ (isClam_compExpr g h _ _ (isClam_compileRawMor _ g) (isClam_compileRawMor _ h))
      | nat | fib _ _ _ _ _ | exp _ _ =>
        exact isClam_compExprL f _ _ (isClam_compExpr g h _ _ (isClam_compileRawMor _ g) (isClam_compileRawMor _ h))
    | d, .leftId _ _ f => by simp only [compileRawProof]; exact isClam_compileRawMor d f
    | d, .rightId _ _ f => by simp only [compileRawProof]; exact isClam_compileRawMor d f
    | _, .term _ _ _ => ⟨_, rfl⟩
    | d, .pi1Pi2 _ _ S _ _ => by
      cases S with
      | top | nat => exact ⟨_, rfl⟩
      | omega | fib _ _ _ _ _ | exp _ _ =>
        simp only [compileRawProof]
        cases d <;> exact ⟨_, rfl⟩
    | d, .fib1 _ _ _ _ _ _ u _ _ => by
      simp only [compileRawProof]; exact isClam_compileRawMor d u
    | d, .fib2 _ _ _ _ _ _ _ v _ => by
      simp only [compileRawProof]; exact isClam_compileRawMor d v
    | d, .fibUnique _ _ S _ _ _ a _ p₁ p₂ => by
      simp only [compileRawProof]
      cases S with
      | top =>
        by_cases h : (isExtEq p₁ && isExtEq p₂) = true
        · simp only [h, ↓reduceIte]
          exact isClam_compileRawMor (d || isDiscrete _) a
        · simp [h]
      | nat | omega | fib _ _ _ _ _ | exp _ _ => exact ⟨_, rfl⟩
    | d, .curryEval _ _ _ f _ => by
      simp only [compileRawProof]; exact isClam_compileRawMor d f
    | d, .curryUnique _ _ Z _ _ _ p => by
      simp only [compileRawProof]
      cases isExtEq p <;> cases Z <;> first | exact ⟨_, rfl⟩ | (cases d <;> exact ⟨_, rfl⟩)
    | _, .recZ _ z _ => by
      simp only [compileRawProof]; exact isClam_compileRawMor true z
    | _, .recS X _ _ => by
      cases X with
      | top | nat | fib _ _ _ _ _ | exp _ _ => exact ⟨_, rfl⟩
      | omega => exact ⟨_, rfl⟩
    | _, .recUnique X _ _ f _ _ => by
      cases X with
      | top | omega | fib _ _ _ _ _ | exp _ _ => exact ⟨_, rfl⟩
      | nat => simp only [compileRawProof]; exact isClam_compileRawMor true f
    | _, .chiComm _ _ _ _ => ⟨_, rfl⟩
    | d, .omegaFactor _ Y _ _ => by
      cases Y with
      | top | nat => exact ⟨_, rfl⟩
      | omega | fib _ _ _ _ _ | exp _ _ =>
        simp only [compileRawProof]
        cases d <;> exact ⟨_, rfl⟩
    | _, .chiUnique _ _ _ _ _ _ _ => ⟨_, rfl⟩
    | d, .imIntro E _ _ => by simp only [compileRawProof]; cases (d || isDiscrete E) <;> exact ⟨_, rfl⟩
    | _, .imElim _ _ _ _ _ => ⟨_, rfl⟩
    | _, .imElimParam _ _ _ _ _ _ => ⟨_, rfl⟩
    | d, .imDescParamBeta _ _ _ Z _ f _ => by
      simp only [compileRawProof]
      cases Z with
      | top => exact ⟨_, rfl⟩
      | nat => exact isClam_compileRawMor d f
      | omega | fib _ _ _ _ _ | exp _ _ => cases d <;> exact ⟨_, rfl⟩
    | d, .diagElim Γ X _ t _ _ => by
      cases X with
      | top => exact ⟨_, rfl⟩
      | nat => exact isClam_compileRawMor (d || isDiscrete Γ) t
      | omega | fib _ _ _ _ _ | exp _ _ =>
        simp only [compileRawProof]
        cases (d || isDiscrete Γ) <;> exact ⟨_, rfl⟩
    | _, .acNat _ _ _ _ => ⟨_, rfl⟩
end

theorem eval_of_isClam {e : Expr} (hclam : ∃ b, e = .clam b) :
    ∃ vf, (∀ env, Eval e env vf) ∧ (∀ a out, EvalClosedApp e a out → AppEval vf a out) := by
  rcases hclam with ⟨b, rfl⟩
  refine ⟨.clos b [], fun env => Eval.clam b env, fun a out h => ?_⟩
  rcases h with ⟨vf, hvf, happ⟩
  have heq : vf = .clos b [] := Eval.det (hvf []) (Eval.clam b [])
  subst heq
  exact happ

theorem eval_mkCurrySelf (X : RawOb) (f : RawMor) (env : List Val) :
    Eval (mkCurrySelf X f) env
      (.clos (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit))) []) :=
  Eval.clam _ env

theorem appEval_mkCurrySelf (X : RawOb) (f : RawMor) (vz : Val) :
    AppEval (.clos (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit))) [])
      vz (currySelfVal X f vz) :=
  ⟨_, [], rfl, Eval.lam _ [vz]⟩

theorem eval_mkCurryOffDiag (f : RawMor) (env : List Val) :
    Eval (mkCurryOffDiag f) env
      (.clos (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit))) []) :=
  Eval.clam _ env

theorem appEval_mkCurryOffDiag (f : RawMor) (vz : Val) :
    AppEval (.clos (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit))) [])
      vz (curryOffDiagVal f vz) :=
  ⟨_, [], rfl, Eval.lam _ [vz]⟩

theorem appEval_currySelfVal {Z X Y : RawOb} {f : RawMor}
    (ihF : SoundMorFull (.fib Z X .top (.bang Z) (.bang X)) Y f)
    {z : RawEl Z} {ez : Val} (hz : semOb Z z z ez)
    {a₁ a₂ : RawEl X} {ea : Val} (ha : semOb X a₁ a₂ ea) :
    ∃ eb, AppEval (currySelfVal X f ez) ea eb ∧
      semOb Y (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z, a₁, .unit))
              (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z, a₂, .unit)) eb := by
  have hpair : semOb (.fib Z X .top (.bang Z) (.bang X))
      (z, a₁, .unit) (z, a₂, .unit) (Val.tuple4 ez ea .unit .unit) := by
    rw [semOb_fib]
    exact ⟨ez, ea, rfl, hz, ha, by simp, by simp⟩
  have hdisc : isDiscrete X = true → (z, a₁, Val.unit) = (z, a₂, Val.unit) := by
    intro hdx
    have haeq := diag_or_discrete (diag := false) (fun hc => Bool.noConfusion hc) ha hdx
    subst haeq
    rfl
  rcases ihF (isDiscrete X) (z, a₁, .unit) (z, a₂, .unit) (Val.tuple4 ez ea .unit .unit)
      hdisc hpair with ⟨eb, hev, hY⟩
  exact ⟨eb, ⟨_, [ez], rfl,
    Eval.app_closed hev (Eval.tuple4 (Eval.var rfl) (Eval.var rfl) (Eval.unit _) (Eval.unit _))⟩, hY⟩

theorem appEval_curryOffDiagVal {Z X Y : RawOb} {f : RawMor}
    (ihF : SoundMorFull (.fib Z X .top (.bang Z) (.bang X)) Y f)
    {z₁ z₂ : RawEl Z} {ez : Val} (hz : semOb Z z₁ z₂ ez)
    {a₁ a₂ : RawEl X} {ea : Val} (ha : semOb X a₁ a₂ ea) :
    ∃ eb, AppEval (curryOffDiagVal f ez) ea eb ∧
      semOb Y (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z₁, a₁, .unit))
              (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z₂, a₂, .unit)) eb := by
  have hpair : semOb (.fib Z X .top (.bang Z) (.bang X))
      (z₁, a₁, .unit) (z₂, a₂, .unit) (Val.tuple4 ez ea .unit .unit) := by
    rw [semOb_fib]
    exact ⟨ez, ea, rfl, hz, ha, by simp, by simp⟩
  rcases ihF false (z₁, a₁, .unit) (z₂, a₂, .unit) (Val.tuple4 ez ea .unit .unit)
      (fun h => Bool.noConfusion h) hpair with ⟨eb, hev, hY⟩
  exact ⟨eb, ⟨_, [ez], rfl,
    Eval.app_closed hev (Eval.tuple4 (Eval.var rfl) (Eval.var rfl) (Eval.unit _) (Eval.unit _))⟩, hY⟩

theorem sound_wrapFibWitness {S Z : RawOb} {f g : RawMor} {p : RawProof}
    (wfS : WfOb S) (ihP : SoundProofFull Z S f g p)
    {z : RawEl Z} {sz : Val} (hz : semOb Z z z sz) :
    ∃ es, EvalClosedApp (wrapFibWitness S (compileRawProof true p)) sz es ∧
      semOb S (semMor f Z S z) (semMor g Z S z) es := by
  cases wfS with
  | top =>
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    simp only [wrapFibWitness, lazyOmegaOf]
    rcases ihP.soundAt true z z sz (fun _ => rfl) hz with ⟨ep, hev, hom⟩
    rw [semOb_omega] at hom
    rcases hom with ⟨fwd, bwd, hep, hfwd, hbwd⟩
    subst hep
    let b1 := Expr.app (.fst (.app (compileRawProof true p) (.var 1))) (.var 0)
    let b2 := Expr.app (.snd (.app (compileRawProof true p) (.var 1))) (.var 0)
    refine ⟨.pair (.clos b1 [sz]) (.clos b2 [sz]), ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.pair (Eval.lam b1 [sz]) (Eval.lam b2 [sz]))
    · rw [semOb_omega]
      refine ⟨.clos b1 [sz], .clos b2 [sz], rfl, ?_, ?_⟩
      · intro a ha
        rcases hfwd a ha with ⟨b, hab, hb⟩
        exact ⟨b, ⟨b1, [sz], rfl,
          Eval.app (Eval.fst (Eval.app_closed hev (Eval.var (idx := 1) rfl))) (Eval.var rfl) hab⟩, hb⟩
      · intro b hb
        rcases hbwd b hb with ⟨a, hba, ha⟩
        exact ⟨a, ⟨b2, [sz], rfl,
          Eval.app (Eval.snd (Eval.app_closed hev (Eval.var (idx := 1) rfl))) (Eval.var rfl) hba⟩, ha⟩
  | nat | fib _ _ _ _ _ | exp _ _ =>
    exact ihP.soundAt true z z sz (fun _ => rfl) hz

theorem sound_compExpr {X Y Z : RawOb} {f g : RawMor} {cf cg : Expr}
    (wfF : WfMor f Y Z) (wfG : WfMor g X Y)
    {x₁ x₂ : RawEl X} {e : Val} (hx : semOb X x₁ x₂ e)
    (hg : ∃ e₁, EvalClosedApp cg e e₁ ∧ semOb Y (semMor g X Y x₁) (semMor g X Y x₂) e₁)
    (hf : ∀ e₁, semOb Y (semMor g X Y x₁) (semMor g X Y x₂) e₁ →
      ∃ e₂, EvalClosedApp cf e₁ e₂ ∧
        semOb Z (semMor f Y Z (semMor g X Y x₁)) (semMor f Y Z (semMor g X Y x₂)) e₂) :
    ∃ e₂, EvalClosedApp (compExpr f g cf cg) e e₂ ∧
      semOb Z (semMor f Y Z (semMor g X Y x₁)) (semMor f Y Z (semMor g X Y x₂)) e₂ := by
  unfold compExpr
  by_cases h1 : isRawId f = true
  · simp only [h1, ↓reduceIte]
    rcases isRawId_eq h1 with ⟨X₀, rfl⟩
    cases wfF
    rcases hg with ⟨e₁, he₁, hy⟩
    refine ⟨e₁, he₁, ?_⟩
    simpa [semMor_id] using hy
  · by_cases h2 : isRawId g = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rcases isRawId_eq h2 with ⟨X₀, rfl⟩
      cases wfG
      exact hf e (by simpa [semMor_id] using hx)
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rcases hg with ⟨e₁, he₁, hy⟩
      rcases hf e₁ hy with ⟨e₂, he₂, hz⟩
      exact ⟨e₂, EvalClosedApp.of_clam (Eval.app_closed he₂ (Eval.app_closed he₁ (Eval.var rfl))), hz⟩

theorem sound_compExprL {Y Z : RawOb} {f : RawMor} {cf cg : Expr}
    (wfF : WfMor f Y Z)
    {y₁ y₂ : RawEl Y} {e : Val}
    (hg : ∃ e₁, EvalClosedApp cg e e₁ ∧ semOb Y y₁ y₂ e₁)
    (hf : ∀ e₁, semOb Y y₁ y₂ e₁ →
      ∃ e₂, EvalClosedApp cf e₁ e₂ ∧ semOb Z (semMor f Y Z y₁) (semMor f Y Z y₂) e₂) :
    ∃ e₂, EvalClosedApp (compExprL f cf cg) e e₂ ∧
      semOb Z (semMor f Y Z y₁) (semMor f Y Z y₂) e₂ := by
  unfold compExprL
  by_cases h1 : isRawId f = true
  · simp only [h1, ↓reduceIte]
    rcases isRawId_eq h1 with ⟨X₀, rfl⟩
    cases wfF
    rcases hg with ⟨e₁, he₁, hy⟩
    refine ⟨e₁, he₁, ?_⟩
    simpa [semMor_id] using hy
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rcases hg with ⟨e₁, he₁, hy⟩
    rcases hf e₁ hy with ⟨e₂, he₂, hz⟩
    exact ⟨e₂, EvalClosedApp.of_clam (Eval.app_closed he₂ (Eval.app_closed he₁ (Eval.var rfl))), hz⟩

theorem sound_compExprR {X Y : RawOb} {g : RawMor} {cf cg : Expr}
    (wfG : WfMor g X Y)
    {x₁ x₂ : RawEl X} {e : Val} (hx : semOb X x₁ x₂ e)
    (hg : ∃ e₁, EvalClosedApp cg e e₁ ∧ semOb Y (semMor g X Y x₁) (semMor g X Y x₂) e₁)
    {P : Val → Prop}
    (hf : ∀ e₁, semOb Y (semMor g X Y x₁) (semMor g X Y x₂) e₁ → ∃ e₂, EvalClosedApp cf e₁ e₂ ∧ P e₂) :
    ∃ e₂, EvalClosedApp (compExprR g cf cg) e e₂ ∧ P e₂ := by
  unfold compExprR
  by_cases h1 : isRawId g = true
  · simp only [h1, ↓reduceIte]
    rcases isRawId_eq h1 with ⟨X₀, rfl⟩
    cases wfG
    exact hf e (by simpa [semMor_id] using hx)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rcases hg with ⟨e₁, he₁, hy⟩
    rcases hf e₁ hy with ⟨e₂, he₂, hp⟩
    exact ⟨e₂, EvalClosedApp.of_clam (Eval.app_closed he₂ (Eval.app_closed he₁ (Eval.var rfl))), hp⟩

theorem eval_snd_app_gen {expr argExpr : Expr} {env : List Val} {es arg out : Val}
    (he : Eval expr env es) (ha : Eval argExpr env arg)
    (hsnd : SndAppEval es arg out) :
    Eval (.app (.snd expr) argExpr) env out := by
  rcases hsnd with ⟨vf, vb, rfl, b, benv, rfl, hev⟩
  exact Eval.app (Eval.snd he) ha ⟨b, benv, rfl, hev⟩

theorem eval_fst_app_gen {expr argExpr : Expr} {env : List Val} {fwd bwd arg out : Val}
    (he : Eval expr env (.pair fwd bwd)) (ha : Eval argExpr env arg)
    (happ : AppEval fwd arg out) :
    Eval (.app (.fst expr) argExpr) env out :=
  Eval.app (Eval.fst he) ha happ

theorem sound_compileDiagEqProj {X Y : RawOb} {f h : RawMor}
    (wfX : WfOb X) (wfF : WfMor f X Y) (wfH : WfMor h X Y)
    (hm : matchDiagEqProj X f h = true) :
    ∀ diag (x₁ x₂ : RawEl X) (e : Val),
      (diag = true → x₁ = x₂) → semOb X x₁ x₂ e →
      ∃ e', EvalClosedApp (compileDiagEqProj (diag || isDiscrete X) Y) e e' ∧
        semOb Y (semMor f X Y x₁) (semMor h X Y x₂) e' := by
  unfold matchDiagEqProj at hm
  simp only [Bool.and_eq_true] at hm
  rcases hm with ⟨⟨hcompEq, hfPi⟩, hhPi⟩
  rcases isRawCompEqOp_eq hcompEq with
    ⟨A, B, f₀, g₀, cX, pA, pB, bf₀, bg₀, dX, dY, dZ, b₁, b₂, i₁, i₂, dp, mono, rfl⟩
  rcases isRawFstCompPi1_eq hfPi with
    ⟨X₁, Y₁, Z₁, A₁, B₁, S₁, u₁, v₁, A₂, B₂, S₂, u₂, v₂, rfl⟩
  rcases isRawSndCompPi1_eq hhPi with
    ⟨X₂, Y₂, Z₂, A₃, B₃, S₃, u₃, v₃, A₄, B₄, S₄, u₄, v₄, rfl⟩
  cases wfF with
  | comp wfF₁ wfF₂ =>
    cases wfF₂ with
    | pi1 _ _ =>
      cases wfF₁ with
      | pi1 _ _ =>
        cases wfH with
        | comp wfH₁ wfH₂ =>
          cases wfH₂ with
          | pi1 _ _ =>
            cases wfH₁ with
            | pi2 _ _ =>
              cases wfX with
              | fib _ _ _ wfChi _ =>
                cases wfChi with
                | chi wfDiag _ =>
                  cases wfDiag with
                  | fib _ _ wfId1 wfId2 _ =>
                    cases wfId1
                    cases wfId2
                    intro diag ⟨⟨a₁, b₁', ep₁⟩, ⟨⟩, es₁⟩ ⟨⟨a₂, b₂', ep₂⟩, ⟨⟩, es₂⟩ e hdiag hx
                    simp only [isDiscrete, Bool.or_false]
                    rw [semOb_fib] at hx
                    rcases hx with ⟨ea, eb, rfl, hea, _, hes₁, _⟩
                    simp only [semMor_true] at hes₁
                    rw [semOb_fib] at hea
                    rcases hea with ⟨eaA, eaB, rfl, heaA, heaB, _, _⟩
                    rw [semOb_omega] at hes₁
                    rcases hes₁ with ⟨fwd₁, bwd₁, hes₁Eq, _, hbwd₁⟩
                    rcases hbwd₁ .unit trivial with ⟨vw, hvwApp, hvwSem⟩
                    have hvwSnd : SndAppEval es₁ .unit vw := by
                      rcases hvwApp with ⟨b, env, rfl, hev⟩
                      exact ⟨fwd₁, .clos b env, hes₁Eq, b, env, rfl, hev⟩
                    rw [semMor_chi] at hvwSem
                    rcases hvwSem with ⟨c, vc, ef_pair, rfl, hvc, hef⟩
                    rw [semMor_fib] at hef
                    rw [semOb_fib] at hef
                    rcases hef with ⟨ecA, ecB, hefEq, hecA, hecB, _, _⟩
                    simp only [semMor_id] at hecA hecB
                    simp only [semMor_comp, semMor_pi1_gen, semMor_pi2_gen]
                    cases Y with
                    | top =>
                      cases a₁; cases b₂'
                      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
                    | nat =>
                      rw [semOb_nat] at heaA heaB hecA hecB
                      refine ⟨eaA, EvalClosedApp.of_clam (Eval.fst4 (Eval.fst4 (Eval.var rfl))), ?_⟩
                      rw [semOb_nat]
                      exact ⟨(hecA.1.symm.trans hecB.1).trans heaB.1, heaA.2⟩
                    | omega | fib _ _ _ _ _ | exp _ _ =>
                      cases diag with
                      | true =>
                        have hxy := hdiag rfl
                        have hbEq : b₁' = b₂' := by cases hxy; rfl
                        subst hbEq
                        rcases (perOps_sound _).sym_sound hecA with ⟨ecAs, hecAs, hcAs⟩
                        rcases (perOps_sound _).trans_sound hcAs hecB with ⟨e', he', he'Sem⟩
                        refine ⟨e', ?_, he'Sem⟩
                        refine EvalClosedApp.of_clam
                          (Eval.letE (eval_snd_app_gen
                              (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hvwSnd) ?_)
                        subst hefEq
                        exact Eval.app2_closed he'
                          (Eval.app_closed hecAs (Eval.fst4 (Eval.snd (Eval.var rfl))))
                          (Eval.snd4 (Eval.snd (Eval.var rfl)))
                      | false =>
                        rcases (perOps_sound _).sym_sound hecA with ⟨ecAs, hecAs, hcAs⟩
                        rcases (perOps_sound _).trans_sound hecB heaB with ⟨ecB2, hecB2, hcB2⟩
                        rcases (perOps_sound _).trans_sound hcAs hcB2 with ⟨e', he', he'Sem⟩
                        refine ⟨e', ?_, he'Sem⟩
                        refine EvalClosedApp.of_clam
                          (Eval.letE (eval_snd_app_gen
                              (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hvwSnd) ?_)
                        subst hefEq
                        exact Eval.app2_closed he'
                          (Eval.app_closed hecAs (Eval.fst4 (Eval.snd (Eval.var rfl))))
                          (Eval.app2_closed hecB2
                            (Eval.snd4 (Eval.snd (Eval.var rfl)))
                            (Eval.snd4 (Eval.fst4 (Eval.var (idx := 1) rfl))))

-- ============================================================
-- Accelerated Nat arithmetic semantics and soundness
-- ============================================================

private theorem natSqrtBits_spec (n : Nat) :
    ∀ k r, r * r ≤ n → n < (r + 2 ^ k) * (r + 2 ^ k) →
      let res := natSqrtBits n k r
      res * res ≤ n ∧ n < (res + 1) * (res + 1)
  | 0, r, hlo, hhi => by
    simp only [natSqrtBits, Nat.pow_zero] at hhi ⊢
    exact ⟨hlo, hhi⟩
  | k + 1, r, hlo, hhi => by
    dsimp only [natSqrtBits]
    have hShift : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hPow : r + 2 ^ k + 2 ^ k = r + 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    by_cases hle : (r + (1 <<< k)) * (r + (1 <<< k)) ≤ n
    · rw [if_pos hle]
      apply natSqrtBits_spec n k (r + (1 <<< k)) hle
      rw [hShift, hPow]
      exact hhi
    · rw [if_neg hle]
      apply natSqrtBits_spec n k r hlo
      rw [← hShift]
      exact Nat.lt_of_not_ge hle

theorem natSqrtVal_spec (n : Nat) :
    natSqrtVal n * natSqrtVal n ≤ n ∧ n < (natSqrtVal n + 1) * (natSqrtVal n + 1) := by
  unfold natSqrtVal
  apply natSqrtBits_spec n (n.log2 / 2 + 1) 0 (Nat.zero_le n)
  simp only [Nat.zero_add]
  have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ ((n.log2 / 2 + 1) + (n.log2 / 2 + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le h1 h2

theorem natSqrt_unique {n r₁ r₂ : Nat}
    (h₁ : r₁ * r₁ ≤ n ∧ n < (r₁ + 1) * (r₁ + 1))
    (h₂ : r₂ * r₂ ≤ n ∧ n < (r₂ + 1) * (r₂ + 1)) : r₁ = r₂ := by
  rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hle : r₁ + 1 ≤ r₂ := hlt
    have hsq : (r₁ + 1) * (r₁ + 1) ≤ r₂ * r₂ := Nat.mul_le_mul hle hle
    omega
  · exact heq
  · have hle : r₂ + 1 ≤ r₁ := hgt
    have hsq : (r₂ + 1) * (r₂ + 1) ≤ r₁ * r₁ := Nat.mul_le_mul hle hle
    omega

private theorem div_mod_unique {m d q₁ r₁ q₂ r₂ : Nat} (_hd : 0 < d)
    (h₁ : d * q₁ + r₁ = m) (hr₁ : r₁ < d)
    (h₂ : d * q₂ + r₂ = m) (hr₂ : r₂ < d) : q₁ = q₂ ∧ r₁ = r₂ := by
  rcases Nat.lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · have hle : d * (q₁ + 1) ≤ d * q₂ := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ] at hle
    omega
  · subst heq; exact ⟨rfl, by omega⟩
  · have hle : d * (q₂ + 1) ≤ d * q₁ := Nat.mul_le_mul_left d hgt
    rw [Nat.mul_succ] at hle
    omega

private theorem semMor_matchRawNumeral : ∀ {g : RawMor} {n : Nat},
    matchRawNumeral g = some n → semMor g .top .nat () = n
  | .zero, n, h => by cases h; exact semMor_zero
  | .comp X Y Z f g, n, h => by
    dsimp only [matchRawNumeral] at h
    by_cases hc : (rawObEq X .top && rawObEq Y .nat && rawObEq Z .nat && rawMorEq f .suc) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨hXeq, hYeq⟩, hZeq⟩, hfeq⟩
      have hX := rawObEq_eq hXeq
      have hY := rawObEq_eq hYeq
      have hZ := rawObEq_eq hZeq
      have hf := rawMorEq_eq hfeq
      subst hX hY hZ hf
      cases hm : matchRawNumeral g with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h; cases h
        simp only [semMor_comp, semMor_suc]
        exact congrArg (· + 1) (semMor_matchRawNumeral hm)
    · simp [hc] at h
  | .id _, _, h | .bang _, _, h | .pi1 _ _ _ _ _, _, h | .pi2 _ _ _ _ _, _, h
  | .fib _ _ _ _ _ _ _ _ _, _, h | .eval _ _, _, h | .curry _ _ _ _, _, h
  | .suc, _, h | .natRec _ _ _, _, h | .true, _, h | .chi _ _ _ _, _, h
  | .omega _ _ _ _, _, h | .im _ _ _, _, h | .imDescParam _ _ _ _ _ _ _, _, h => by
      simp [matchRawNumeral] at h

private theorem semMor_comp_of {X Y Z : Ob} (X' Z' : RawOb) (f : Y ⟶ Z) (g : X ⟶ Y) (x : RawEl X') :
    semMor (f ∘ g).raw X' Z' x = semMor f.raw Y.raw Z' (semMor g.raw X' Y.raw x) := by
  change semMor (.comp X.raw Y.raw Z.raw f.raw g.raw) X' Z' x = _
  exact semMor_comp _ _ _ _ _ _ _ _

private theorem semMor_zero_ob :
    semMor Mor.zero.raw Ob.top.raw Ob.nat.raw () = (0 : Nat) :=
  semMor_zero

private theorem semMor_suc_ob (n : Nat) :
    semMor Mor.suc.raw Ob.nat.raw Ob.nat.raw n = n + 1 :=
  semMor_suc n

private theorem semMor_bang_of {X : Ob} (X' : RawOb) (x : RawEl X') :
    semMor (Mor.bang X).raw X' Ob.top.raw x = () :=
  semMor_bang X.raw X' x

private theorem semMor_fst_raw {A B : Ob} (p : RawEl (A ×ₜ B).raw) :
    semMor (Mor.fst : (A ×ₜ B) ⟶ A).raw (A ×ₜ B).raw A.raw p = p.1 := by
  rcases p with ⟨a, b, es⟩
  change semMor (.pi1 A.raw B.raw .top (.bang A.raw) (.bang B.raw))
    (.fib A.raw B.raw .top (.bang A.raw) (.bang B.raw)) A.raw (a, b, es) = a
  exact semMor_pi1 _ _ _ _ _ a b es

private theorem semMor_snd_raw {A B : Ob} (p : RawEl (A ×ₜ B).raw) :
    semMor (Mor.snd : (A ×ₜ B) ⟶ B).raw (A ×ₜ B).raw B.raw p = p.2.1 := by
  rcases p with ⟨a, b, es⟩
  change semMor (.pi2 A.raw B.raw .top (.bang A.raw) (.bang B.raw))
    (.fib A.raw B.raw .top (.bang A.raw) (.bang B.raw)) B.raw (a, b, es) = b
  exact semMor_pi2 _ _ _ _ _ a b es

private theorem semMor_pair_fst {Z A B : Ob} {Z' : RawOb} (u : Z ⟶ A) (v : Z ⟶ B) (z : RawEl Z') :
    (semMor (Mor.pair u v).raw Z' (A ×ₜ B).raw z).1 = semMor u.raw Z' A.raw z := by
  change (semMor (.fib A.raw B.raw .top Z.raw (.bang A.raw) (.bang B.raw) u.raw v.raw _)
    Z' (.fib A.raw B.raw .top (.bang A.raw) (.bang B.raw)) z).1 = _
  conv => lhs; unfold semMor
  split <;> rfl

private theorem semMor_pair_snd {Z A B : Ob} {Z' : RawOb} (u : Z ⟶ A) (v : Z ⟶ B) (z : RawEl Z') :
    (semMor (Mor.pair u v).raw Z' (A ×ₜ B).raw z).2.1 = semMor v.raw Z' B.raw z := by
  change (semMor (.fib A.raw B.raw .top Z.raw (.bang A.raw) (.bang B.raw) u.raw v.raw _)
    Z' (.fib A.raw B.raw .top (.bang A.raw) (.bang B.raw)) z).2.1 = _
  conv => lhs; unfold semMor
  split <;> rfl

private theorem semMor_pair_fst_fib {Z A B : Ob} {Z' : RawOb} (u : Z ⟶ A) (v : Z ⟶ B) (z : RawEl Z') :
    (semMor (Mor.pair u v).raw Z' (Ob.fib (Mor.bang A) (Mor.bang B)).raw z).1 = semMor u.raw Z' A.raw z :=
  semMor_pair_fst u v z

private theorem semMor_pair_snd_fib {Z A B : Ob} {Z' : RawOb} (u : Z ⟶ A) (v : Z ⟶ B) (z : RawEl Z') :
    (semMor (Mor.pair u v).raw Z' (Ob.fib (Mor.bang A) (Mor.bang B)).raw z).2.1 = semMor v.raw Z' B.raw z :=
  semMor_pair_snd u v z

private theorem semMor_eval_fib {X Y : Ob} (p : RawEl (Ob.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X)).raw) :
    semMor (Mor.eval : Ob.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X) ⟶ Y).raw
      (Ob.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X)).raw Y.raw p = p.1.1 p.2.1 := by
  rcases p with ⟨⟨fn, vf⟩, a, es⟩
  change semMor (.eval X.raw Y.raw)
    (.fib (.exp Y.raw X.raw) X.raw .top (.bang (.exp Y.raw X.raw)) (.bang X.raw)) Y.raw ((fn, vf), a, es) = fn a
  exact semMor_eval _ _ _ _ _ _ _ _

private theorem semMor_eval_pair {X Y : Ob} (p : RawEl ((Y ^ₜ X) ×ₜ X).raw) :
    semMor (Mor.eval : ((Y ^ₜ X) ×ₜ X) ⟶ Y).raw ((Y ^ₜ X) ×ₜ X).raw Y.raw p = p.1.1 p.2.1 :=
  semMor_eval_fib p

private theorem semMor_curry_app {C A B : Ob} (f : (C ×ₜ A) ⟶ B)
    (z : RawEl C.raw) (a : RawEl A.raw) :
    (semMor (Mor.curry f).raw C.raw (B ^ₜ A).raw z).1 a =
      semMor f.raw (C ×ₜ A).raw B.raw (z, a, .unit) := by
  change (semMor (.curry A.raw B.raw C.raw f.raw) C.raw (.exp B.raw A.raw) z).1 a = _
  rw [semMor_curry]; rfl

private theorem semMor_uncurry_ob {C A B : Ob} (g : C ⟶ (B ^ₜ A)) (p : RawEl (C ×ₜ A).raw) :
    semMor (Mor.uncurry g).raw (C ×ₜ A).raw B.raw p =
      (semMor g.raw C.raw (B ^ₜ A).raw p.1).1 p.2.1 := by
  dsimp only [Mor.uncurry]
  rw [semMor_comp_of, semMor_eval_fib, semMor_pair_fst_fib, semMor_pair_snd_fib,
      semMor_comp_of, semMor_fst_raw, semMor_snd_raw]

private theorem semMor_natRec_zero {X : Ob} (z : Ob.top ⟶ X) (s : X ⟶ X) :
    semMor (Mor.natRec z s).raw Ob.nat.raw X.raw (0 : Nat) = semMor z.raw Ob.top.raw X.raw () := by
  change semMor (.natRec X.raw z.raw s.raw) .nat X.raw (0 : Nat) = _
  rw [semMor_natRec]; rfl

private theorem semMor_natRec_succ {X : Ob} (z : Ob.top ⟶ X) (s : X ⟶ X) (n : Nat) :
    semMor (Mor.natRec z s).raw Ob.nat.raw X.raw (n + 1 : Nat) =
      semMor s.raw X.raw X.raw (semMor (Mor.natRec z s).raw Ob.nat.raw X.raw n) := by
  change semMor (.natRec X.raw z.raw s.raw) .nat X.raw (n + 1 : Nat) =
    semMor s.raw X.raw X.raw (semMor (.natRec X.raw z.raw s.raw) .nat X.raw n)
  rw [semMor_natRec, semMor_natRec]

private theorem semMor_addCurried (a b : Nat) :
    (semMor addCurried.raw Ob.nat.raw (Ob.nat ^ₜ Ob.nat).raw a).1 b = a + b := by
  induction a generalizing b with
  | zero =>
    have hRec : addCurried = Mor.natRec (Mor.curry Mor.snd) (Mor.curry (Mor.suc ∘ Mor.eval)) := rfl
    rw [hRec, semMor_natRec_zero, semMor_curry_app, semMor_snd_raw]
    exact (Nat.zero_add b).symm
  | succ a ih =>
    have hRec : addCurried = Mor.natRec (Mor.curry Mor.snd) (Mor.curry (Mor.suc ∘ Mor.eval)) := rfl
    rw [hRec, semMor_natRec_succ, ← hRec, semMor_curry_app, semMor_comp_of,
        semMor_eval_pair, semMor_suc_ob]
    dsimp only
    rw [ih b]
    exact Nat.add_right_comm a b 1

private theorem semMor_add_ob (p : Nat × Nat × Val) :
    semMor add.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw p = p.1 + p.2.1 := by
  dsimp only [add]
  rw [semMor_uncurry_ob]
  exact semMor_addCurried p.1 p.2.1

private theorem semMor_add_comp {X : Ob} (X' : RawOb) (a b : X ⟶ Ob.nat) (x : RawEl X') :
    semMor (add ∘ Mor.pair a b).raw X' Ob.nat.raw x =
      Nat.add (semMor a.raw X' Ob.nat.raw x) (semMor b.raw X' Ob.nat.raw x) := by
  rw [semMor_comp_of, semMor_add_ob (semMor (Mor.pair a b).raw X' (Ob.nat ×ₜ Ob.nat).raw x),
      semMor_pair_fst, semMor_pair_snd]
  rfl

theorem semMor_add (a b : Nat) (es : Val) :
    semMor add.raw (Ob.nat ×ₜ Ob.nat).raw .nat (a, b, es) = a + b :=
  semMor_add_ob (a, b, es)

private theorem semMor_mulCurried (a b : Nat) :
    (semMor mulCurried.raw Ob.nat.raw (Ob.nat ^ₜ Ob.nat).raw a).1 b = a * b := by
  induction a generalizing b with
  | zero =>
    have hRec : mulCurried = Mor.natRec (Mor.curry (Mor.zero ∘ Mor.fst)) (Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd)) := rfl
    rw [hRec, semMor_natRec_zero, semMor_curry_app, semMor_comp_of, semMor_fst_raw, semMor_zero_ob]
    exact (Nat.zero_mul b).symm
  | succ a ih =>
    have hRec : mulCurried = Mor.natRec (Mor.curry (Mor.zero ∘ Mor.fst)) (Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd)) := rfl
    rw [hRec, semMor_natRec_succ, ← hRec, semMor_curry_app, semMor_add_comp,
        semMor_eval_pair, semMor_snd_raw]
    dsimp only
    rw [ih b, Nat.succ_mul]
    rfl

private theorem semMor_mul_ob (p : Nat × Nat × Val) :
    semMor mul.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw p = p.1 * p.2.1 := by
  dsimp only [mul]
  rw [semMor_uncurry_ob]
  exact semMor_mulCurried p.1 p.2.1

private theorem semMor_mul_comp {X : Ob} (X' : RawOb) (a b : X ⟶ Ob.nat) (x : RawEl X') :
    semMor (mul ∘ Mor.pair a b).raw X' Ob.nat.raw x =
      Nat.mul (semMor a.raw X' Ob.nat.raw x) (semMor b.raw X' Ob.nat.raw x) := by
  rw [semMor_comp_of, semMor_mul_ob (semMor (Mor.pair a b).raw X' (Ob.nat ×ₜ Ob.nat).raw x),
      semMor_pair_fst, semMor_pair_snd]
  rfl

theorem semMor_mul (a b : Nat) (es : Val) :
    semMor mul.raw (Ob.nat ×ₜ Ob.nat).raw .nat (a, b, es) = a * b :=
  semMor_mul_ob (a, b, es)

private theorem semMor_predPair (n : Nat) :
    let p : Nat × Nat × Val := semMor predPair.raw Ob.nat.raw (Ob.nat ×ₜ Ob.nat).raw n
    p.1 = n - 1 ∧ p.2.1 = n := by
  induction n with
  | zero =>
    dsimp only
    have hRec : predPair = Mor.natRec (Mor.pair Mor.zero Mor.zero) stepPred := rfl
    rw [hRec, semMor_natRec_zero, semMor_pair_fst, semMor_pair_snd, semMor_zero_ob]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    have hRec : predPair = Mor.natRec (Mor.pair Mor.zero Mor.zero) stepPred := rfl
    rw [hRec, semMor_natRec_succ, ← hRec]
    dsimp only [stepPred]
    rw [semMor_pair_fst, semMor_pair_snd, semMor_snd_raw, semMor_comp_of, semMor_snd_raw,
        semMor_suc_ob, ih.2]
    exact ⟨rfl, rfl⟩

private theorem semMor_predRaw_ob (n : Nat) :
    semMor predRaw.raw Ob.nat.raw Ob.nat.raw n = n - 1 := by
  dsimp only [predRaw]
  rw [semMor_comp_of, semMor_fst_raw]
  exact (semMor_predPair n).1

theorem semMor_predRaw (n : Nat) :
    semMor predRaw.raw .nat .nat n = n - 1 :=
  semMor_predRaw_ob n

private theorem semMor_monusRevCurried (n m : Nat) :
    (semMor monusRevCurried.raw Ob.nat.raw (Ob.nat ^ₜ Ob.nat).raw n).1 m = m - n := by
  induction n generalizing m with
  | zero =>
    have hRec : monusRevCurried = Mor.natRec (Mor.curry Mor.snd) (Mor.curry (predRaw ∘ Mor.eval)) := rfl
    rw [hRec, semMor_natRec_zero, semMor_curry_app, semMor_snd_raw]
    exact (Nat.sub_zero m).symm
  | succ n ih =>
    have hRec : monusRevCurried = Mor.natRec (Mor.curry Mor.snd) (Mor.curry (predRaw ∘ Mor.eval)) := rfl
    rw [hRec, semMor_natRec_succ, ← hRec, semMor_curry_app, semMor_comp_of,
        semMor_eval_pair, semMor_predRaw_ob]
    dsimp only
    rw [ih m, Nat.sub_succ]
    rfl

private theorem semMor_monus_ob (p : Nat × Nat × Val) :
    semMor monus.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw p = p.1 - p.2.1 := by
  dsimp only [monus, monusRev]
  rw [semMor_comp_of, semMor_uncurry_ob, semMor_pair_fst, semMor_pair_snd,
      semMor_snd_raw, semMor_fst_raw]
  exact semMor_monusRevCurried p.2.1 p.1

private theorem semMor_monus_comp {X : Ob} (X' : RawOb) (a b : X ⟶ Ob.nat) (x : RawEl X') :
    semMor (monus ∘ Mor.pair a b).raw X' Ob.nat.raw x =
      Nat.sub (semMor a.raw X' Ob.nat.raw x) (semMor b.raw X' Ob.nat.raw x) := by
  rw [semMor_comp_of, semMor_monus_ob (semMor (Mor.pair a b).raw X' (Ob.nat ×ₜ Ob.nat).raw x),
      semMor_pair_fst, semMor_pair_snd]
  rfl

theorem semMor_monus (a b : Nat) (es : Val) :
    semMor monus.raw (Ob.nat ×ₜ Ob.nat).raw .nat (a, b, es) = a - b :=
  semMor_monus_ob (a, b, es)

private theorem semMor_condNatCurried (k : Nat) (p : Nat × Nat × Val) :
    (semMor condNatCurried.raw Ob.nat.raw (Ob.nat ^ₜ (Ob.nat ×ₜ Ob.nat)).raw k).1 p =
      cond (Nat.beq k 0) p.1 p.2.1 := by
  cases k with
  | zero =>
    have hRec : condNatCurried = Mor.natRec (Mor.curry (Mor.fst ∘ Mor.snd)) (Mor.curry (Mor.snd ∘ Mor.snd)) := rfl
    rw [hRec, semMor_natRec_zero, semMor_curry_app, semMor_comp_of, semMor_snd_raw, semMor_fst_raw]
    rfl
  | succ k =>
    have hRec : condNatCurried = Mor.natRec (Mor.curry (Mor.fst ∘ Mor.snd)) (Mor.curry (Mor.snd ∘ Mor.snd)) := rfl
    rw [hRec, semMor_natRec_succ, ← hRec, semMor_curry_app, semMor_comp_of, semMor_snd_raw, semMor_snd_raw]
    rfl

private theorem semMor_condNat_ob (p : Nat × (Nat × Nat × Val) × Val) :
    semMor condNat.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw Ob.nat.raw p =
      cond (Nat.beq p.1 0) p.2.1.1 p.2.1.2.1 := by
  dsimp only [condNat]
  rw [semMor_uncurry_ob]
  exact semMor_condNatCurried p.1 p.2.1

private theorem semMor_condNat_comp {X : Ob} (X' : RawOb)
    (k : X ⟶ Ob.nat) (ab : X ⟶ (Ob.nat ×ₜ Ob.nat)) (x : RawEl X') :
    semMor (condNat ∘ Mor.pair k ab).raw X' Ob.nat.raw x =
      cond (Nat.beq (semMor k.raw X' Ob.nat.raw x) 0)
        (semMor ab.raw X' (Ob.nat ×ₜ Ob.nat).raw x).1
        (semMor ab.raw X' (Ob.nat ×ₜ Ob.nat).raw x).2.1 := by
  rw [semMor_comp_of, semMor_condNat_ob (semMor (Mor.pair k ab).raw X' (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw x),
      semMor_pair_fst, semMor_pair_snd]
  rfl

theorem semMor_condNat (k a b : Nat) (es₁ es₂ : Val) :
    semMor condNat.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw .nat (k, (a, b, es₁), es₂) =
      if k == 0 then a else b := by
  have h := semMor_condNat_ob (k, (a, b, es₁), es₂)
  cases k <;> simpa [Nat.beq] using h

private theorem semMor_eqBoolNat_ob (a b : Nat) (es : Val) :
    semMor eqBoolNat.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw (a, b, es) =
      if a == b then (1 : Nat) else (0 : Nat) := by
  let kMor : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := add ∘ Mor.pair monus (monus ∘ Mor.pair Mor.snd Mor.fst)
  let abMor : (Ob.nat ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) :=
    Mor.pair (Mor.numeral 1) Mor.zero ∘ Mor.bang (Ob.nat ×ₜ Ob.nat)
  have hk : semMor kMor.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw (a, b, es) = (a - b) + (b - a) := by
    dsimp only [kMor]
    rw [semMor_add_comp]
    exact congr (congrArg Nat.add (semMor_monus_ob (a, b, es)))
      (by rw [semMor_monus_comp, semMor_snd_raw, semMor_fst_raw]; rfl)
  have hab1 : (semMor abMor.raw (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw (a, b, es)).1 = (1 : Nat) := by
    dsimp only [abMor]
    rw [semMor_comp_of, semMor_pair_fst, semMor_bang_of]
    dsimp only [Mor.numeral]
    rw [semMor_comp_of, semMor_suc_ob, semMor_zero_ob]
    rfl
  have hab2 : (semMor abMor.raw (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw (a, b, es)).2.1 = (0 : Nat) := by
    dsimp only [abMor]
    rw [semMor_comp_of, semMor_pair_snd, semMor_bang_of, semMor_zero_ob]
  change semMor (condNat ∘ Mor.pair kMor abMor).raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw (a, b, es) = _
  rw [semMor_condNat_comp, hk, hab1, hab2]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (a == b) = false := Bool.eq_false_iff.mpr (fun h => hab (eq_of_beq h))
    have hpos : (a - b) + (b - a) ≠ 0 := by omega
    have hbeq : Nat.beq ((a - b) + (b - a)) 0 = false := by
      cases h : (a - b) + (b - a) with
      | zero => exact absurd h hpos
      | succ _ => rfl
    rw [hbeq, hne]; rfl

theorem semMor_eqBoolNat (a b : Nat) (es : Val) :
    semMor eqBoolNat.raw (Ob.nat ×ₜ Ob.nat).raw .nat (a, b, es) =
      if a == b then 1 else 0 :=
  semMor_eqBoolNat_ob a b es

private theorem semMor_divModSuccCurried (d' m : Nat) :
    let p : Nat × Nat × Val := (semMor divModSuccCurried.raw Ob.nat.raw ((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat).raw m).1 d'
    p.1 = m / (d' + 1) ∧ p.2.1 = m % (d' + 1) := by
  induction m with
  | zero =>
    dsimp only
    have hRec : divModSuccCurried = Mor.natRec
        (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)))
        (Mor.curry (Mor.pair
          (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
            (Mor.pair (Mor.suc ∘ (Mor.fst ∘ Mor.eval)) (Mor.fst ∘ Mor.eval)))
          (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
            (Mor.pair (Mor.zero ∘ Mor.bang _) (Mor.suc ∘ (Mor.snd ∘ Mor.eval)))))) := rfl
    rw [hRec, semMor_natRec_zero, semMor_curry_app, semMor_comp_of,
        semMor_pair_fst, semMor_pair_snd, semMor_bang_of, semMor_zero_ob]
    exact ⟨(Nat.zero_div _).symm, (Nat.zero_mod _).symm⟩
  | succ m ih =>
    dsimp only at ih ⊢
    have hRec : divModSuccCurried = Mor.natRec
        (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)))
        (Mor.curry (Mor.pair
          (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
            (Mor.pair (Mor.suc ∘ (Mor.fst ∘ Mor.eval)) (Mor.fst ∘ Mor.eval)))
          (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
            (Mor.pair (Mor.zero ∘ Mor.bang _) (Mor.suc ∘ (Mor.snd ∘ Mor.eval)))))) := rfl
    rw [hRec, semMor_natRec_succ, ← hRec, semMor_curry_app]
    let Γ := ((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat) ×ₜ Ob.nat
    let prev := semMor divModSuccCurried.raw Ob.nat.raw ((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat).raw m
    have hev : (semMor (@Mor.eval Ob.nat (Ob.nat ×ₜ Ob.nat)).raw Γ.raw (Ob.nat ×ₜ Ob.nat).raw (prev, d', .unit) : Nat × Nat × Val) =
        prev.1 d' := by
      rw [semMor_eval_pair]
    have hqVal : semMor (Mor.fst ∘ Mor.eval : Γ ⟶ Ob.nat).raw Γ.raw Ob.nat.raw (prev, d', .unit) =
        m / (d' + 1) := by
      rw [semMor_comp_of, semMor_fst_raw, hev]
      exact ih.1
    have hrVal : semMor (Mor.snd ∘ Mor.eval : Γ ⟶ Ob.nat).raw Γ.raw Ob.nat.raw (prev, d', .unit) =
        m % (d' + 1) := by
      rw [semMor_comp_of, semMor_snd_raw, hev]
      exact ih.2
    have hatWrap : semMor (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval) : Γ ⟶ Ob.nat).raw
        Γ.raw Ob.nat.raw (prev, d', .unit) = d' - m % (d' + 1) := by
      rw [semMor_monus_comp, semMor_snd_raw, hrVal]; rfl
    have hnextQ : semMor (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
        (Mor.pair (Mor.suc ∘ (Mor.fst ∘ Mor.eval)) (Mor.fst ∘ Mor.eval)) : Γ ⟶ Ob.nat).raw
        Γ.raw Ob.nat.raw (prev, d', .unit) =
        cond (Nat.beq (d' - m % (d' + 1)) 0) (m / (d' + 1) + 1) (m / (d' + 1)) := by
      rw [semMor_condNat_comp, hatWrap, semMor_pair_fst, semMor_pair_snd,
          semMor_comp_of, semMor_suc_ob, hqVal]
      rfl
    have hnextR : semMor (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
        (Mor.pair (Mor.zero ∘ Mor.bang Γ) (Mor.suc ∘ (Mor.snd ∘ Mor.eval))) : Γ ⟶ Ob.nat).raw
        Γ.raw Ob.nat.raw (prev, d', .unit) =
        cond (Nat.beq (d' - m % (d' + 1)) 0) 0 (m % (d' + 1) + 1) := by
      rw [semMor_condNat_comp, hatWrap, semMor_pair_fst, semMor_pair_snd,
          semMor_comp_of, semMor_bang_of, semMor_zero_ob, semMor_comp_of, semMor_suc_ob, hrVal]
      rfl
    rw [semMor_pair_fst, semMor_pair_snd]
    change semMor (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
        (Mor.pair (Mor.suc ∘ (Mor.fst ∘ Mor.eval)) (Mor.fst ∘ Mor.eval)) : Γ ⟶ Ob.nat).raw
        Γ.raw Ob.nat.raw (prev, d', .unit) = (m + 1) / (d' + 1) ∧
      semMor (condNat ∘ Mor.pair (monus ∘ Mor.pair Mor.snd (Mor.snd ∘ Mor.eval))
        (Mor.pair (Mor.zero ∘ Mor.bang Γ) (Mor.suc ∘ (Mor.snd ∘ Mor.eval))) : Γ ⟶ Ob.nat).raw
        Γ.raw Ob.nat.raw (prev, d', .unit) = (m + 1) % (d' + 1)
    rw [hnextQ, hnextR]
    have hmEq : (d' + 1) * (m / (d' + 1)) + m % (d' + 1) = m := Nat.div_add_mod m (d' + 1)
    have hrLt : m % (d' + 1) < d' + 1 := Nat.mod_lt m (Nat.succ_pos d')
    have hsEq : (d' + 1) * ((m + 1) / (d' + 1)) + (m + 1) % (d' + 1) = m + 1 :=
      Nat.div_add_mod (m + 1) (d' + 1)
    have hsrLt : (m + 1) % (d' + 1) < d' + 1 := Nat.mod_lt (m + 1) (Nat.succ_pos d')
    by_cases hwrap : d' - m % (d' + 1) = 0
    · have hbeq : Nat.beq (d' - m % (d' + 1)) 0 = true := by rw [hwrap]; rfl
      have h1 : (d' + 1) * (m / (d' + 1) + 1) + 0 = m + 1 := by rw [Nat.mul_succ]; omega
      have huniq := div_mod_unique (Nat.succ_pos d') h1 (Nat.succ_pos d') hsEq hsrLt
      rw [hbeq]
      exact ⟨huniq.1, huniq.2⟩
    · have hbeq : Nat.beq (d' - m % (d' + 1)) 0 = false := by
        cases h : d' - m % (d' + 1) with
        | zero => exact absurd h hwrap
        | succ _ => rfl
      have h1 : (d' + 1) * (m / (d' + 1)) + (m % (d' + 1) + 1) = m + 1 := by omega
      have hr1 : m % (d' + 1) + 1 < d' + 1 := by omega
      have huniq := div_mod_unique (Nat.succ_pos d') h1 hr1 hsEq hsrLt
      rw [hbeq]
      exact ⟨huniq.1, huniq.2⟩

private theorem semMor_divModSucc_fst (m d : Nat) (es : Val) :
    (semMor (divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)).raw
      (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw (m, d, es) : Nat × Nat × Val).1 = m / ((d - 1) + 1) := by
  dsimp only [divModSucc]
  rw [semMor_comp_of, semMor_uncurry_ob, semMor_pair_fst, semMor_pair_snd,
      semMor_fst_raw, semMor_comp_of, semMor_snd_raw, semMor_predRaw_ob]
  exact (semMor_divModSuccCurried (d - 1) m).1

private theorem semMor_divModSucc_snd (m d : Nat) (es : Val) :
    (semMor (divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)).raw
      (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw (m, d, es) : Nat × Nat × Val).2.1 = m % ((d - 1) + 1) := by
  dsimp only [divModSucc]
  rw [semMor_comp_of, semMor_uncurry_ob, semMor_pair_fst, semMor_pair_snd,
      semMor_fst_raw, semMor_comp_of, semMor_snd_raw, semMor_predRaw_ob]
  exact (semMor_divModSuccCurried (d - 1) m).2

private theorem semMor_natDiv_ob (m d : Nat) (es : Val) :
    semMor natDiv.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw (m, d, es) = m / d := by
  dsimp only [natDiv]
  rw [semMor_condNat_comp, semMor_snd_raw, semMor_pair_fst, semMor_pair_snd,
      semMor_comp_of, semMor_bang_of, semMor_zero_ob,
      semMor_comp_of, semMor_fst_raw, semMor_divModSucc_fst]
  cases d with
  | zero => simp [Nat.beq]
  | succ d' => simp [Nat.beq]

theorem semMor_natDiv (m d : Nat) (es : Val) :
    semMor natDiv.raw (Ob.nat ×ₜ Ob.nat).raw .nat (m, d, es) = m / d :=
  semMor_natDiv_ob m d es

private theorem semMor_natMod_ob (m d : Nat) (es : Val) :
    semMor natMod.raw (Ob.nat ×ₜ Ob.nat).raw Ob.nat.raw (m, d, es) = m % d := by
  dsimp only [natMod]
  rw [semMor_condNat_comp, semMor_snd_raw, semMor_pair_fst, semMor_pair_snd,
      semMor_fst_raw, semMor_comp_of, semMor_snd_raw, semMor_divModSucc_snd]
  cases d with
  | zero => simp [Nat.beq]
  | succ d' => simp [Nat.beq]

theorem semMor_natMod (m d : Nat) (es : Val) :
    semMor natMod.raw (Ob.nat ×ₜ Ob.nat).raw .nat (m, d, es) = m % d :=
  semMor_natMod_ob m d es

private theorem semMor_sqrtPair (n : Nat) :
    let p : Nat × Nat × Val := semMor sqrtPair.raw Ob.nat.raw (Ob.nat ×ₜ Ob.nat).raw n
    p.1 = n ∧ p.2.1 * p.2.1 ≤ n ∧ n < (p.2.1 + 1) * (p.2.1 + 1) := by
  induction n with
  | zero =>
    dsimp only
    have hRec : sqrtPair = Mor.natRec (Mor.pair Mor.zero Mor.zero) stepSqrt := rfl
    rw [hRec, semMor_natRec_zero, semMor_pair_fst, semMor_pair_snd, semMor_zero_ob]
    exact ⟨rfl, Nat.zero_le 0, by decide⟩
  | succ n ih =>
    dsimp only at ih ⊢
    have hRec : sqrtPair = Mor.natRec (Mor.pair Mor.zero Mor.zero) stepSqrt := rfl
    rw [hRec, semMor_natRec_succ, ← hRec]
    let prev : Nat × Nat × Val := semMor sqrtPair.raw Ob.nat.raw (Ob.nat ×ₜ Ob.nat).raw n
    have hkStep : (semMor stepSqrt.raw (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw prev).1 =
        prev.1 + 1 := by
      dsimp only [stepSqrt]
      rw [semMor_pair_fst, semMor_comp_of, semMor_suc_ob, semMor_fst_raw]
    have hrStep : (semMor stepSqrt.raw (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw prev).2.1 =
        cond (Nat.beq ((prev.2.1 + 1) * (prev.2.1 + 1) - (prev.1 + 1)) 0) (prev.2.1 + 1) prev.2.1 := by
      dsimp only [stepSqrt]
      rw [semMor_pair_snd, semMor_condNat_comp, semMor_monus_comp, semMor_mul_comp,
          semMor_pair_fst, semMor_pair_snd]
      simp only [semMor_comp_of, semMor_suc_ob, semMor_snd_raw, semMor_fst_raw]
      rfl
    let p1 : Nat := (semMor stepSqrt.raw (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw prev).1
    let p2 : Nat := (semMor stepSqrt.raw (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).raw prev).2.1
    change p1 = n + 1 ∧ p2 * p2 ≤ n + 1 ∧ n + 1 < (p2 + 1) * (p2 + 1)
    dsimp only [p1, p2]
    rw [hkStep, hrStep]
    rcases ih with ⟨hk, hlo, hhi⟩
    change prev.1 = n at hk
    rw [hk]
    let r : Nat := prev.2.1
    have hlo' : r * r ≤ n := hlo
    have hhi' : n < (r + 1) * (r + 1) := hhi
    change n + 1 = n + 1 ∧
      cond (Nat.beq ((r + 1) * (r + 1) - (n + 1)) 0) (r + 1) r *
        cond (Nat.beq ((r + 1) * (r + 1) - (n + 1)) 0) (r + 1) r ≤ n + 1 ∧
      n + 1 < (cond (Nat.beq ((r + 1) * (r + 1) - (n + 1)) 0) (r + 1) r + 1) *
        (cond (Nat.beq ((r + 1) * (r + 1) - (n + 1)) 0) (r + 1) r + 1)
    by_cases hle : (r + 1) * (r + 1) ≤ n + 1
    · have hsub : (r + 1) * (r + 1) - (n + 1) = 0 := Nat.sub_eq_zero_of_le hle
      have hbeq : Nat.beq ((r + 1) * (r + 1) - (n + 1)) 0 = true := by rw [hsub]; rfl
      rw [hbeq]
      dsimp only [cond]
      refine ⟨rfl, hle, ?_⟩
      have hsq : (r + 1 + 1) * (r + 1 + 1) = (r + 1) * (r + 1) + 2 * (r + 1) + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      omega
    · have hgt : n + 1 < (r + 1) * (r + 1) := Nat.lt_of_not_ge hle
      have hpos : (r + 1) * (r + 1) - (n + 1) ≠ 0 := by omega
      have hbeq : Nat.beq ((r + 1) * (r + 1) - (n + 1)) 0 = false := by
        cases h : (r + 1) * (r + 1) - (n + 1) with
        | zero => exact absurd h hpos
        | succ _ => rfl
      rw [hbeq]
      dsimp only [cond]
      exact ⟨rfl, Nat.le_succ_of_le hlo', hgt⟩

private theorem semMor_isqrt_ob (n : Nat) :
    semMor isqrt.raw Ob.nat.raw Ob.nat.raw n = natSqrtVal n := by
  dsimp only [isqrt]
  rw [semMor_comp_of, semMor_snd_raw]
  have hspec := semMor_sqrtPair n
  dsimp only at hspec
  exact natSqrt_unique ⟨hspec.2.1, hspec.2.2⟩ (natSqrtVal_spec n)

theorem semMor_isqrt (n : Nat) :
    semMor isqrt.raw .nat .nat n = natSqrtVal n :=
  semMor_isqrt_ob n

private theorem semMor_expBoundTrip (n : Nat) :
    let t : Nat × (Nat × Nat × Val) × Val :=
      semMor expBoundTrip.raw Ob.nat.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw n
    t.2.1.1 = n ∧ t.2.1.2.1 = 2 ^ t.1 ∧ n < 2 ^ t.1 ∧ (t.1 = 0 ∨ 2 ^ (t.1 - 1) ≤ n) := by
  induction n with
  | zero =>
    dsimp only
    have hRec : expBoundTrip =
        Mor.natRec (Mor.pair Mor.zero (Mor.pair Mor.zero (Mor.numeral 1))) expBoundStep := rfl
    rw [hRec, semMor_natRec_zero, semMor_pair_fst, semMor_pair_snd, semMor_pair_fst, semMor_pair_snd,
        semMor_zero_ob]
    have hNum1 : semMor (Mor.numeral 1).raw Ob.top.raw Ob.nat.raw () = (1 : Nat) := by
      dsimp only [Mor.numeral]
      rw [semMor_comp_of, semMor_suc_ob, semMor_zero_ob]
      rfl
    rw [hNum1]
    exact ⟨rfl, rfl, Nat.zero_lt_one, Or.inl rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    have hRec : expBoundTrip =
        Mor.natRec (Mor.pair Mor.zero (Mor.pair Mor.zero (Mor.numeral 1))) expBoundStep := rfl
    rw [hRec, semMor_natRec_succ, ← hRec]
    let prev : Nat × (Nat × Nat × Val) × Val :=
      semMor expBoundTrip.raw Ob.nat.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw n
    have hkStep : (semMor expBoundStep.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw
        (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw prev).1 =
        cond (Nat.beq ((prev.2.1.1 + 2) - prev.2.1.2.1) 0) prev.1 (prev.1 + 1) := by
      dsimp only [expBoundStep]
      rw [semMor_pair_fst, semMor_condNat_comp, semMor_monus_comp]
      simp only [semMor_pair_fst, semMor_pair_snd, semMor_comp_of, semMor_suc_ob, semMor_fst_raw, semMor_snd_raw]
      rfl
    have hiStep : (semMor expBoundStep.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw
        (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw prev).2.1.1 = prev.2.1.1 + 1 := by
      dsimp only [expBoundStep]
      simp only [semMor_pair_snd, semMor_pair_fst, semMor_comp_of, semMor_suc_ob, semMor_fst_raw, semMor_snd_raw]
    have hpStep : (semMor expBoundStep.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw
        (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw prev).2.1.2.1 =
        cond (Nat.beq ((prev.2.1.1 + 2) - prev.2.1.2.1) 0) prev.2.1.2.1 (prev.2.1.2.1 + prev.2.1.2.1) := by
      dsimp only [expBoundStep]
      rw [semMor_pair_snd, semMor_pair_snd, semMor_condNat_comp, semMor_monus_comp,
          semMor_pair_fst, semMor_pair_snd, semMor_add_comp]
      simp only [semMor_comp_of, semMor_suc_ob, semMor_fst_raw, semMor_snd_raw]
      rfl
    let t1 : Nat := (semMor expBoundStep.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw
        (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw prev).1
    let ti : Nat := (semMor expBoundStep.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw
        (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw prev).2.1.1
    let tp : Nat := (semMor expBoundStep.raw (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw
        (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)).raw prev).2.1.2.1
    change ti = n + 1 ∧ tp = 2 ^ t1 ∧ n + 1 < 2 ^ t1 ∧ (t1 = 0 ∨ 2 ^ (t1 - 1) ≤ n + 1)
    dsimp only [t1, ti, tp]
    rw [hkStep, hiStep, hpStep]
    rcases ih with ⟨hi, hp, hlt, hlo⟩
    change prev.2.1.1 = n at hi
    change prev.2.1.2.1 = 2 ^ prev.1 at hp
    change n < 2 ^ prev.1 at hlt
    rw [hi, hp]
    let k : Nat := prev.1
    change n + 1 = n + 1 ∧
      cond (Nat.beq ((n + 2) - 2 ^ k) 0) (2 ^ k) (2 ^ k + 2 ^ k) =
        2 ^ (cond (Nat.beq ((n + 2) - 2 ^ k) 0) k (k + 1)) ∧
      n + 1 < 2 ^ (cond (Nat.beq ((n + 2) - 2 ^ k) 0) k (k + 1)) ∧
      (cond (Nat.beq ((n + 2) - 2 ^ k) 0) k (k + 1) = 0 ∨
        2 ^ (cond (Nat.beq ((n + 2) - 2 ^ k) 0) k (k + 1) - 1) ≤ n + 1)
    by_cases hle : n + 2 ≤ 2 ^ k
    · have hsub : (n + 2) - 2 ^ k = 0 := Nat.sub_eq_zero_of_le hle
      have hbeq : Nat.beq ((n + 2) - 2 ^ k) 0 = true := by rw [hsub]; rfl
      rw [hbeq]
      dsimp only [cond]
      refine ⟨rfl, rfl, by omega, ?_⟩
      rcases hlo with hk0 | h2
      · exact Or.inl hk0
      · exact Or.inr (Nat.le_succ_of_le h2)
    · have hgt : 2 ^ k < n + 2 := Nat.lt_of_not_ge hle
      have hpos : (n + 2) - 2 ^ k ≠ 0 := by omega
      have hbeq : Nat.beq ((n + 2) - 2 ^ k) 0 = false := by
        cases h : (n + 2) - 2 ^ k with
        | zero => exact absurd h hpos
        | succ _ => rfl
      rw [hbeq]
      dsimp only [cond]
      have hlt' : n < 2 ^ k := hlt
      have hEq : n + 1 = 2 ^ k := by omega
      have hPowSucc : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      have hTwoPos : 0 < 2 ^ k := Nat.two_pow_pos k
      refine ⟨rfl, hPowSucc, by rw [← hPowSucc]; omega, Or.inr ?_⟩
      rw [Nat.add_sub_cancel, ← hEq]
      exact Nat.le_refl _

private theorem bitLen_eq_of_bounds {n k : Nat}
    (hlt : n < 2 ^ k) (hlo : k = 0 ∨ 2 ^ (k - 1) ≤ n) :
    k = natBitLenVal n := by
  by_cases hn : n = 0
  · subst hn
    have hbit0 : natBitLenVal 0 = 0 := rfl
    rw [hbit0]
    rcases hlo with hk0 | h2
    · exact hk0
    · have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
  · have hbit : natBitLenVal n = n.log2 + 1 := if_neg hn
    rw [hbit]
    rcases hlo with hk0 | h2
    · rw [hk0, Nat.pow_zero] at hlt
      omega
    · have hk_gt : n.log2 < k := (Nat.log2_lt hn).mpr hlt
      have hk_le : k - 1 ≤ n.log2 := (Nat.le_log2 hn).mpr h2
      omega

theorem semMor_expBoundLin (n : Nat) :
    semMor expBoundLin.raw .nat .nat n = natBitLenVal n := by
  change semMor expBoundLin.raw Ob.nat.raw Ob.nat.raw n = natBitLenVal n
  dsimp only [expBoundLin]
  rw [semMor_comp_of, semMor_fst_raw]
  have htrip := semMor_expBoundTrip n
  dsimp only at htrip
  exact bitLen_eq_of_bounds htrip.2.2.1 htrip.2.2.2

private theorem sound_accelerateNatComp {X Y : RawOb} {f g : RawMor} {fast : Expr}
    (x₁ x₂ : RawEl X) (e : Val)
    (hx : semOb X x₁ x₂ e)
    (hAcc : accelerateNatComp? X Y f g = some fast) :
    ∃ e', EvalClosedApp fast e e' ∧
      semOb .nat (semMor (.comp X Y .nat f g) X .nat x₁)
                 (semMor (.comp X Y .nat f g) X .nat x₂) e' := by
  dsimp [accelerateNatComp?] at hAcc
  rw [← add_raw_eq, ← mul_raw_eq, ← predRaw_raw_eq, ← monus_raw_eq, ← condNat_raw_eq,
      ← eqBoolNat_raw_eq, ← natDiv_raw_eq, ← natMod_raw_eq, ← isqrt_raw_eq,
      ← expBoundLin_raw_eq] at hAcc
  by_cases h1 : rawMorEq (RawMor.comp X Y .nat f g) add.raw = true
  · rw [if_pos h1] at hAcc; cases hAcc
    have hm := rawMorEq_eq h1
    dsimp only [add, Mor.uncurry, Mor.comp] at hm
    injection hm with hX hY _ hf hg
    have hComp : RawMor.comp X Y .nat f g = add.raw := by
      dsimp only [add, Mor.uncurry, Mor.comp]; subst hX hY hf hg; rfl
    subst hX
    rcases x₁ with ⟨a₁, b₁, es₁⟩; rcases x₂ with ⟨a₂, b₂, es₂⟩
    change Nat at a₁ b₁ a₂ b₂
    change semOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) (a₁, b₁, es₁) (a₂, b₂, es₂) e at hx
    rw [semOb_fib] at hx
    rcases hx with ⟨ea, eb, rfl, ha, hb, _, _⟩
    rw [semOb_nat] at ha hb
    rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    refine ⟨.nat (a₁ + b₁), EvalClosedApp.of_clam (Eval.natBin .add (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl))), ?_⟩
    rw [hComp, semMor_add, semMor_add, semOb_nat]
    exact ⟨rfl, rfl⟩
  · rw [if_neg h1] at hAcc
    by_cases h2 : rawMorEq (RawMor.comp X Y .nat f g) mul.raw = true
    · rw [if_pos h2] at hAcc; cases hAcc
      have hm := rawMorEq_eq h2
      dsimp only [mul, Mor.uncurry, Mor.comp] at hm
      injection hm with hX hY _ hf hg
      have hComp : RawMor.comp X Y .nat f g = mul.raw := by
        dsimp only [mul, Mor.uncurry, Mor.comp]; subst hX hY hf hg; rfl
      subst hX
      rcases x₁ with ⟨a₁, b₁, es₁⟩; rcases x₂ with ⟨a₂, b₂, es₂⟩
      change Nat at a₁ b₁ a₂ b₂
      change semOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) (a₁, b₁, es₁) (a₂, b₂, es₂) e at hx
      rw [semOb_fib] at hx
      rcases hx with ⟨ea, eb, rfl, ha, hb, _, _⟩
      rw [semOb_nat] at ha hb
      rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
      refine ⟨.nat (a₁ * b₁), EvalClosedApp.of_clam (Eval.natBin .mul (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl))), ?_⟩
      rw [hComp, semMor_mul, semMor_mul, semOb_nat]
      exact ⟨rfl, rfl⟩
    · rw [if_neg h2] at hAcc
      by_cases h3 : rawMorEq (RawMor.comp X Y .nat f g) predRaw.raw = true
      · rw [if_pos h3] at hAcc; cases hAcc
        have hm := rawMorEq_eq h3
        dsimp only [predRaw, Mor.comp] at hm
        injection hm with hX hY _ hf hg
        have hComp : RawMor.comp X Y .nat f g = predRaw.raw := by
          dsimp only [predRaw, Mor.comp]; subst hX hY hf hg; rfl
        subst hX
        change Nat at x₁ x₂
        change semOb .nat x₁ x₂ e at hx
        rw [semOb_nat] at hx
        rcases hx with ⟨rfl, rfl⟩
        refine ⟨.nat (x₁ - 1), EvalClosedApp.of_clam (Eval.natBin .sub (Eval.var rfl) (Eval.natLit 1 _)), ?_⟩
        rw [hComp]
        change semOb .nat (semMor predRaw.raw .nat .nat x₁) (semMor predRaw.raw .nat .nat x₁) (.nat (x₁ - 1))
        rw [semMor_predRaw, semOb_nat]
        exact ⟨rfl, rfl⟩
      · rw [if_neg h3] at hAcc
        by_cases h4 : rawMorEq (RawMor.comp X Y .nat f g) monus.raw = true
        · rw [if_pos h4] at hAcc; cases hAcc
          have hm := rawMorEq_eq h4
          dsimp only [monus, Mor.comp] at hm
          injection hm with hX hY _ hf hg
          have hComp : RawMor.comp X Y .nat f g = monus.raw := by
            dsimp only [monus, Mor.comp]; subst hX hY hf hg; rfl
          subst hX
          rcases x₁ with ⟨a₁, b₁, es₁⟩; rcases x₂ with ⟨a₂, b₂, es₂⟩
          change Nat at a₁ b₁ a₂ b₂
          change semOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) (a₁, b₁, es₁) (a₂, b₂, es₂) e at hx
          rw [semOb_fib] at hx
          rcases hx with ⟨ea, eb, rfl, ha, hb, _, _⟩
          rw [semOb_nat] at ha hb
          rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
          refine ⟨.nat (a₁ - b₁), EvalClosedApp.of_clam (Eval.natBin .sub (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl))), ?_⟩
          rw [hComp, semMor_monus, semMor_monus, semOb_nat]
          exact ⟨rfl, rfl⟩
        · rw [if_neg h4] at hAcc
          by_cases h5 : rawMorEq (RawMor.comp X Y .nat f g) condNat.raw = true
          · rw [if_pos h5] at hAcc; cases hAcc
            have hm := rawMorEq_eq h5
            dsimp only [condNat, Mor.uncurry, Mor.comp] at hm
            injection hm with hX hY _ hf hg
            have hComp : RawMor.comp X Y .nat f g = condNat.raw := by
              dsimp only [condNat, Mor.uncurry, Mor.comp]; subst hX hY hf hg; rfl
            subst hX
            rcases x₁ with ⟨k₁, ⟨a₁, b₁, es₁'⟩, es₁⟩
            rcases x₂ with ⟨k₂, ⟨a₂, b₂, es₂'⟩, es₂⟩
            change Nat at k₁ k₂ a₁ b₁ a₂ b₂
            change semOb (.fib .nat (.fib .nat .nat .top (.bang .nat) (.bang .nat)) .top
              (.bang .nat) (.bang (.fib .nat .nat .top (.bang .nat) (.bang .nat))))
              (k₁, (a₁, b₁, es₁'), es₁) (k₂, (a₂, b₂, es₂'), es₂) e at hx
            rw [semOb_fib] at hx
            rcases hx with ⟨ek, ep, rfl, hk, hp, _, _⟩
            rw [semOb_nat] at hk
            rw [semOb_fib] at hp
            rcases hk with ⟨rfl, rfl⟩
            rcases hp with ⟨ea, eb, rfl, ha, hb, _, _⟩
            rw [semOb_nat] at ha hb
            rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
            rw [hComp, semMor_condNat, semMor_condNat]
            cases k₁ with
            | zero =>
              refine ⟨.nat a₁, EvalClosedApp.of_clam (Eval.natIfZeroZ (Eval.fst4 (Eval.var rfl)) (Eval.fst4 (Eval.snd4 (Eval.var rfl)))), ?_⟩
              rw [semOb_nat]
              exact ⟨rfl, rfl⟩
            | succ k₀ =>
              refine ⟨.nat b₁, EvalClosedApp.of_clam (Eval.natIfZeroS (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.snd4 (Eval.var rfl)))), ?_⟩
              rw [semOb_nat]
              exact ⟨rfl, rfl⟩
          · rw [if_neg h5] at hAcc
            by_cases h6 : rawMorEq (RawMor.comp X Y .nat f g) eqBoolNat.raw = true
            · rw [if_pos h6] at hAcc; cases hAcc
              have hm := rawMorEq_eq h6
              dsimp only [eqBoolNat, Mor.comp] at hm
              injection hm with hX hY _ hf hg
              have hComp : RawMor.comp X Y .nat f g = eqBoolNat.raw := by
                dsimp only [eqBoolNat, Mor.comp]; subst hX hY hf hg; rfl
              subst hX
              rcases x₁ with ⟨a₁, b₁, es₁⟩; rcases x₂ with ⟨a₂, b₂, es₂⟩
              change Nat at a₁ b₁ a₂ b₂
              change semOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) (a₁, b₁, es₁) (a₂, b₂, es₂) e at hx
              rw [semOb_fib] at hx
              rcases hx with ⟨ea, eb, rfl, ha, hb, _, _⟩
              rw [semOb_nat] at ha hb
              rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
              refine ⟨.nat (if a₁ == b₁ then 1 else 0),
                EvalClosedApp.of_clam (Eval.natBin .eqBool (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl))), ?_⟩
              rw [hComp, semMor_eqBoolNat, semMor_eqBoolNat, semOb_nat]
              exact ⟨rfl, rfl⟩
            · rw [if_neg h6] at hAcc
              by_cases h7 : rawMorEq (RawMor.comp X Y .nat f g) natDiv.raw = true
              · rw [if_pos h7] at hAcc; cases hAcc
                have hm := rawMorEq_eq h7
                dsimp only [natDiv, Mor.comp] at hm
                injection hm with hX hY _ hf hg
                have hComp : RawMor.comp X Y .nat f g = natDiv.raw := by
                  dsimp only [natDiv, Mor.comp]; subst hX hY hf hg; rfl
                subst hX
                rcases x₁ with ⟨a₁, b₁, es₁⟩; rcases x₂ with ⟨a₂, b₂, es₂⟩
                change Nat at a₁ b₁ a₂ b₂
                change semOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) (a₁, b₁, es₁) (a₂, b₂, es₂) e at hx
                rw [semOb_fib] at hx
                rcases hx with ⟨ea, eb, rfl, ha, hb, _, _⟩
                rw [semOb_nat] at ha hb
                rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
                refine ⟨.nat (a₁ / b₁), EvalClosedApp.of_clam (Eval.natBin .div (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl))), ?_⟩
                rw [hComp, semMor_natDiv, semMor_natDiv, semOb_nat]
                exact ⟨rfl, rfl⟩
              · rw [if_neg h7] at hAcc
                by_cases h8 : rawMorEq (RawMor.comp X Y .nat f g) natMod.raw = true
                · rw [if_pos h8] at hAcc; cases hAcc
                  have hm := rawMorEq_eq h8
                  dsimp only [natMod, Mor.comp] at hm
                  injection hm with hX hY _ hf hg
                  have hComp : RawMor.comp X Y .nat f g = natMod.raw := by
                    dsimp only [natMod, Mor.comp]; subst hX hY hf hg; rfl
                  subst hX
                  rcases x₁ with ⟨a₁, b₁, es₁⟩; rcases x₂ with ⟨a₂, b₂, es₂⟩
                  change Nat at a₁ b₁ a₂ b₂
                  change semOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) (a₁, b₁, es₁) (a₂, b₂, es₂) e at hx
                  rw [semOb_fib] at hx
                  rcases hx with ⟨ea, eb, rfl, ha, hb, _, _⟩
                  rw [semOb_nat] at ha hb
                  rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
                  refine ⟨.nat (a₁ % b₁), EvalClosedApp.of_clam (Eval.natBin .mod (Eval.fst4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl))), ?_⟩
                  rw [hComp, semMor_natMod, semMor_natMod, semOb_nat]
                  exact ⟨rfl, rfl⟩
                · rw [if_neg h8] at hAcc
                  by_cases h9 : rawMorEq (RawMor.comp X Y .nat f g) isqrt.raw = true
                  · rw [if_pos h9] at hAcc; cases hAcc
                    have hm := rawMorEq_eq h9
                    dsimp only [isqrt, Mor.comp] at hm
                    injection hm with hX hY _ hf hg
                    have hComp : RawMor.comp X Y .nat f g = isqrt.raw := by
                      dsimp only [isqrt, Mor.comp]; subst hX hY hf hg; rfl
                    subst hX
                    change Nat at x₁ x₂
                    change semOb .nat x₁ x₂ e at hx
                    rw [semOb_nat] at hx
                    rcases hx with ⟨rfl, rfl⟩
                    refine ⟨.nat (natSqrtVal x₁), EvalClosedApp.of_clam (Eval.natSqrt (Eval.var rfl)), ?_⟩
                    rw [hComp]
                    change semOb .nat (semMor isqrt.raw .nat .nat x₁) (semMor isqrt.raw .nat .nat x₁) (.nat (natSqrtVal x₁))
                    rw [semMor_isqrt, semOb_nat]
                    exact ⟨rfl, rfl⟩
                  · rw [if_neg h9] at hAcc
                    by_cases hBL : rawMorEq (RawMor.comp X Y .nat f g) expBoundLin.raw = true
                    · rw [if_pos hBL] at hAcc; cases hAcc
                      have hm := rawMorEq_eq hBL
                      dsimp only [expBoundLin, Mor.comp] at hm
                      injection hm with hX hY _ hf hg
                      have hComp : RawMor.comp X Y .nat f g = expBoundLin.raw := by
                        dsimp only [expBoundLin, Mor.comp]; subst hX hY hf hg; rfl
                      subst hX
                      change Nat at x₁ x₂
                      change semOb .nat x₁ x₂ e at hx
                      rw [semOb_nat] at hx
                      rcases hx with ⟨rfl, rfl⟩
                      refine ⟨.nat (natBitLenVal x₁), EvalClosedApp.of_clam (Eval.natBitLen (Eval.var rfl)), ?_⟩
                      rw [hComp]
                      change semOb .nat (semMor expBoundLin.raw .nat .nat x₁) (semMor expBoundLin.raw .nat .nat x₁) (.nat (natBitLenVal x₁))
                      rw [semMor_expBoundLin, semOb_nat]
                      exact ⟨rfl, rfl⟩
                    · rw [if_neg hBL] at hAcc
                      by_cases h10 : (rawObEq X .top && rawObEq Y .nat && rawMorEq f .suc) = true
                      · rw [if_pos h10] at hAcc
                        simp only [Bool.and_eq_true] at h10
                        rcases h10 with ⟨⟨hXeq, hYeq⟩, hfeq⟩
                        have hX := rawObEq_eq hXeq
                        have hY := rawObEq_eq hYeq
                        have hf := rawMorEq_eq hfeq
                        subst hX hY hf
                        cases hm : matchRawNumeral g with
                        | none => rw [hm] at hAcc; cases hAcc
                        | some n =>
                          rw [hm] at hAcc; cases hAcc
                          cases x₁; cases x₂
                          refine ⟨.nat (n + 1), EvalClosedApp.of_clam (Eval.natLit (n + 1) _), ?_⟩
                          simp only [semMor_comp, semMor_suc, semMor_matchRawNumeral hm]
                          rw [semOb_nat]
                          exact ⟨rfl, rfl⟩
                      · simp [h10] at hAcc

-- ============================================================
-- Morphism soundness cases
-- ============================================================

theorem soundMor_id (X : RawOb) : SoundMorFull X X (.id X) := by
  intro diag x₁ x₂ e hdiag hx
  cases X with
  | top =>
    cases x₁; cases x₂
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    cases diag with
    | true =>
      have hxEq := hdiag rfl
      subst hxEq
      exact ⟨.pair valId valId, eval_valIdOmegaExpr e, by simpa using semOb_omega_valId x₁⟩
    | false =>
      exact ⟨e, EvalClosedApp.of_clam (Eval.var rfl), by simpa using hx⟩
  | nat | fib _ _ _ _ _ | exp _ _ =>
    exact ⟨e, EvalClosedApp.of_clam (Eval.var rfl), by simpa using hx⟩

theorem soundMor_comp {X Y Z : RawOb} {f g : RawMor}
    (wfF : WfMor f Y Z) (wfG : WfMor g X Y)
    (ihF : SoundMorFull Y Z f) (ihG : SoundMorFull X Y g) :
    SoundMorFull X Z (.comp X Y Z f g) := by
  intro diag x₁ x₂ e hdiag hx
  have hd : (diag || isDiscrete X) = true → x₁ = x₂ := diag_or_discrete hdiag hx
  simp only [semMor_comp]
  cases Z with
  | top =>
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    simp only [compileRawMor]
    cases hdx : (diag || isDiscrete X) with
    | true =>
      have hxEq := hd hdx
      subst hxEq
      exact ⟨.pair valId valId, eval_valIdOmegaExpr e, semOb_omega_valId _⟩
    | false =>
      exact sound_compExpr wfF wfG hx
        (ihG false x₁ x₂ e (fun h => Bool.noConfusion h) hx)
        (fun e₁ hy => ihF (false || isDiscrete Y)
          (semMor g X Y x₁) (semMor g X Y x₂) e₁
          (fun h => by simp at h; exact eq_of_isDiscrete h hy)
          hy)
  | nat =>
    simp only [compileRawMor]
    cases hAcc : accelerateNatComp? X Y f g with
    | some fast =>
      have h := sound_accelerateNatComp x₁ x₂ e hx hAcc
      simp only [semMor_comp] at h
      exact h
    | none =>
      cases hdx : (diag || isDiscrete X) with
      | true =>
        simp only [if_true]
        have hxEq := hd hdx
        subst hxEq
        exact sound_compExpr wfF wfG hx
          (ihG true x₁ x₁ e (fun _ => rfl) hx)
          (fun e₁ hy => ihF true (semMor g X Y x₁) (semMor g X Y x₁) e₁ (fun _ => rfl) hy)
      | false =>
        rcases ihG false x₁ x₂ e (fun h => Bool.noConfusion h) hx with ⟨e₁', _, hy'⟩
        rcases ihF false (semMor g X Y x₁) (semMor g X Y x₂) e₁' (fun h => Bool.noConfusion h) hy' with ⟨_, _, hEq⟩
        rw [semOb_nat] at hEq
        rcases (perOps_sound X).dom_sound hx with ⟨hed, hdom⟩
        rcases sound_compExpr wfF wfG hdom
          (ihG true x₁ x₁ (self X x₁) (fun _ => rfl) hdom)
          (fun e₁ hy => ihF true (semMor g X Y x₁) (semMor g X Y x₁) e₁ (fun _ => rfl) hy) with ⟨e', he', hn⟩
        rw [semOb_nat] at hn
        refine ⟨e', EvalClosedApp.of_clam (Eval.app_closed he' (Eval.app_closed hed (Eval.var rfl))), ?_⟩
        rw [semOb_nat]
        exact ⟨hEq.1, hn.2⟩
  | fib _ _ _ _ _ | exp _ _ =>
    simp only [compileRawMor]
    exact sound_compExpr wfF wfG hx
      (ihG (diag || isDiscrete X) x₁ x₂ e hd hx)
      (fun e₁ hy => ihF ((diag || isDiscrete X) || isDiscrete Y)
        (semMor g X Y x₁) (semMor g X Y x₂) e₁
        (fun h => by
          cases h1 : (diag || isDiscrete X)
          · simp [h1] at h; exact eq_of_isDiscrete h hy
          · exact congrArg (semMor g X Y) (hd h1))
        hy)

theorem soundMor_bang (X : RawOb) : SoundMorFull X .top (.bang X) := by
  intro _ _ _ _ _ _
  exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩

theorem soundMor_pi1 (X Y S : RawOb) (f g : RawMor) :
    SoundMorFull (.fib X Y S f g) X (.pi1 X Y S f g) := by
  intro diag ⟨a₁, b₁, es₁⟩ ⟨a₂, b₂, es₂⟩ e hdiag hx
  rw [semOb_fib] at hx
  rcases hx with ⟨ea, eb, rfl, ha, _, _, _⟩
  simp only [semMor_pi1]
  cases X with
  | top =>
    cases a₁; cases a₂
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have haEq : a₁ = a₂ := by cases hxy; rfl
      subst haEq
      exact ⟨.pair valId valId, eval_valIdOmegaExpr _, by simpa [compileRawMor] using semOb_omega_valId a₁⟩
    | false =>
      exact ⟨ea, EvalClosedApp.of_clam (Eval.fst4 (Eval.var rfl)), by simpa [compileRawMor] using ha⟩
  | nat | fib _ _ _ _ _ | exp _ _ =>
    exact ⟨ea, EvalClosedApp.of_clam (Eval.fst4 (Eval.var rfl)), by simpa [compileRawMor] using ha⟩

theorem soundMor_pi2 (X Y S : RawOb) (f g : RawMor) :
    SoundMorFull (.fib X Y S f g) Y (.pi2 X Y S f g) := by
  intro diag ⟨a₁, b₁, es₁⟩ ⟨a₂, b₂, es₂⟩ e hdiag hx
  rw [semOb_fib] at hx
  rcases hx with ⟨ea, eb, rfl, _, hb, _, _⟩
  simp only [semMor_pi2]
  cases Y with
  | top =>
    cases b₁; cases b₂
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have hbEq : b₁ = b₂ := by cases hxy; rfl
      subst hbEq
      exact ⟨.pair valId valId, eval_valIdOmegaExpr _, by simpa [compileRawMor] using semOb_omega_valId b₁⟩
    | false =>
      exact ⟨eb, EvalClosedApp.of_clam (Eval.snd4 (Eval.var rfl)), by simpa [compileRawMor] using hb⟩
  | nat | fib _ _ _ _ _ | exp _ _ =>
    exact ⟨eb, EvalClosedApp.of_clam (Eval.snd4 (Eval.var rfl)), by simpa [compileRawMor] using hb⟩

theorem soundMor_fib {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (wfS : WfOb S)
    (ihU : SoundMorFull Z X u) (ihV : SoundMorFull Z Y v)
    (ihP : SoundProofFull Z S (.comp Z X S f u) (.comp Z Y S g v) p) :
    SoundMorFull Z (.fib X Y S f g) (.fib X Y S Z f g u v p) := by
  intro diag z₁ z₂ e hdiag hz
  have hd : (diag || isDiscrete Z) = true → z₁ = z₂ := diag_or_discrete hdiag hz
  simp only [semMor_fib]
  have hcwClam : ∃ b, wrapFibWitness S (compileRawProof true p) = .clam b := by
    rcases isClam_compileRawProof true p with ⟨bp, hbp⟩
    rw [hbp]
    cases wfS <;> simp [wrapFibWitness, lazyOmegaOf]
  cases S with
  | top =>
    rcases ihU (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨ea, hea, hX⟩
    rcases ihV (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨eb, heb, hY⟩
    let cw := wrapFibWitness .top (compileRawProof true p)
    have hcw₁ : EvalClosedApp cw (self Z z₁) .unit := EvalClosedApp.of_clam (Eval.unit _)
    have hcw₂ : EvalClosedApp cw (self Z z₂) .unit := EvalClosedApp.of_clam (Eval.unit _)
    rw [evalClosedAppChoice_eq hcw₁, evalClosedAppChoice_eq hcw₂]
    refine ⟨Val.tuple4 ea eb .unit .unit, ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.tuple4 (Eval.app_closed hea (Eval.var rfl))
          (Eval.app_closed heb (Eval.var rfl)) (Eval.unit _) (Eval.unit _))
    · rw [semOb_fib]
      exact ⟨ea, eb, rfl, hX, hY, by simp, by simp⟩
  | nat | omega | fib _ _ _ _ _ | exp _ _ =>
    cases Z with
    | top =>
      cases z₁; cases z₂
      rcases ihU true () () e (fun _ => rfl) hz with ⟨ea, hea, hX⟩
      rcases ihV true () () e (fun _ => rfl) hz with ⟨eb, heb, hY⟩
      rcases sound_wrapFibWitness wfS ihP (z := ()) (sz := .unit) (by simp) with ⟨es, hes, hS⟩
      dsimp only [self]
      rw [evalClosedAppChoice_eq hes]
      refine ⟨Val.tuple4 ea eb es es, ?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.letE (Eval.app_closed hes (Eval.unit _))
            (Eval.tuple4
              (Eval.app_closed hea (Eval.var (idx := 1) rfl))
              (Eval.app_closed heb (Eval.var (idx := 1) rfl))
              (Eval.var (idx := 0) rfl)
              (Eval.var (idx := 0) rfl)))
      · rw [semOb_fib]
        simp only [semMor_comp] at hS
        exact ⟨ea, eb, rfl, hX, hY, hS, hS⟩
    | nat =>
      have hzn := hz; rw [semOb_nat] at hzn
      rcases hzn with ⟨rfl, rfl⟩
      rcases ihU true z₁ z₁ (.nat z₁) (fun _ => rfl) hz with ⟨ea, hea, hX⟩
      rcases ihV true z₁ z₁ (.nat z₁) (fun _ => rfl) hz with ⟨eb, heb, hY⟩
      rcases sound_wrapFibWitness wfS ihP (z := z₁) (sz := .nat z₁) hz with ⟨es, hes, hS⟩
      dsimp only [self]
      rw [evalClosedAppChoice_eq hes]
      refine ⟨Val.tuple4 ea eb es es, ?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.letE (Eval.app_closed hes (Eval.var rfl))
            (Eval.tuple4
              (Eval.app_closed hea (Eval.var (idx := 1) rfl))
              (Eval.app_closed heb (Eval.var (idx := 1) rfl))
              (Eval.var (idx := 0) rfl)
              (Eval.var (idx := 0) rfl)))
      · rw [semOb_fib]
        simp only [semMor_comp] at hS
        exact ⟨ea, eb, rfl, hX, hY, hS, hS⟩
    | omega | fib _ _ _ _ _ | exp _ _ =>
      by_cases hdz : diag = true
      · have hzEq := hd (by simp [isDiscrete, hdz])
        subst hzEq
        rcases (perOps_sound _).dom_sound hz with ⟨hdom, hself⟩
        rcases ihU true z₁ z₁ e (fun _ => rfl) hz with ⟨ea, hea, hX⟩
        rcases ihV true z₁ z₁ e (fun _ => rfl) hz with ⟨eb, heb, hY⟩
        rcases sound_wrapFibWitness wfS ihP (z := z₁) (sz := self _ z₁) hself with ⟨es, hes, hS⟩
        rw [evalClosedAppChoice_eq hes]
        refine ⟨Val.tuple4 ea eb es es, ?_, ?_⟩
        · simp only [compileRawMor, isDiscrete, hdz, Bool.or_false, ↓reduceIte]
          exact EvalClosedApp.of_clam
            (Eval.letE (Eval.app_closed hes (Eval.app_closed hdom (Eval.var rfl)))
              (Eval.tuple4
                (Eval.app_closed hea (Eval.var (idx := 1) rfl))
                (Eval.app_closed heb (Eval.var (idx := 1) rfl))
                (Eval.var (idx := 0) rfl)
                (Eval.var (idx := 0) rfl)))
        · rw [semOb_fib]
          simp only [semMor_comp] at hS
          exact ⟨ea, eb, rfl, hX, hY, hS, hS⟩
      · rcases (perOps_sound _).dom_sound hz with ⟨hdom, hself₁⟩
        rcases (perOps_sound _).cod_sound hz with ⟨hcod, hself₂⟩
        rcases ihU false z₁ z₂ e (fun h => Bool.noConfusion h) hz with ⟨ea, hea, hX⟩
        rcases ihV false z₁ z₂ e (fun h => Bool.noConfusion h) hz with ⟨eb, heb, hY⟩
        rcases sound_wrapFibWitness wfS ihP (z := z₁) (sz := self _ z₁) hself₁ with ⟨es₁, hes₁, hS₁⟩
        rcases sound_wrapFibWitness wfS ihP (z := z₂) (sz := self _ z₂) hself₂ with ⟨es₂, hes₂, hS₂⟩
        rw [evalClosedAppChoice_eq hes₁, evalClosedAppChoice_eq hes₂]
        rcases eval_of_isClam hcwClam with ⟨vcw, hvcw, hAppCw⟩
        have happ₁ : AppEval vcw (self _ z₁) es₁ := hAppCw (self _ z₁) es₁ hes₁
        have happ₂ : AppEval vcw (self _ z₂) es₂ := hAppCw (self _ z₂) es₂ hes₂
        refine ⟨Val.tuple4 ea eb es₁ es₂, ?_, ?_⟩
        · simp only [compileRawMor, isDiscrete, hdz, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          exact EvalClosedApp.of_clam
            (Eval.letE (hvcw [e])
              (Eval.tuple4
                (Eval.app_closed hea (Eval.var (idx := 1) rfl))
                (Eval.app_closed heb (Eval.var (idx := 1) rfl))
                (Eval.app (Eval.var rfl) (Eval.app_closed hdom (Eval.var (idx := 1) rfl)) happ₁)
                (Eval.app (Eval.var rfl) (Eval.app_closed hcod (Eval.var (idx := 1) rfl)) happ₂)))
        · rw [semOb_fib]
          simp only [semMor_comp] at hS₁ hS₂
          exact ⟨ea, eb, rfl, hX, hY, hS₁, hS₂⟩

theorem soundMor_eval (X Y : RawOb) :
    SoundMorFull (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y (.eval X Y) := by
  intro diag ⟨⟨h₁, vf₁⟩, a₁, es₁⟩ ⟨⟨h₂, vf₂⟩, a₂, es₂⟩ e hdiag hx
  rw [semOb_fib] at hx
  rcases hx with ⟨ef, ea, rfl, hef, ha, _, _⟩
  rw [semOb_exp] at hef
  rcases hef with ⟨ef', rfl, _, _, hef'⟩
  rcases hef' a₁ a₂ ea ha with ⟨eb, heb, hY⟩
  simp only [semMor_eval_gen]
  cases Y with
  | top =>
    cases h₁ a₁; cases h₂ a₂
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have hha : h₁ a₁ = h₂ a₂ := by cases hxy; rfl
      rw [hha]
      exact ⟨.pair valId valId, eval_valIdOmegaExpr _, by simpa [compileRawMor] using semOb_omega_valId (h₂ a₂)⟩
    | false =>
      exact ⟨eb, EvalClosedApp.of_clam
        (Eval.app (Eval.thd3 (Eval.fst4 (Eval.var rfl))) (Eval.snd4 (Eval.var rfl)) heb),
        by simpa [compileRawMor] using hY⟩
  | nat | fib _ _ _ _ _ | exp _ _ =>
    exact ⟨eb, EvalClosedApp.of_clam
      (Eval.app (Eval.thd3 (Eval.fst4 (Eval.var rfl))) (Eval.snd4 (Eval.var rfl)) heb),
      by simpa [compileRawMor] using hY⟩

theorem soundMor_curry {X Y Z : RawOb} {f : RawMor}
    (ihF : SoundMorFull (.fib Z X .top (.bang Z) (.bang X)) Y f) :
    SoundMorFull Z (.exp Y X) (.curry X Y Z f) := by
  intro diag z₁ z₂ ez hdiag hz
  simp only [semMor_curry]
  cases Z with
  | top =>
    cases z₁; cases z₂
    let cs := currySelfVal X f .unit
    refine ⟨Val.tuple3 cs cs cs, ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.letE (Eval.app (eval_mkCurrySelf X f [ez]) (Eval.unit _) (appEval_mkCurrySelf X f .unit))
          (Eval.tuple3 (Eval.var rfl) (Eval.var rfl) (Eval.var rfl)))
    · rw [semOb_exp]
      refine ⟨cs, rfl, ?_, ?_, ?_⟩
      · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF (by simp [self]) ha
      · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF (by simp [self]) ha
      · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF (by simp) ha
  | nat =>
    have hzn := hz; rw [semOb_nat] at hzn
    rcases hzn with ⟨rfl, rfl⟩
    let cs := currySelfVal X f (.nat z₁)
    refine ⟨Val.tuple3 cs cs cs, ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.letE (Eval.app (eval_mkCurrySelf X f [.nat z₁]) (Eval.var rfl) (appEval_mkCurrySelf X f (.nat z₁)))
          (Eval.tuple3 (Eval.var rfl) (Eval.var rfl) (Eval.var rfl)))
    · rw [semOb_exp]
      refine ⟨cs, rfl, ?_, ?_, ?_⟩
      · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hz ha
      · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hz ha
      · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hz ha
  | omega | fib _ _ _ _ _ | exp _ _ =>
    rcases (perOps_sound _).dom_sound hz with ⟨hdom, hself₁⟩
    rcases (perOps_sound _).cod_sound hz with ⟨hcod, hself₂⟩
    cases diag with
    | true =>
      have hzEq := hdiag rfl
      subst hzEq
      let cs := currySelfVal X f (self _ z₁)
      refine ⟨Val.tuple3 cs cs cs, ?_, ?_⟩
      · simp only [compileRawMor]
        exact EvalClosedApp.of_clam
          (Eval.letE (Eval.app (eval_mkCurrySelf X f [ez]) (Eval.app_closed hdom (Eval.var rfl))
            (appEval_mkCurrySelf X f (self _ z₁)))
            (Eval.tuple3 (Eval.var rfl) (Eval.var rfl) (Eval.var rfl)))
      · rw [semOb_exp]
        refine ⟨cs, rfl, ?_, ?_, ?_⟩
        · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hself₁ ha
        · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hself₁ ha
        · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hself₁ ha
    | false =>
      refine ⟨Val.tuple3 (currySelfVal X f (self _ z₁)) (currySelfVal X f (self _ z₂)) (curryOffDiagVal f ez), ?_, ?_⟩
      · simp only [compileRawMor]
        exact EvalClosedApp.of_clam
          (Eval.letE (eval_mkCurrySelf X f [ez])
            (Eval.tuple3
              (Eval.app (Eval.var rfl) (Eval.app_closed hdom (Eval.var (idx := 1) rfl))
                (appEval_mkCurrySelf X f (self _ z₁)))
              (Eval.app (Eval.var rfl) (Eval.app_closed hcod (Eval.var (idx := 1) rfl))
                (appEval_mkCurrySelf X f (self _ z₂)))
              (Eval.app (eval_mkCurryOffDiag f _) (Eval.var (idx := 1) rfl)
                (appEval_mkCurryOffDiag f ez))))
      · rw [semOb_exp]
        refine ⟨curryOffDiagVal f ez, rfl, ?_, ?_, ?_⟩
        · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hself₁ ha
        · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hself₂ ha
        · intro a₁ a₂ ea ha; exact appEval_curryOffDiagVal ihF hz ha

theorem soundMor_zero : SoundMorFull .top .nat .zero := by
  intro _ () () _ _ _
  exact ⟨.nat 0, EvalClosedApp.of_clam (Eval.natLit 0 _), by simp⟩

theorem soundMor_suc : SoundMorFull .nat .nat .suc := by
  intro _ m n e _ hn
  rw [semOb_nat] at hn
  rcases hn with ⟨rfl, rfl⟩
  exact ⟨.nat (m + 1), EvalClosedApp.of_clam (Eval.succ (Eval.var rfl)), by simp⟩

theorem soundMor_natRec {X : RawOb} {z s : RawMor}
    (ihZ : SoundMorFull .top X z) (ihS : SoundMorFull X X s) :
    SoundMorFull .nat X (.natRec X z s) := by
  intro _ m n e _ hn
  rw [semOb_nat] at hn
  rcases hn with ⟨rfl, rfl⟩
  simp only [semMor_natRec]
  let f : Nat → RawEl X := fun k => Nat.rec (semMor z .top X ()) (fun _ acc => semMor s X X acc) k
  let acc : Nat → Val := Nat.rec
    (evalClosedAppChoice (compileRawMor true z) .unit)
    (fun _ v => evalClosedAppChoice (compileRawMor true s) v)
  have hAcc : ∀ k, semOb X (f k) (f k) (acc k) := by
    intro k
    induction k with
    | zero =>
      rcases ihZ true () () .unit (fun _ => rfl) (by simp) with ⟨vz, hvz, hsz⟩
      have hEq : acc 0 = vz := evalClosedAppChoice_eq hvz
      rw [hEq]
      exact hsz
    | succ k ihk =>
      rcases ihS true (f k) (f k) (acc k) (fun _ => rfl) ihk with ⟨vs, hvs, hss⟩
      have hEq : acc (k + 1) = vs := evalClosedAppChoice_eq hvs
      rw [hEq]
      exact hss
  rcases ihZ true () () .unit (fun _ => rfl) (by simp) with ⟨vz0, hvz0, _⟩
  have hz0 : EvalClosedApp (compileRawMor true z) .unit (acc 0) := by
    have hEq : acc 0 = vz0 := evalClosedAppChoice_eq hvz0
    rw [hEq]; exact hvz0
  have hstep : ∀ cur, cur < m → ∃ fn,
      AppEval (.clos (.lam (.app (compileRawMor true s) (.var 0))) [.nat m]) (.nat cur) fn ∧
      AppEval fn (acc cur) (acc (cur + 1)) := by
    intro cur _
    rcases ihS true (f cur) (f cur) (acc cur) (fun _ => rfl) (hAcc cur) with ⟨vs, hvs, _⟩
    have hEq : acc (cur + 1) = vs := evalClosedAppChoice_eq hvs
    rw [hEq]
    exact ⟨_, ⟨.lam (.app (compileRawMor true s) (.var 0)), [.nat m], rfl, Eval.lam _ _⟩,
      ⟨.app (compileRawMor true s) (.var 0), [.nat cur, .nat m], rfl, Eval.app_closed hvs (Eval.var rfl)⟩⟩
  cases X with
  | top =>
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | omega =>
    exact ⟨.pair valId valId, eval_valIdOmegaExpr (.nat m), semOb_omega_valId _⟩
  | nat | fib _ _ _ _ _ | exp _ _ =>
    refine ⟨acc m, ?_, hAcc m⟩
    exact EvalClosedApp.of_clam
      (Eval.natRec acc (Eval.app_closed hz0 (Eval.unit _)) (Eval.lam _ _) (Eval.var rfl) hstep)

theorem soundMor_true : SoundMorFull .top .omega .true := by
  intro _ () () e _ _
  simp only [semMor_true, compileRawMor]
  exact ⟨.pair valId valId, eval_valIdOmegaExpr e, semOb_omega_valId _⟩

theorem soundMor_chi {X Y : RawOb} {f : RawMor} {mono : RawProof} :
    SoundMorFull Y .omega (.chi X Y f mono) := by
  intro diag y₁ y₂ ey hdiag hy
  have hd : (diag || isDiscrete Y) = true → y₁ = y₂ := diag_or_discrete hdiag hy
  by_cases hdy : (diag || isDiscrete Y) = true
  · have hyEq := hd hdy
    subst hyEq
    simp only [compileRawMor, hdy, ↓reduceIte]
    exact ⟨.pair valId valId, eval_valIdOmegaExpr ey, semOb_omega_valId _⟩
  · simp only [compileRawMor, hdy, Bool.false_eq_true, ↓reduceIte]
    rcases (perOps_sound Y).sym_sound hy with ⟨eySym, heySym, hySym⟩
    let fwdBody := Expr.pair (.fst (.var 0)) (.app2 (perOps Y).trans (.snd (.var 0)) (.var 1))
    let bwdBody := Expr.pair (.fst (.var 0)) (.app2 (perOps Y).trans (.snd (.var 0)) (.app (perOps Y).sym (.var 1)))
    refine ⟨.pair (.clos fwdBody [ey]) (.clos bwdBody [ey]), ?_, ?_⟩
    · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam fwdBody [ey]) (Eval.lam bwdBody [ey]))
    · rw [semOb_omega]
      refine ⟨.clos fwdBody [ey], .clos bwdBody [ey], rfl, ?_, ?_⟩
      · intro w hw
        rw [semMor_chi] at hw
        rcases hw with ⟨x, vx, ef, rfl, hvx, hef⟩
        rcases (perOps_sound Y).trans_sound hef hy with ⟨ef', hef', hYf'⟩
        refine ⟨.pair vx ef', ⟨fwdBody, [ey], rfl, ?_⟩, ?_⟩
        · exact Eval.pair (Eval.fst (Eval.var rfl))
            (Eval.app2_closed hef' (Eval.snd (Eval.var rfl)) (Eval.var rfl))
        · rw [semMor_chi]
          exact ⟨x, vx, ef', rfl, hvx, hYf'⟩
      · intro w hw
        rw [semMor_chi] at hw
        rcases hw with ⟨x, vx, ef, rfl, hvx, hef⟩
        rcases (perOps_sound Y).trans_sound hef hySym with ⟨ef', hef', hYf'⟩
        refine ⟨.pair vx ef', ⟨bwdBody, [ey], rfl, ?_⟩, ?_⟩
        · exact Eval.pair (Eval.fst (Eval.var rfl))
            (Eval.app2_closed hef' (Eval.snd (Eval.var rfl)) (Eval.app_closed heySym (Eval.var rfl)))
        · rw [semMor_chi]
          exact ⟨x, vx, ef', rfl, hvx, hYf'⟩

theorem soundMor_im {E B : RawOb} {p : RawMor} :
    SoundMorFull B .omega (.im E B p) := by
  intro diag b₁ b₂ eb hdiag hb
  have hd : (diag || isDiscrete B) = true → b₁ = b₂ := diag_or_discrete hdiag hb
  by_cases hdb : (diag || isDiscrete B) = true
  · have hbEq := hd hdb
    subst hbEq
    simp only [compileRawMor, hdb, ↓reduceIte]
    exact ⟨.pair valId valId, eval_valIdOmegaExpr eb, semOb_omega_valId _⟩
  · simp only [compileRawMor, hdb, Bool.false_eq_true, ↓reduceIte]
    rcases (perOps_sound B).sym_sound hb with ⟨ebSym, hebSym, hbSym⟩
    let fwdBody := Expr.pair (.fst (.var 0)) (.app2 (perOps B).trans (.snd (.var 0)) (.var 1))
    let bwdBody := Expr.pair (.fst (.var 0)) (.app2 (perOps B).trans (.snd (.var 0)) (.app (perOps B).sym (.var 1)))
    refine ⟨.pair (.clos fwdBody [eb]) (.clos bwdBody [eb]), ?_, ?_⟩
    · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam fwdBody [eb]) (Eval.lam bwdBody [eb]))
    · rw [semOb_omega]
      refine ⟨.clos fwdBody [eb], .clos bwdBody [eb], rfl, ?_, ?_⟩
      · intro w hw
        rw [semMor_im] at hw
        rcases hw with ⟨x, vx, ef, rfl, hvx, hef⟩
        rcases (perOps_sound B).trans_sound hef hb with ⟨ef', hef', hBf'⟩
        refine ⟨.pair vx ef', ⟨fwdBody, [eb], rfl, ?_⟩, ?_⟩
        · exact Eval.pair (Eval.fst (Eval.var rfl))
            (Eval.app2_closed hef' (Eval.snd (Eval.var rfl)) (Eval.var rfl))
        · rw [semMor_im]
          exact ⟨x, vx, ef', rfl, hvx, hBf'⟩
      · intro w hw
        rw [semMor_im] at hw
        rcases hw with ⟨x, vx, ef, rfl, hvx, hef⟩
        rcases (perOps_sound B).trans_sound hef hbSym with ⟨ef', hef', hBf'⟩
        refine ⟨.pair vx ef', ⟨bwdBody, [eb], rfl, ?_⟩, ?_⟩
        · exact Eval.pair (Eval.fst (Eval.var rfl))
            (Eval.app2_closed hef' (Eval.snd (Eval.var rfl)) (Eval.app_closed hebSym (Eval.var rfl)))
        · rw [semMor_im]
          exact ⟨x, vx, ef', rfl, hvx, hBf'⟩

private theorem semMor_rawProdMap_eq (P₁ Q₁ P₂ Q₂ : RawOb) (u v : RawMor)
    (x : RawEl P₁) (y : RawEl Q₁) (es : Val) :
    semMor (rawProdMap P₁ Q₁ P₂ Q₂ u v) (rawProd P₁ Q₁) (rawProd P₂ Q₂) (x, y, es) =
      (semMor u P₁ P₂ x, semMor v Q₁ Q₂ y, .unit) := by
  simp only [rawProdMap, rawProd, semMor_fib, semMor_comp, semMor_pi1, semMor_pi2, wrapFibWitness]
  rw [evalClosedAppChoice_eq (EvalClosedApp.of_clam (Eval.unit _) : EvalClosedApp (.clam .unit) _ .unit)]

theorem soundMor_imDescParam {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof}
    (ihResp : SoundProofFull (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p)))
      hResp)
    (ihF : SoundMorFull (rawProd P E) Z f) :
    SoundMorFull (rawProd P (rawImComp E B p)) Z (.imDescParam P E B Z p f hResp) := by
  intro diag ⟨xP₁, ⟨b₁, ⟨⟩, es₁⟩, ut₁⟩ ⟨xP₂, ⟨b₂, ⟨⟩, es₂⟩, ut₂⟩ e hdiag hx
  rw [semOb_fib] at hx
  rcases hx with ⟨eP, eI, rfl, hxP, hI, hut₁, hut₂⟩
  simp only [semMor_bang, semOb_top] at hut₁ hut₂
  subst hut₁ hut₂
  rw [semOb_fib] at hI
  rcases hI with ⟨eB, eu, rfl, hb, hu, hes₁, hes₂⟩
  simp only [semOb_top] at hu
  subst hu
  simp only [semMor_true] at hes₁ hes₂
  have extractWit : ∀ (b : RawEl B) (es : Val),
      semOb .omega (semMor (.im E B p) B .omega b) (fun _ => True) es →
      ∃ e' ve eb, SndAppEval es .unit (.pair ve eb) ∧
        semOb E e' e' ve ∧ semOb B (semMor p E B e') b eb := by
    intro b es hes
    rw [semOb_omega] at hes
    rcases hes with ⟨fwd, bwd, hesEq, _, hbwd⟩
    rcases hbwd .unit trivial with ⟨w, hwApp, hwSem⟩
    have hwSnd : SndAppEval es .unit w := by
      rcases hwApp with ⟨b₀, env₀, rfl, hev⟩
      exact ⟨fwd, .clos b₀ env₀, hesEq, b₀, env₀, rfl, hev⟩
    rw [semMor_im] at hwSem
    rcases hwSem with ⟨e', ve, eb, rfl, hve, heb⟩
    exact ⟨e', ve, eb, hwSnd, hve, heb⟩
  have hEx₁ := extractWit b₁ es₁ hes₁
  have hEx₂ := extractWit b₂ es₂ hes₂
  let e₁ := Classical.epsilon (fun e' : RawEl E =>
    ∃ ve eb, SndAppEval es₁ .unit (.pair ve eb) ∧
      semOb E e' e' ve ∧ semOb B (semMor p E B e') b₁ eb)
  let e₂ := Classical.epsilon (fun e' : RawEl E =>
    ∃ ve eb, SndAppEval es₂ .unit (.pair ve eb) ∧
      semOb E e' e' ve ∧ semOb B (semMor p E B e') b₂ eb)
  have he₁Spec : ∃ ve₁ eb₁, SndAppEval es₁ .unit (.pair ve₁ eb₁) ∧
      semOb E e₁ e₁ ve₁ ∧ semOb B (semMor p E B e₁) b₁ eb₁ := Classical.epsilon_spec hEx₁
  have he₂Spec : ∃ ve₂ eb₂, SndAppEval es₂ .unit (.pair ve₂ eb₂) ∧
      semOb E e₂ e₂ ve₂ ∧ semOb B (semMor p E B e₂) b₂ eb₂ := Classical.epsilon_spec hEx₂
  rcases he₁Spec with ⟨ve₁, eb₁, hsnd₁, hve₁, heb₁⟩
  rcases he₂Spec with ⟨ve₂, eb₂, hsnd₂, hve₂, heb₂⟩
  change ∃ e', EvalClosedApp (compileRawMor diag (.imDescParam P E B Z p f hResp))
      (Val.tuple4 eP (Val.tuple4 eB .unit es₁ es₂) .unit .unit) e' ∧
      semOb Z (semMor (.imDescParam P E B Z p f hResp) (rawProd P (rawImComp E B p)) Z (xP₁, (b₁, (), es₁), .unit))
        (semMor (.imDescParam P E B Z p f hResp) (rawProd P (rawImComp E B p)) Z (xP₂, (b₂, (), es₂), .unit)) e'
  rw [semMor_imDescParam P E B Z p f hResp (.im E B p) (.bang P) (.bang (rawImComp E B p)) xP₁ b₁ es₁ .unit,
      semMor_imDescParam P E B Z p f hResp (.im E B p) (.bang P) (.bang (rawImComp E B p)) xP₂ b₂ es₂ .unit]
  cases Z with
  | top =>
    cases (semMor f (rawProd P E) .top (xP₁, e₁, .unit))
    cases (semMor f (rawProd P E) .top (xP₂, e₂, .unit))
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | nat =>
    rcases (perOps_sound B).sym_sound heb₂ with ⟨eb₂Sym, heb₂Sym, hB₂Sym⟩
    rcases (perOps_sound B).trans_sound hb hB₂Sym with ⟨ebR, hebR, hBR⟩
    rcases (perOps_sound B).trans_sound heb₁ hBR with ⟨eb₁₂, _, hB₁₂⟩
    let k : RawEl (.fib E E B p p) := (e₁, e₂, eb₁₂)
    let ek : Val := .tuple4 ve₁ ve₂ eb₁₂ eb₁₂
    have hkSem : semOb (.fib E E B p p) k k ek := by
      rw [semOb_fib]; exact ⟨ve₁, ve₂, rfl, hve₁, hve₂, hB₁₂, hB₁₂⟩
    have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₂, k, .unit)
        (.tuple4 eP ek .unit .unit) := by
      rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
    rcases ihResp.soundAt false (xP₁, k, .unit) (xP₂, k, .unit) (.tuple4 eP ek .unit .unit)
        (fun h => Bool.noConfusion h) hProdKSem with ⟨_, _, hNatSem⟩
    rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
        semMor_id, semMor_id, semMor_pi1, semMor_pi2] at hNatSem
    rw [semOb_nat] at hNatSem
    have hNatEq : semMor f (rawProd P E) .nat (xP₁, e₁, .unit) =
        semMor f (rawProd P E) .nat (xP₂, e₂, .unit) := hNatSem.1
    simp only [compileRawMor]
    have hdP : (diag || isDiscrete P) = true → xP₁ = xP₂ :=
      diag_or_discrete (fun hd => by have h := hdiag hd; cases h; rfl) hxP
    cases hdp : (diag || isDiscrete P) with
    | true =>
      simp only [if_true]
      have hxPEq : xP₁ = xP₂ := hdP hdp
      rw [← hxPEq] at hxP
      have hArgSem : semOb (rawProd P E) (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 eP ve₁ .unit .unit) := by
        rw [semOb_fib]; exact ⟨eP, ve₁, rfl, hxP, hve₁, by simp, by simp⟩
      rcases ihF true (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 eP ve₁ .unit .unit)
          (fun _ => rfl) hArgSem with ⟨e', he', hSemF⟩
      rw [semOb_nat] at hSemF
      refine ⟨e', EvalClosedApp.of_clam (Eval.app_closed he'
        (Eval.tuple4 (Eval.fst4 (Eval.var rfl))
          (Eval.fst (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var rfl))) (Eval.unit _) hsnd₁))
          (Eval.unit _) (Eval.unit _))), ?_⟩
      rw [semOb_nat]
      exact ⟨hNatEq, hSemF.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases (perOps_sound P).dom_sound hxP with ⟨hdomP, hselfP⟩
      have hArgSem : semOb (rawProd P E) (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 (self P xP₁) ve₁ .unit .unit) := by
        rw [semOb_fib]; exact ⟨self P xP₁, ve₁, rfl, hselfP, hve₁, by simp, by simp⟩
      rcases ihF true (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 (self P xP₁) ve₁ .unit .unit)
          (fun _ => rfl) hArgSem with ⟨e', he', hSemF⟩
      rw [semOb_nat] at hSemF
      refine ⟨e', EvalClosedApp.of_clam (Eval.app_closed he'
        (Eval.tuple4 (Eval.app_closed hdomP (Eval.fst4 (Eval.var rfl)))
          (Eval.fst (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var rfl))) (Eval.unit _) hsnd₁))
          (Eval.unit _) (Eval.unit _))), ?_⟩
      rw [semOb_nat]
      exact ⟨hNatEq, hSemF.2⟩
  | omega =>
    simp only [compileRawMor]
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have hEqP : xP₁ = xP₂ := by cases hxy; rfl
      have hB' : b₁ = b₂ := by cases hxy; rfl
      have hEs' : es₁ = es₂ := by cases hxy; rfl
      rw [hEqP, hB', hEs']
      exact ⟨.pair valId valId, eval_valIdOmegaExpr _, semOb_omega_valId _⟩
    | false =>
      rcases (perOps_sound B).sym_sound heb₂ with ⟨eb₂Sym, heb₂Sym, hB₂Sym⟩
      rcases (perOps_sound B).trans_sound hb hB₂Sym with ⟨ebR, hebR, hBR⟩
      rcases (perOps_sound B).trans_sound heb₁ hBR with ⟨eb₁₂, heb₁₂, hB₁₂⟩
      let k : RawEl (.fib E E B p p) := (e₁, e₂, eb₁₂)
      let ek : Val := .tuple4 ve₁ ve₂ eb₁₂ eb₁₂
      have hkSem : semOb (.fib E E B p p) k k ek := by
        rw [semOb_fib]; exact ⟨ve₁, ve₂, rfl, hve₁, hve₂, hB₁₂, hB₁₂⟩
      have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₂, k, .unit)
          (.tuple4 eP ek .unit .unit) := by
        rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
      rcases ihResp.soundAt false (xP₁, k, .unit) (xP₂, k, .unit) (.tuple4 eP ek .unit .unit)
          (fun h => Bool.noConfusion h) hProdKSem with ⟨eOm, heOm, hSemOm⟩
      rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
          semMor_id, semMor_id, semMor_pi1, semMor_pi2] at hSemOm
      rw [semOb_omega] at hSemOm
      rcases hSemOm with ⟨fwdOm, bwdOm, rfl, hfwdOm, hbwdOm⟩
      let hCall : Expr :=
        .letE (.app (.snd (.thd4 (.snd4 (.var 1)))) .unit)
        (.letE (.app (.snd (.fth4 (.snd4 (.var 2)))) .unit)
        (.letE (.app2 (perOps B).trans (.snd (.var 1))
                  (.app2 (perOps B).trans (.fst4 (.snd4 (.var 3))) (.app (perOps B).sym (.snd (.var 0)))))
          (.app (compileRawProof false hResp)
            (.tuple4 (.fst4 (.var 4))
              (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))
              .unit .unit))))
      let env0 := [Val.tuple4 eP (Val.tuple4 eB .unit es₁ es₂) .unit .unit]
      let bFwd := Expr.app (.fst hCall) (.var 0)
      let bBwd := Expr.app (.snd hCall) (.var 0)
      refine ⟨.pair (.clos bFwd env0) (.clos bBwd env0), ?_, ?_⟩
      · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam bFwd env0) (Eval.lam bBwd env0))
      · rw [semOb_omega]
        refine ⟨.clos bFwd env0, .clos bBwd env0, rfl, ?_, ?_⟩
        · intro a ha
          rcases hfwdOm a ha with ⟨b, hab, hb'⟩
          refine ⟨b, ⟨bFwd, env0, rfl, ?_⟩, hb'⟩
          exact Eval.app (Eval.fst
            (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var (idx := 1) rfl))) (Eval.unit _) hsnd₁)
            (Eval.letE (eval_snd_app_gen (Eval.fth4 (Eval.snd4 (Eval.var (idx := 2) rfl))) (Eval.unit _) hsnd₂)
            (Eval.letE
              (Eval.app2_closed heb₁₂ (Eval.snd (Eval.var (idx := 1) rfl))
                (Eval.app2_closed hebR (Eval.fst4 (Eval.snd4 (Eval.var (idx := 3) rfl)))
                  (Eval.app_closed heb₂Sym (Eval.snd (Eval.var (idx := 0) rfl)))))
              (Eval.app_closed heOm
                (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 4) rfl))
                  (Eval.tuple4 (Eval.fst (Eval.var (idx := 2) rfl)) (Eval.fst (Eval.var (idx := 1) rfl))
                    (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                  (Eval.unit _) (Eval.unit _)))))))
            (Eval.var rfl) hab
        · intro b hb'
          rcases hbwdOm b hb' with ⟨a, hba, ha⟩
          refine ⟨a, ⟨bBwd, env0, rfl, ?_⟩, ha⟩
          exact Eval.app (Eval.snd
            (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var (idx := 1) rfl))) (Eval.unit _) hsnd₁)
            (Eval.letE (eval_snd_app_gen (Eval.fth4 (Eval.snd4 (Eval.var (idx := 2) rfl))) (Eval.unit _) hsnd₂)
            (Eval.letE
              (Eval.app2_closed heb₁₂ (Eval.snd (Eval.var (idx := 1) rfl))
                (Eval.app2_closed hebR (Eval.fst4 (Eval.snd4 (Eval.var (idx := 3) rfl)))
                  (Eval.app_closed heb₂Sym (Eval.snd (Eval.var (idx := 0) rfl)))))
              (Eval.app_closed heOm
                (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 4) rfl))
                  (Eval.tuple4 (Eval.fst (Eval.var (idx := 2) rfl)) (Eval.fst (Eval.var (idx := 1) rfl))
                    (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                  (Eval.unit _) (Eval.unit _)))))))
            (Eval.var rfl) hba
  | fib _ _ _ _ _ | exp _ _ =>
    simp only [compileRawMor]
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have hEqP : xP₁ = xP₂ := by cases hxy; rfl
      have hB' : b₁ = b₂ := by cases hxy; rfl
      have hEs' : es₁ = es₂ := by cases hxy; rfl
      have hxP' : semOb P xP₂ xP₂ eP := hEqP ▸ hxP
      have hArgSem : semOb (rawProd P E) (xP₂, e₁, .unit) (xP₂, e₁, .unit) (.tuple4 eP ve₁ .unit .unit) := by
        rw [semOb_fib]; exact ⟨eP, ve₁, rfl, hxP', hve₁, by simp, by simp⟩
      rcases ihF true (xP₂, e₁, .unit) (xP₂, e₁, .unit) (.tuple4 eP ve₁ .unit .unit)
          (fun _ => rfl) hArgSem with ⟨e', he', hSemF⟩
      refine ⟨e', EvalClosedApp.of_clam (Eval.app_closed he'
        (Eval.tuple4 (Eval.fst4 (Eval.var rfl))
          (Eval.fst (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var rfl))) (Eval.unit _) hsnd₁))
          (Eval.unit _) (Eval.unit _))), ?_⟩
      have hEqE : e₁ = e₂ := by dsimp only [e₁, e₂]; rw [hB', hEs']
      have hSemF₂ : semOb _ (semMor f (rawProd P E) _ (xP₂, e₂, .unit))
          (semMor f (rawProd P E) _ (xP₂, e₂, .unit)) e' := hEqE ▸ hSemF
      rw [hEqP, hB', hEs']
      exact hSemF₂
    | false =>
      rcases (perOps_sound P).dom_sound hxP with ⟨hdomP, hselfP₁⟩
      rcases (perOps_sound P).cod_sound hxP with ⟨hcodP, hselfP₂⟩
      have hArg₁Sem : semOb (rawProd P E) (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 (self P xP₁) ve₁ .unit .unit) := by
        rw [semOb_fib]; exact ⟨self P xP₁, ve₁, rfl, hselfP₁, hve₁, by simp, by simp⟩
      have hArg₂Sem : semOb (rawProd P E) (xP₂, e₂, .unit) (xP₂, e₂, .unit) (.tuple4 (self P xP₂) ve₂ .unit .unit) := by
        rw [semOb_fib]; exact ⟨self P xP₂, ve₂, rfl, hselfP₂, hve₂, by simp, by simp⟩
      rcases ihF true (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 (self P xP₁) ve₁ .unit .unit)
          (fun _ => rfl) hArg₁Sem with ⟨vF, hvF, hsemF⟩
      rcases ihF true (xP₂, e₂, .unit) (xP₂, e₂, .unit) (.tuple4 (self P xP₂) ve₂ .unit .unit)
          (fun _ => rfl) hArg₂Sem with ⟨vG, hvG, hsemG⟩
      rcases (perOps_sound B).sym_sound heb₂ with ⟨eb₂Sym, heb₂Sym, hB₂Sym⟩
      rcases (perOps_sound B).trans_sound hb hB₂Sym with ⟨ebR, hebR, hBR⟩
      rcases (perOps_sound B).trans_sound heb₁ hBR with ⟨eb₁₂, heb₁₂, hB₁₂⟩
      let k : RawEl (.fib E E B p p) := (e₁, e₂, eb₁₂)
      let ek : Val := .tuple4 ve₁ ve₂ eb₁₂ eb₁₂
      have hkSem : semOb (.fib E E B p p) k k ek := by
        rw [semOb_fib]; exact ⟨ve₁, ve₂, rfl, hve₁, hve₂, hB₁₂, hB₁₂⟩
      have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₂, k, .unit)
          (.tuple4 eP ek .unit .unit) := by
        rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
      rcases ihResp.soundAt false (xP₁, k, .unit) (xP₂, k, .unit) (.tuple4 eP ek .unit .unit)
          (fun h => Bool.noConfusion h) hProdKSem with ⟨eZ, heZ, hsemZ⟩
      rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
          semMor_id, semMor_id, semMor_pi1, semMor_pi2] at hsemZ
      let w₁ := Val.pair ve₁ eb₁
      let w₂ := Val.pair ve₂ eb₂
      let eIn := Val.tuple4 eP (Val.tuple4 eB .unit es₁ es₂) .unit .unit
      let envTh := [w₂, w₁, eIn]
      let thBody :=
        Expr.letE (.app2 (perOps B).trans (.snd (.var 2))
                    (.app2 (perOps B).trans (.fst4 (.snd4 (.var 3))) (.app (perOps B).sym (.snd (.var 1)))))
          (.app (compileRawProof false hResp)
            (.tuple4 (.fst4 (.var 4))
              (.tuple4 (.fst (.var 3)) (.fst (.var 2)) (.var 0) (.var 0))
              .unit .unit))
      have hThEval : AppEval (.clos thBody envTh) .unit eZ :=
        ⟨thBody, envTh, rfl,
          Eval.letE
            (Eval.app2_closed heb₁₂ (Eval.snd (Eval.var (idx := 2) rfl))
              (Eval.app2_closed hebR (Eval.fst4 (Eval.snd4 (Eval.var (idx := 3) rfl)))
                (Eval.app_closed heb₂Sym (Eval.snd (Eval.var (idx := 1) rfl)))))
            (Eval.app_closed heZ
              (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 4) rfl))
                (Eval.tuple4 (Eval.fst (Eval.var (idx := 3) rfl)) (Eval.fst (Eval.var (idx := 2) rfl))
                  (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                (Eval.unit _) (Eval.unit _)))⟩
      rcases (perOps_sound _).lazyEq_sound hsemF hsemG ⟨eZ, hThEval, hsemZ⟩ with ⟨e', he', hsem'⟩
      refine ⟨e', EvalClosedApp.of_clam ?_, hsem'⟩
      exact Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var rfl))) (Eval.unit _) hsnd₁)
        (Eval.letE (eval_snd_app_gen (Eval.fth4 (Eval.snd4 (Eval.var (idx := 1) rfl))) (Eval.unit _) hsnd₂)
        (Eval.app3_closed he'
          (Eval.app_closed hvF (Eval.tuple4 (Eval.app_closed hdomP (Eval.fst4 (Eval.var (idx := 2) rfl)))
            (Eval.fst (Eval.var (idx := 1) rfl)) (Eval.unit _) (Eval.unit _)))
          (Eval.app_closed hvG (Eval.tuple4 (Eval.app_closed hcodP (Eval.fst4 (Eval.var (idx := 2) rfl)))
            (Eval.fst (Eval.var (idx := 0) rfl)) (Eval.unit _) (Eval.unit _)))
          (Eval.lam thBody envTh)))

theorem soundMor_omega {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (ihMono : SoundProofFull (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) mono) :
    SoundMorFull (.fib Y .top .omega (.chi X Y f mono) .true) X (.omega X Y f mono) := by
  intro diag ⟨y₁, ⟨⟩, es₁⟩ ⟨y₂, ⟨⟩, es₂⟩ e hdiag hx
  rw [semOb_fib] at hx
  rcases hx with ⟨ea, eb, rfl, hy, _, hes₁, hes₂⟩
  simp only [semMor_true] at hes₁ hes₂
  have extractWit : ∀ (y : RawEl Y) (es : Val),
      semOb .omega (semMor (.chi X Y f mono) Y .omega y) (fun _ => True) es →
      ∃ x vx ef, SndAppEval es .unit (.pair vx ef) ∧
        semOb X x x vx ∧ semOb Y (semMor f X Y x) y ef := by
    intro y es hes
    rw [semOb_omega] at hes
    rcases hes with ⟨fwd, bwd, hesEq, _, hbwd⟩
    rcases hbwd .unit trivial with ⟨w, hwApp, hwSem⟩
    have hwSnd : SndAppEval es .unit w := by
      rcases hwApp with ⟨b, env, rfl, hev⟩
      exact ⟨fwd, .clos b env, hesEq, b, env, rfl, hev⟩
    rw [semMor_chi] at hwSem
    rcases hwSem with ⟨x, vx, ef, rfl, hvx, hef⟩
    exact ⟨x, vx, ef, hwSnd, hvx, hef⟩
  have hEx₁ : ∃ x : RawEl X, ∃ vx ef, SndAppEval es₁ .unit (.pair vx ef) ∧
      semOb X x x vx ∧ semOb Y (semMor f X Y x) y₁ ef := by
    rcases extractWit y₁ es₁ hes₁ with ⟨x, vx, ef, h⟩
    exact ⟨x, vx, ef, h⟩
  have hEx₂ : ∃ x : RawEl X, ∃ vx ef, SndAppEval es₂ .unit (.pair vx ef) ∧
      semOb X x x vx ∧ semOb Y (semMor f X Y x) y₂ ef := by
    rcases extractWit y₂ es₂ hes₂ with ⟨x, vx, ef, h⟩
    exact ⟨x, vx, ef, h⟩
  let x₁ := Classical.epsilon (fun x : RawEl X => ∃ vx ef, SndAppEval es₁ .unit (.pair vx ef) ∧
      semOb X x x vx ∧ semOb Y (semMor f X Y x) y₁ ef)
  let x₂ := Classical.epsilon (fun x : RawEl X => ∃ vx ef, SndAppEval es₂ .unit (.pair vx ef) ∧
      semOb X x x vx ∧ semOb Y (semMor f X Y x) y₂ ef)
  have hx₁Spec : ∃ vx₁ ef₁, SndAppEval es₁ .unit (.pair vx₁ ef₁) ∧
      semOb X x₁ x₁ vx₁ ∧ semOb Y (semMor f X Y x₁) y₁ ef₁ := Classical.epsilon_spec hEx₁
  have hx₂Spec : ∃ vx₂ ef₂, SndAppEval es₂ .unit (.pair vx₂ ef₂) ∧
      semOb X x₂ x₂ vx₂ ∧ semOb Y (semMor f X Y x₂) y₂ ef₂ := Classical.epsilon_spec hEx₂
  rcases hx₁Spec with ⟨vx₁, ef₁, hsnd₁, hvx₁, hef₁⟩
  rcases hx₂Spec with ⟨vx₂, ef₂, hsnd₂, hvx₂, hef₂⟩
  rcases (perOps_sound Y).sym_sound hef₂ with ⟨ef₂Sym, hef₂Sym, hY₂Sym⟩
  rcases (perOps_sound Y).trans_sound hy hY₂Sym with ⟨efR, hefR, hYR⟩
  rcases (perOps_sound Y).trans_sound hef₁ hYR with ⟨efMid, hefMid, hYMid⟩
  have hFibPair : semOb (.fib X X Y f f) (x₁, x₂, efMid) (x₁, x₂, efMid) (Val.tuple4 vx₁ vx₂ efMid efMid) := by
    rw [semOb_fib]
    exact ⟨vx₁, vx₂, rfl, hvx₁, hvx₂, hYMid, hYMid⟩
  rcases ihMono.soundAt true (x₁, x₂, efMid) (x₁, x₂, efMid) (Val.tuple4 vx₁ vx₂ efMid efMid)
      (fun _ => rfl) hFibPair with ⟨eX, heX, hSemX⟩
  simp only [semMor_pi1, semMor_pi2] at hSemX
  simp only [semMor_omega_gen]
  change ∃ e', EvalClosedApp (compileRawMor diag (.omega X Y f mono))
      (Val.tuple4 ea eb es₁ es₂) e' ∧ semOb X x₁ x₂ e'
  cases X with
  | top =>
    cases x₁; cases x₂
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
  | nat =>
    rw [semOb_nat] at hSemX hvx₁
    have hxEq : x₁ = x₂ := hSemX.1
    rw [← hxEq]
    refine ⟨vx₁, ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.fst (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hsnd₁))
    · rw [semOb_nat]
      exact ⟨rfl, hvx₁.2⟩
  | omega =>
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have hEq : x₁ = x₂ := by
        have : y₁ = y₂ := by cases hxy; rfl
        have : es₁ = es₂ := by cases hxy; rfl
        subst this
        cases hxy; rfl
      rw [hEq]
      exact ⟨.pair valId valId, eval_valIdOmegaExpr _, by simpa [compileRawMor] using semOb_omega_valId x₂⟩
    | false =>
      refine ⟨eX, ?_, hSemX⟩
      exact EvalClosedApp.of_clam
        (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hsnd₁)
        (Eval.letE (eval_snd_app_gen (Eval.fth4 (Eval.var (idx := 1) rfl)) (Eval.unit _) hsnd₂)
        (Eval.letE
          (Eval.app2_closed hefMid (Eval.snd (Eval.var (idx := 1) rfl))
            (Eval.app2_closed hefR (Eval.fst4 (Eval.var (idx := 2) rfl))
              (Eval.app_closed hef₂Sym (Eval.snd (Eval.var (idx := 0) rfl)))))
          (Eval.app_closed heX
            (Eval.tuple4 (Eval.fst (Eval.var (idx := 2) rfl)) (Eval.fst (Eval.var (idx := 1) rfl))
              (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))))))
  | fib _ _ _ _ _ | exp _ _ =>
    cases diag with
    | true =>
      have hxy := hdiag rfl
      have hEq : x₁ = x₂ := by cases hxy; rfl
      rw [hEq] at hvx₁ ⊢
      exact ⟨vx₁, EvalClosedApp.of_clam
        (Eval.fst (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hsnd₁)), hvx₁⟩
    | false =>
      refine ⟨eX, ?_, hSemX⟩
      exact EvalClosedApp.of_clam
        (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hsnd₁)
        (Eval.letE (eval_snd_app_gen (Eval.fth4 (Eval.var (idx := 1) rfl)) (Eval.unit _) hsnd₂)
        (Eval.letE
          (Eval.app2_closed hefMid (Eval.snd (Eval.var (idx := 1) rfl))
            (Eval.app2_closed hefR (Eval.fst4 (Eval.var (idx := 2) rfl))
              (Eval.app_closed hef₂Sym (Eval.snd (Eval.var (idx := 0) rfl)))))
          (Eval.app_closed heX
            (Eval.tuple4 (Eval.fst (Eval.var (idx := 2) rfl)) (Eval.fst (Eval.var (idx := 1) rfl))
              (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))))))

-- ============================================================
-- Proof soundness cases
-- ============================================================

theorem soundProof_refl {X Y : RawOb} {f : RawMor} (ihF : SoundMorFull X Y f) :
    SoundProofFull X Y f f (.refl X Y f) where
  soundF := ihF
  soundG := ihF
  soundAt := ihF
  extEq := fun _ _ _ _ => rfl

private def isFibOrExp : RawOb → Prop
  | .fib _ _ _ _ _ | .exp _ _ => True
  | _ => False

private theorem compileRawProof_sym_nonDiscrete
    (d : Bool) (X Y : RawOb) (f g : RawMor) (p : RawProof)
    (hpExt : isExtEq p = false)
    (hY : isFibOrExp Y) :
    compileRawProof d (.sym X Y f g p) =
      let oy := perOps Y
      if d || isDiscrete X then
        .clam (.app (.app (.app oy.lazyEq
          (.app (compileRawMor true g) (.var 0)))
          (.app (compileRawMor true f) (.var 0)))
          (.lam (.app oy.sym (.app (compileRawProof true p) (.var 1)))))
      else
        let ox := perOps X
        .clam (.app (.app (.app oy.lazyEq
          (.app (compileRawMor true g) (.app ox.dom (.var 0))))
          (.app (compileRawMor true f) (.app ox.cod (.var 0))))
          (.lam (.app oy.sym (.app (compileRawProof false p) (.app ox.sym (.var 1)))))) := by
  cases Y with
  | top | nat | omega => contradiction
  | fib _ _ _ _ _ | exp _ _ =>
    simp only [compileRawProof, hpExt, Bool.false_eq_true, ↓reduceIte]

private theorem soundAt_sym_lazy {X Y : RawOb} {f g : RawMor} {p : RawProof}
    (ihP : SoundProofFull X Y f g p) (hpExt : isExtEq p = false)
    (hY : isFibOrExp Y)
    (diag : Bool) (x₁ x₂ : RawEl X) (e : Val)
    (hdiag : diag = true → x₁ = x₂) (hx : semOb X x₁ x₂ e) :
    ∃ e', EvalClosedApp (compileRawProof diag (.sym X Y f g p)) e e' ∧
      semOb Y (semMor g X Y x₁) (semMor f X Y x₂) e' := by
  have hd : (diag || isDiscrete X) = true → x₁ = x₂ := diag_or_discrete hdiag hx
  rw [compileRawProof_sym_nonDiscrete diag X Y f g p hpExt hY]
  cases hdx : (diag || isDiscrete X) with
  | true =>
    simp only [if_true]
    have hxEq := hd hdx
    subst hxEq
    rcases ihP.soundG true x₁ x₁ e (fun _ => rfl) hx with ⟨vF, hvF, hsemF⟩
    rcases ihP.soundF true x₁ x₁ e (fun _ => rfl) hx with ⟨vG, hvG, hsemG⟩
    let thBody := Expr.app (perOps Y).sym (.app (compileRawProof true p) (.var 1))
    have hP : ∃ vP, AppEval (.clos thBody [e]) .unit vP ∧
        semOb Y (semMor g X Y x₁) (semMor f X Y x₁) vP := by
      rcases ihP.soundAt true x₁ x₁ e (fun _ => rfl) hx with ⟨ep, hep', hy⟩
      rcases (perOps_sound Y).sym_sound hy with ⟨eP, heP, hySym⟩
      exact ⟨eP, ⟨thBody, [e], rfl, Eval.app_closed heP (Eval.app_closed hep' (Eval.var (idx := 1) rfl))⟩, hySym⟩
    rcases (perOps_sound Y).lazyEq_sound hsemF hsemG hP with ⟨e', he', hsem'⟩
    exact ⟨e', EvalClosedApp.of_clam (Eval.app3_closed he'
      (Eval.app_closed hvF (Eval.var rfl))
      (Eval.app_closed hvG (Eval.var rfl))
      (Eval.lam thBody [e])), hsem'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases (perOps_sound X).dom_sound hx with ⟨hdomEval, hdomSem⟩
    rcases (perOps_sound X).cod_sound hx with ⟨hcodEval, hcodSem⟩
    rcases ihP.soundG true x₁ x₁ (self X x₁) (fun _ => rfl) hdomSem with ⟨vF, hvF, hsemF⟩
    rcases ihP.soundF true x₂ x₂ (self X x₂) (fun _ => rfl) hcodSem with ⟨vG, hvG, hsemG⟩
    let thBody := Expr.app (perOps Y).sym (.app (compileRawProof false p) (.app (perOps X).sym (.var 1)))
    have hP : ∃ vP, AppEval (.clos thBody [e]) .unit vP ∧
        semOb Y (semMor g X Y x₁) (semMor f X Y x₂) vP := by
      rcases (perOps_sound X).sym_sound hx with ⟨eSym, heSym, hxSym⟩
      rcases ihP.soundAt false x₂ x₁ eSym (fun h => Bool.noConfusion h) hxSym with ⟨ep, hep', hy⟩
      rcases (perOps_sound Y).sym_sound hy with ⟨eP, heP, hySym⟩
      exact ⟨eP, ⟨thBody, [e], rfl, Eval.app_closed heP (Eval.app_closed hep'
        (Eval.app_closed heSym (Eval.var (idx := 1) rfl)))⟩, hySym⟩
    rcases (perOps_sound Y).lazyEq_sound hsemF hsemG hP with ⟨e', he', hsem'⟩
    exact ⟨e', EvalClosedApp.of_clam (Eval.app3_closed he'
      (Eval.app_closed hvF (Eval.app_closed hdomEval (Eval.var rfl)))
      (Eval.app_closed hvG (Eval.app_closed hcodEval (Eval.var rfl)))
      (Eval.lam thBody [e])), hsem'⟩

theorem soundProof_sym {X Y : RawOb} {f g : RawMor} {p : RawProof}
    (ihP : SoundProofFull X Y f g p) :
    SoundProofFull X Y g f (.sym X Y f g p) where
  soundF := ihP.soundG
  soundG := ihP.soundF
  extEq := by
    intro hExt x ex hx
    simp only [isExtEq, Bool.or_eq_true] at hExt
    rcases hExt with hdY | hp
    · rcases ihP.soundAt false x x ex (fun h => Bool.noConfusion h) hx with ⟨_, _, hy⟩
      exact (eq_of_isDiscrete hdY hy).symm
    · exact (ihP.extEq hp x ex hx).symm
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    have hd : (diag || isDiscrete X) = true → x₁ = x₂ := diag_or_discrete hdiag hx
    cases Y with
    | top =>
      cases (semMor g X .top x₁); cases (semMor f X .top x₂)
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      rcases ihP.soundG (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
      rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
      rcases ihP.soundAt false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hy₂⟩
      rw [semOb_nat] at hy hy₂
      refine ⟨e', he', ?_⟩
      rw [semOb_nat]
      exact ⟨hy.1.trans hy₂.1.symm, hy.2⟩
    | omega =>
      simp only [compileRawProof]
      cases hep : isExtEq p with
      | true =>
        simp only [↓reduceIte]
        rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        have hfg₂ := ihP.extEq hep x₂ (self X x₂) hself₂
        cases hdx : (diag || isDiscrete X) with
        | true =>
          have hxEq := hd hdx
          subst hxEq
          rw [hfg₂]
          exact ⟨.pair valId valId, eval_valIdOmegaExpr e, semOb_omega_valId _⟩
        | false =>
          rcases ihP.soundG false x₁ x₂ e (fun h => Bool.noConfusion h) hx with ⟨e', he', hy⟩
          rw [← hfg₂] at hy
          exact ⟨e', he', hy⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hdx : (diag || isDiscrete X) with
        | true =>
          have hxEq := hd hdx
          subst hxEq
          rcases ihP.soundAt true x₁ x₁ e (fun _ => rfl) hx with ⟨ep, hep', hom⟩
          rw [semOb_omega] at hom
          rcases hom with ⟨fwd, bwd, rfl, hfwd, hbwd⟩
          let b₁ := Expr.app (.snd (.app (compileRawProof true p) (.var 1))) (.var 0)
          let b₂ := Expr.app (.fst (.app (compileRawProof true p) (.var 1))) (.var 0)
          refine ⟨.pair (.clos b₁ [e]) (.clos b₂ [e]), ?_, ?_⟩
          · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam b₁ _) (Eval.lam b₂ _))
          · rw [semOb_omega]
            refine ⟨.clos b₁ [e], .clos b₂ [e], rfl, ?_, ?_⟩
            · intro a ha
              rcases hbwd a ha with ⟨b, hba, hb⟩
              exact ⟨b, ⟨b₁, [e], rfl,
                Eval.app (Eval.snd (Eval.app_closed hep' (Eval.var (idx := 1) rfl))) (Eval.var rfl) hba⟩, hb⟩
            · intro b hb
              rcases hfwd b hb with ⟨a, hab, ha⟩
              exact ⟨a, ⟨b₂, [e], rfl,
                Eval.app (Eval.fst (Eval.app_closed hep' (Eval.var (idx := 1) rfl))) (Eval.var rfl) hab⟩, ha⟩
        | false =>
          rcases (perOps_sound X).sym_sound hx with ⟨eSym, heSym, hxSym⟩
          rcases ihP.soundAt false x₂ x₁ eSym (fun h => Bool.noConfusion h) hxSym with ⟨ep, hep', hom⟩
          rw [semOb_omega] at hom
          rcases hom with ⟨fwd, bwd, rfl, hfwd, hbwd⟩
          let b₁ := Expr.app (.snd (.app (compileRawProof false p) (.app (perOps X).sym (.var 1)))) (.var 0)
          let b₂ := Expr.app (.fst (.app (compileRawProof false p) (.app (perOps X).sym (.var 1)))) (.var 0)
          refine ⟨.pair (.clos b₁ [e]) (.clos b₂ [e]), ?_, ?_⟩
          · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam b₁ _) (Eval.lam b₂ _))
          · rw [semOb_omega]
            refine ⟨.clos b₁ [e], .clos b₂ [e], rfl, ?_, ?_⟩
            · intro a ha
              rcases hbwd a ha with ⟨b, hba, hb⟩
              exact ⟨b, ⟨b₁, [e], rfl,
                Eval.app (Eval.snd (Eval.app_closed hep' (Eval.app_closed heSym (Eval.var (idx := 1) rfl))))
                  (Eval.var rfl) hba⟩, hb⟩
            · intro b hb
              rcases hfwd b hb with ⟨a, hab, ha⟩
              exact ⟨a, ⟨b₂, [e], rfl,
                Eval.app (Eval.fst (Eval.app_closed hep' (Eval.app_closed heSym (Eval.var (idx := 1) rfl))))
                  (Eval.var rfl) hab⟩, ha⟩
    | fib _ _ _ _ _ | exp _ _ =>
      cases hep : isExtEq p with
      | true =>
        simp only [compileRawProof, hep, ↓reduceIte]
        rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        have hfg₂ := ihP.extEq hep x₂ (self X x₂) hself₂
        rcases ihP.soundG (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
        rw [← hfg₂] at hy
        exact ⟨e', he', hy⟩
      | false =>
        exact soundAt_sym_lazy ihP hep trivial diag x₁ x₂ e hdiag hx

private theorem compileRawProof_trans_nonDiscrete
    (d : Bool) (X Y : RawOb) (f g h : RawMor) (p q : RawProof)
    (hm : matchDiagEqProj X f h = false)
    (hpExt : isExtEq p = false) (hqExt : isExtEq q = false)
    (hY : isFibOrExp Y) :
    compileRawProof d (.trans X Y f g h p q) =
      let oy := perOps Y
      if d || isDiscrete X then
        .clam (.app (.app (.app oy.lazyEq
          (.app (compileRawMor true f) (.var 0)))
          (.app (compileRawMor true h) (.var 0)))
          (.lam (.app2 oy.trans
            (.app (compileRawProof true p) (.var 1))
            (.app (compileRawProof true q) (.var 1)))))
      else
        let ox := perOps X
        .clam (.app (.app (.app oy.lazyEq
          (.app (compileRawMor true f) (.app ox.dom (.var 0))))
          (.app (compileRawMor true h) (.app ox.cod (.var 0))))
          (.lam (.app2 oy.trans
            (.app (compileRawProof true p) (.app ox.dom (.var 1)))
            (.app (compileRawProof false q) (.var 1))))) := by
  cases Y with
  | top | nat | omega => contradiction
  | fib _ _ _ _ _ | exp _ _ =>
    simp only [compileRawProof, hm, hpExt, hqExt, Bool.false_eq_true, Bool.and_self, ↓reduceIte]

private theorem soundAt_trans_lazy {X Y : RawOb} {f g h : RawMor} {p q : RawProof}
    (ihP : SoundProofFull X Y f g p) (ihQ : SoundProofFull X Y g h q)
    (hm : matchDiagEqProj X f h = false)
    (hpExt : isExtEq p = false) (hqExt : isExtEq q = false)
    (hY : isFibOrExp Y)
    (diag : Bool) (x₁ x₂ : RawEl X) (e : Val)
    (hdiag : diag = true → x₁ = x₂) (hx : semOb X x₁ x₂ e) :
    ∃ e', EvalClosedApp (compileRawProof diag (.trans X Y f g h p q)) e e' ∧
      semOb Y (semMor f X Y x₁) (semMor h X Y x₂) e' := by
  have hd : (diag || isDiscrete X) = true → x₁ = x₂ := diag_or_discrete hdiag hx
  rw [compileRawProof_trans_nonDiscrete diag X Y f g h p q hm hpExt hqExt hY]
  cases hdx : (diag || isDiscrete X) with
  | true =>
    simp only [if_true]
    have hxEq := hd hdx
    subst hxEq
    rcases ihP.soundF true x₁ x₁ e (fun _ => rfl) hx with ⟨vF, hvF, hsemF⟩
    rcases ihQ.soundG true x₁ x₁ e (fun _ => rfl) hx with ⟨vG, hvG, hsemG⟩
    let thBody := Expr.app2 (perOps Y).trans
      (.app (compileRawProof true p) (.var 1))
      (.app (compileRawProof true q) (.var 1))
    have hP : ∃ vP, AppEval (.clos thBody [e]) .unit vP ∧
        semOb Y (semMor f X Y x₁) (semMor h X Y x₁) vP := by
      rcases ihP.soundAt true x₁ x₁ e (fun _ => rfl) hx with ⟨ep, hep', hyP⟩
      rcases ihQ.soundAt true x₁ x₁ e (fun _ => rfl) hx with ⟨eq', heq', hyQ⟩
      rcases (perOps_sound Y).trans_sound hyP hyQ with ⟨eP, heP, hy⟩
      exact ⟨eP, ⟨thBody, [e], rfl, Eval.app2_closed heP (Eval.app_closed hep' (Eval.var (idx := 1) rfl))
        (Eval.app_closed heq' (Eval.var (idx := 1) rfl))⟩, hy⟩
    rcases (perOps_sound Y).lazyEq_sound hsemF hsemG hP with ⟨e', he', hsem'⟩
    exact ⟨e', EvalClosedApp.of_clam (Eval.app3_closed he'
      (Eval.app_closed hvF (Eval.var rfl))
      (Eval.app_closed hvG (Eval.var rfl))
      (Eval.lam thBody [e])), hsem'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases (perOps_sound X).dom_sound hx with ⟨hdomEval, hdomSem⟩
    rcases (perOps_sound X).cod_sound hx with ⟨hcodEval, hcodSem⟩
    rcases ihP.soundF true x₁ x₁ (self X x₁) (fun _ => rfl) hdomSem with ⟨vF, hvF, hsemF⟩
    rcases ihQ.soundG true x₂ x₂ (self X x₂) (fun _ => rfl) hcodSem with ⟨vG, hvG, hsemG⟩
    let thBody := Expr.app2 (perOps Y).trans
      (.app (compileRawProof true p) (.app (perOps X).dom (.var 1)))
      (.app (compileRawProof false q) (.var 1))
    have hP : ∃ vP, AppEval (.clos thBody [e]) .unit vP ∧
        semOb Y (semMor f X Y x₁) (semMor h X Y x₂) vP := by
      rcases ihP.soundAt true x₁ x₁ (self X x₁) (fun _ => rfl) hdomSem with ⟨ep, hep', hyP⟩
      rcases ihQ.soundAt false x₁ x₂ e (fun h => Bool.noConfusion h) hx with ⟨eq', heq', hyQ⟩
      rcases (perOps_sound Y).trans_sound hyP hyQ with ⟨eP, heP, hy⟩
      exact ⟨eP, ⟨thBody, [e], rfl, Eval.app2_closed heP
        (Eval.app_closed hep' (Eval.app_closed hdomEval (Eval.var (idx := 1) rfl)))
        (Eval.app_closed heq' (Eval.var (idx := 1) rfl))⟩, hy⟩
    rcases (perOps_sound Y).lazyEq_sound hsemF hsemG hP with ⟨e', he', hsem'⟩
    exact ⟨e', EvalClosedApp.of_clam (Eval.app3_closed he'
      (Eval.app_closed hvF (Eval.app_closed hdomEval (Eval.var rfl)))
      (Eval.app_closed hvG (Eval.app_closed hcodEval (Eval.var rfl)))
      (Eval.lam thBody [e])), hsem'⟩

theorem soundProof_trans {X Y : RawOb} {f g h : RawMor} {p q : RawProof}
    (wfX : WfOb X) (wfF : WfMor f X Y) (wfH : WfMor h X Y)
    (ihP : SoundProofFull X Y f g p) (ihQ : SoundProofFull X Y g h q) :
    SoundProofFull X Y f h (.trans X Y f g h p q) where
  soundF := ihP.soundF
  soundG := ihQ.soundG
  extEq := by
    intro hExt x ex hx
    simp only [isExtEq, Bool.or_eq_true, Bool.and_eq_true] at hExt
    rcases hExt with hdY | ⟨hp, hq⟩
    · rcases ihP.soundAt false x x ex (fun h => Bool.noConfusion h) hx with ⟨_, _, hyP⟩
      rcases ihQ.soundAt false x x ex (fun h => Bool.noConfusion h) hx with ⟨_, _, hyQ⟩
      exact (eq_of_isDiscrete hdY hyP).trans (eq_of_isDiscrete hdY hyQ)
    · exact (ihP.extEq hp x ex hx).trans (ihQ.extEq hq x ex hx)
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    by_cases hm : matchDiagEqProj X f h = true
    · simp only [compileRawProof, hm, ↓reduceIte]
      exact sound_compileDiagEqProj wfX wfF wfH hm diag x₁ x₂ e hdiag hx
    · have hd : (diag || isDiscrete X) = true → x₁ = x₂ := diag_or_discrete hdiag hx
      cases Y with
      | top =>
        simp only [compileRawProof, hm, Bool.false_eq_true, ↓reduceIte]
        cases (semMor f X .top x₁); cases (semMor h X .top x₂)
        exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
      | nat =>
        simp only [compileRawProof, hm, Bool.false_eq_true, ↓reduceIte]
        rcases ihP.soundF (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
        rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        rcases ihP.soundAt false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hyP⟩
        rcases ihQ.soundAt false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hyQ⟩
        rw [semOb_nat] at hy hyP hyQ
        refine ⟨e', he', ?_⟩
        rw [semOb_nat]
        exact ⟨hy.1.trans (hyP.1.trans hyQ.1), hy.2⟩
      | omega =>
        simp only [compileRawProof, hm, Bool.false_eq_true, ↓reduceIte]
        cases hep : isExtEq p <;> cases heq : isExtEq q
        · cases hdx : (diag || isDiscrete X) with
          | true =>
            have hxEq := hd hdx
            subst hxEq
            rcases ihP.soundAt true x₁ x₁ e (fun _ => rfl) hx with ⟨ep, hep', homP⟩
            rcases ihQ.soundAt true x₁ x₁ e (fun _ => rfl) hx with ⟨eq', heq', homQ⟩
            rw [semOb_omega] at homP homQ
            rcases homP with ⟨fwdP, bwdP, rfl, hfwdP, hbwdP⟩
            rcases homQ with ⟨fwdQ, bwdQ, rfl, hfwdQ, hbwdQ⟩
            let b₁ := Expr.app (.fst (.app (compileRawProof true q) (.var 1)))
              (.app (.fst (.app (compileRawProof true p) (.var 1))) (.var 0))
            let b₂ := Expr.app (.snd (.app (compileRawProof true p) (.var 1)))
              (.app (.snd (.app (compileRawProof true q) (.var 1))) (.var 0))
            refine ⟨.pair (.clos b₁ [e]) (.clos b₂ [e]), ?_, ?_⟩
            · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam b₁ _) (Eval.lam b₂ _))
            · rw [semOb_omega]
              refine ⟨.clos b₁ [e], .clos b₂ [e], rfl, ?_, ?_⟩
              · intro a ha
                rcases hfwdP a ha with ⟨b, hab, hb⟩
                rcases hfwdQ b hb with ⟨c, hbc, hc⟩
                exact ⟨c, ⟨b₁, [e], rfl,
                  Eval.app (Eval.fst (Eval.app_closed heq' (Eval.var (idx := 1) rfl)))
                    (Eval.app (Eval.fst (Eval.app_closed hep' (Eval.var (idx := 1) rfl))) (Eval.var rfl) hab) hbc⟩, hc⟩
              · intro c hc
                rcases hbwdQ c hc with ⟨b, hcb, hb⟩
                rcases hbwdP b hb with ⟨a, hba, ha⟩
                exact ⟨a, ⟨b₂, [e], rfl,
                  Eval.app (Eval.snd (Eval.app_closed hep' (Eval.var (idx := 1) rfl)))
                    (Eval.app (Eval.snd (Eval.app_closed heq' (Eval.var (idx := 1) rfl))) (Eval.var rfl) hcb) hba⟩, ha⟩
          | false =>
            rcases (perOps_sound X).dom_sound hx with ⟨hdom, hself₁⟩
            rcases ihP.soundAt true x₁ x₁ (self X x₁) (fun _ => rfl) hself₁ with ⟨ep, hep', homP⟩
            rcases ihQ.soundAt false x₁ x₂ e (fun h => Bool.noConfusion h) hx with ⟨eq', heq', homQ⟩
            rw [semOb_omega] at homP homQ
            rcases homP with ⟨fwdP, bwdP, rfl, hfwdP, hbwdP⟩
            rcases homQ with ⟨fwdQ, bwdQ, rfl, hfwdQ, hbwdQ⟩
            let b₁ := Expr.app (.fst (.app (compileRawProof false q) (.var 1)))
              (.app (.fst (.app (compileRawProof true p) (.app (perOps X).dom (.var 1)))) (.var 0))
            let b₂ := Expr.app (.snd (.app (compileRawProof true p) (.app (perOps X).dom (.var 1))))
              (.app (.snd (.app (compileRawProof false q) (.var 1))) (.var 0))
            refine ⟨.pair (.clos b₁ [e]) (.clos b₂ [e]), ?_, ?_⟩
            · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam b₁ _) (Eval.lam b₂ _))
            · rw [semOb_omega]
              refine ⟨.clos b₁ [e], .clos b₂ [e], rfl, ?_, ?_⟩
              · intro a ha
                rcases hfwdP a ha with ⟨b, hab, hb⟩
                rcases hfwdQ b hb with ⟨c, hbc, hc⟩
                exact ⟨c, ⟨b₁, [e], rfl,
                  Eval.app (Eval.fst (Eval.app_closed heq' (Eval.var (idx := 1) rfl)))
                    (Eval.app (Eval.fst (Eval.app_closed hep' (Eval.app_closed hdom (Eval.var (idx := 1) rfl))))
                      (Eval.var rfl) hab) hbc⟩, hc⟩
              · intro c hc
                rcases hbwdQ c hc with ⟨b, hcb, hb⟩
                rcases hbwdP b hb with ⟨a, hba, ha⟩
                exact ⟨a, ⟨b₂, [e], rfl,
                  Eval.app (Eval.snd (Eval.app_closed hep' (Eval.app_closed hdom (Eval.var (idx := 1) rfl))))
                    (Eval.app (Eval.snd (Eval.app_closed heq' (Eval.var (idx := 1) rfl))) (Eval.var rfl) hcb) hba⟩, ha⟩
        · rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
          have hgh₂ := ihQ.extEq heq x₂ (self X x₂) hself₂
          rcases ihP.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
          rw [hgh₂] at hy
          exact ⟨e', he', hy⟩
        · rcases (perOps_sound X).dom_sound hx with ⟨_, hself₁⟩
          have hfg₁ := ihP.extEq hep x₁ (self X x₁) hself₁
          rcases ihQ.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
          rw [← hfg₁] at hy
          exact ⟨e', he', hy⟩
        · rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
          have hfh₂ := (ihP.extEq hep x₂ (self X x₂) hself₂).trans (ihQ.extEq heq x₂ (self X x₂) hself₂)
          cases hdx : (diag || isDiscrete X) with
          | true =>
            have hxEq := hd hdx
            subst hxEq
            rw [hfh₂]
            exact ⟨.pair valId valId, eval_valIdOmegaExpr e, semOb_omega_valId _⟩
          | false =>
            rcases ihP.soundF false x₁ x₂ e (fun h => Bool.noConfusion h) hx with ⟨e', he', hy⟩
            rw [hfh₂] at hy
            exact ⟨e', he', hy⟩
      | fib _ _ _ _ _ | exp _ _ =>
        cases hep : isExtEq p <;> cases heq : isExtEq q
        · exact soundAt_trans_lazy ihP ihQ (Bool.eq_false_iff.mpr hm) hep heq trivial diag x₁ x₂ e hdiag hx
        · simp only [compileRawProof, hm, hep, heq, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
          rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
          have hgh₂ := ihQ.extEq heq x₂ (self X x₂) hself₂
          rcases ihP.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
          rw [hgh₂] at hy
          exact ⟨e', he', hy⟩
        · simp only [compileRawProof, hm, hep, heq, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
          rcases (perOps_sound X).dom_sound hx with ⟨_, hself₁⟩
          have hfg₁ := ihP.extEq hep x₁ (self X x₁) hself₁
          rcases ihQ.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
          rw [← hfg₁] at hy
          exact ⟨e', he', hy⟩
        · simp only [compileRawProof, hm, hep, heq, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
          rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
          have hfh₂ := (ihP.extEq hep x₂ (self X x₂) hself₂).trans (ihQ.extEq heq x₂ (self X x₂) hself₂)
          rcases ihP.soundF (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e', he', hy⟩
          rw [hfh₂] at hy
          exact ⟨e', he', hy⟩

theorem soundProof_cong {X Y Z : RawOb} {f₁ f₂ g₁ g₂ : RawMor} {p q : RawProof}
    (wfF₁ : WfMor f₁ Y Z) (wfF₂ : WfMor f₂ Y Z)
    (wfG₁ : WfMor g₁ X Y) (wfG₂ : WfMor g₂ X Y)
    (ihP : SoundProofFull Y Z f₁ f₂ p) (ihQ : SoundProofFull X Y g₁ g₂ q) :
    SoundProofFull X Z (.comp X Y Z f₁ g₁) (.comp X Y Z f₂ g₂) (.cong X Y Z f₁ f₂ g₁ g₂ p q) where
  soundF := soundMor_comp wfF₁ wfG₁ ihP.soundF ihQ.soundF
  soundG := soundMor_comp wfF₂ wfG₂ ihP.soundG ihQ.soundG
  extEq := by
    intro hExt x ex hx
    simp only [isExtEq, Bool.or_eq_true, Bool.and_eq_true] at hExt
    simp only [semMor_comp]
    rcases hExt with hdZ | ⟨hp, hq⟩
    · rcases ihQ.soundAt false x x ex (fun h => Bool.noConfusion h) hx with ⟨ey, _, hy⟩
      rcases ihP.soundAt false (semMor g₁ X Y x) (semMor g₂ X Y x) ey
        (fun h => Bool.noConfusion h) hy with ⟨_, _, hz⟩
      exact eq_of_isDiscrete hdZ hz
    · rcases ihQ.soundG false x x ex (fun h => Bool.noConfusion h) hx with ⟨_, _, hy₂⟩
      have hgEq := ihQ.extEq hq x ex hx
      have hfEq := ihP.extEq hp (semMor g₂ X Y x) _ hy₂
      rw [hgEq, hfEq]
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    have hd := diag_or_discrete hdiag hx
    simp only [semMor_comp, compileRawProof]
    cases Z with
    | top =>
      cases (semMor f₁ Y .top (semMor g₁ X Y x₁)); cases (semMor f₂ Y .top (semMor g₂ X Y x₂))
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      have compRes := sound_compExpr wfF₁ wfG₁ hx
        (ihQ.soundF (diag || isDiscrete X) x₁ x₂ e hd hx)
        (fun e₁ hy => ihP.soundF ((diag || isDiscrete X) || isDiscrete Y)
          (semMor g₁ X Y x₁) (semMor g₁ X Y x₂) e₁
          (fun h => by
            cases h1 : (diag || isDiscrete X)
            · simp [h1] at h; exact eq_of_isDiscrete h hy
            · exact congrArg (semMor g₁ X Y) (hd h1))
          hy)
      rcases compRes with ⟨e', he', hz⟩
      rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
      rcases ihQ.soundAt false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨ey₂, _, hy₂⟩
      rcases ihP.soundAt false (semMor g₁ X Y x₂) (semMor g₂ X Y x₂) ey₂
        (fun h => Bool.noConfusion h) hy₂ with ⟨_, _, hz₂⟩
      rw [semOb_nat] at hz hz₂
      refine ⟨e', he', ?_⟩
      rw [semOb_nat]
      exact ⟨hz.1.trans hz₂.1, hz.2⟩
    | omega =>
      cases hep : isExtEq p <;> cases heq : isExtEq q
      · rcases ihQ.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e₁, he₁, hy⟩
        rcases ihP.soundAt (isDiscrete Y) (semMor g₁ X Y x₁) (semMor g₂ X Y x₂) e₁
          (fun h => eq_of_isDiscrete h hy) hy with ⟨e₂, he₂, hz⟩
        exact ⟨e₂, EvalClosedApp.of_clam (Eval.app_closed he₂ (Eval.app_closed he₁ (Eval.var rfl))), hz⟩
      · rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        have hgEq := ihQ.extEq heq x₂ (self X x₂) hself₂
        rcases sound_compExprR wfG₁ hx
            (ihQ.soundF (diag || isDiscrete X) x₁ x₂ e hd hx)
            (fun e₁ hy => ihP.soundAt ((diag || isDiscrete X) || isDiscrete Y)
              (semMor g₁ X Y x₁) (semMor g₁ X Y x₂) e₁
              (fun h => by
                cases h1 : (diag || isDiscrete X)
                · simp [h1] at h; exact eq_of_isDiscrete h hy
                · exact congrArg (semMor g₁ X Y) (hd h1))
              hy) with ⟨e', he', hz⟩
        rw [hgEq] at hz
        exact ⟨e', he', hz⟩
      · rcases sound_compExprL wfF₁ (ihQ.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx)
            (fun e₁ hy => ihP.soundF (isDiscrete Y) (semMor g₁ X Y x₁) (semMor g₂ X Y x₂) e₁
              (fun h => eq_of_isDiscrete h hy) hy) with ⟨e', he', hz⟩
        rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        rcases ihQ.soundG false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hy₂⟩
        have hfEq := ihP.extEq hep (semMor g₂ X Y x₂) _ hy₂
        rw [hfEq] at hz
        exact ⟨e', he', hz⟩
      · rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        rcases ihQ.soundG false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hy₂⟩
        have hgEq := ihQ.extEq heq x₂ (self X x₂) hself₂
        have hfEq := ihP.extEq hep (semMor g₂ X Y x₂) _ hy₂
        have hEq₂ : semMor f₁ Y .omega (semMor g₁ X Y x₂) = semMor f₂ Y .omega (semMor g₂ X Y x₂) := by
          rw [hgEq, hfEq]
        cases hdx : (diag || isDiscrete X) with
        | true =>
          have hxEq := hd hdx
          subst hxEq
          rw [hEq₂]
          exact ⟨.pair valId valId, eval_valIdOmegaExpr e, semOb_omega_valId _⟩
        | false =>
          have compRes := sound_compExpr wfF₁ wfG₁ hx
            (ihQ.soundF false x₁ x₂ e (fun h => Bool.noConfusion h) hx)
            (fun e₁ hy => ihP.soundF (false || isDiscrete Y)
              (semMor g₁ X Y x₁) (semMor g₁ X Y x₂) e₁
              (fun h => by simp at h; exact eq_of_isDiscrete h hy) hy)
          rcases compRes with ⟨e', he', hz⟩
          rw [hEq₂] at hz
          exact ⟨e', he', hz⟩
    | fib _ _ _ _ _ | exp _ _ =>
      cases hep : isExtEq p <;> cases heq : isExtEq q
      · rcases ihQ.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx with ⟨e₁, he₁, hy⟩
        rcases ihP.soundAt (isDiscrete Y) (semMor g₁ X Y x₁) (semMor g₂ X Y x₂) e₁
          (fun h => eq_of_isDiscrete h hy) hy with ⟨e₂, he₂, hz⟩
        exact ⟨e₂, EvalClosedApp.of_clam (Eval.app_closed he₂ (Eval.app_closed he₁ (Eval.var rfl))), hz⟩
      · rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        have hgEq := ihQ.extEq heq x₂ (self X x₂) hself₂
        rcases sound_compExprR wfG₁ hx
            (ihQ.soundF (diag || isDiscrete X) x₁ x₂ e hd hx)
            (fun e₁ hy => ihP.soundAt ((diag || isDiscrete X) || isDiscrete Y)
              (semMor g₁ X Y x₁) (semMor g₁ X Y x₂) e₁
              (fun h => by
                cases h1 : (diag || isDiscrete X)
                · simp [h1] at h; exact eq_of_isDiscrete h hy
                · exact congrArg (semMor g₁ X Y) (hd h1))
              hy) with ⟨e', he', hz⟩
        rw [hgEq] at hz
        exact ⟨e', he', hz⟩
      · rcases sound_compExprL wfF₁ (ihQ.soundAt (diag || isDiscrete X) x₁ x₂ e hd hx)
            (fun e₁ hy => ihP.soundF (isDiscrete Y) (semMor g₁ X Y x₁) (semMor g₂ X Y x₂) e₁
              (fun h => eq_of_isDiscrete h hy) hy) with ⟨e', he', hz⟩
        rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        rcases ihQ.soundG false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hy₂⟩
        have hfEq := ihP.extEq hep (semMor g₂ X Y x₂) _ hy₂
        rw [hfEq] at hz
        exact ⟨e', he', hz⟩
      · rcases (perOps_sound X).cod_sound hx with ⟨_, hself₂⟩
        rcases ihQ.soundG false x₂ x₂ (self X x₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hy₂⟩
        have hgEq := ihQ.extEq heq x₂ (self X x₂) hself₂
        have hfEq := ihP.extEq hep (semMor g₂ X Y x₂) _ hy₂
        rcases sound_compExpr wfF₁ wfG₁ hx
            (ihQ.soundF (diag || isDiscrete X) x₁ x₂ e hd hx)
            (fun e₁ hy => ihP.soundF ((diag || isDiscrete X) || isDiscrete Y)
              (semMor g₁ X Y x₁) (semMor g₁ X Y x₂) e₁
              (fun h => by
                cases h1 : (diag || isDiscrete X)
                · simp [h1] at h; exact eq_of_isDiscrete h hy
                · exact congrArg (semMor g₁ X Y) (hd h1))
              hy) with ⟨e', he', hz⟩
        conv at hz => arg 3; rw [hgEq, hfEq]
        exact ⟨e', he', hz⟩

theorem soundProof_ass {X Y Z U : RawOb} {f g h : RawMor}
    (wfF : WfMor f Z U) (wfG : WfMor g Y Z) (wfH : WfMor h X Y)
    (ihF : SoundMorFull Z U f) (ihG : SoundMorFull Y Z g) (ihH : SoundMorFull X Y h) :
    SoundProofFull X U
      (.comp X Y U (.comp Y Z U f g) h)
      (.comp X Z U f (.comp X Y Z g h))
      (.ass X Y Z U f g h) where
  soundF := soundMor_comp (wfF.comp wfG) wfH (soundMor_comp wfF wfG ihF ihG) ihH
  soundG := soundMor_comp wfF (wfG.comp wfH) ihF (soundMor_comp wfG wfH ihG ihH)
  extEq := fun _ _ _ _ => by simp only [semMor_comp]
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    have hd := diag_or_discrete hdiag hx
    simp only [semMor_comp, compileRawProof]
    cases U with
    | top =>
      cases (semMor f Z .top (semMor g Y Z (semMor h X Y x₁)))
      cases (semMor f Z .top (semMor g Y Z (semMor h X Y x₂)))
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | omega =>
      cases hdx : (diag || isDiscrete X) with
      | true =>
        have hxEq := hd hdx
        subst hxEq
        exact ⟨.pair valId valId, eval_valIdOmegaExpr e, semOb_omega_valId _⟩
      | false =>
        have ghRes := sound_compExpr wfG wfH hx
          (ihH false x₁ x₂ e (fun hcond => Bool.noConfusion hcond) hx)
          (fun e₁ hy => ihG (false || isDiscrete Y)
            (semMor h X Y x₁) (semMor h X Y x₂) e₁
            (fun hcond => by simp at hcond; exact eq_of_isDiscrete hcond hy) hy)
        exact sound_compExprL wfF (by simpa only [semMor_comp] using ghRes)
          (fun e₁ hz => ihF (false || isDiscrete Z)
            (semMor g Y Z (semMor h X Y x₁)) (semMor g Y Z (semMor h X Y x₂)) e₁
            (fun hcond => by simp at hcond; exact eq_of_isDiscrete hcond hz) hz)
    | nat | fib _ _ _ _ _ | exp _ _ =>
      have ghRes := sound_compExpr wfG wfH hx
        (ihH (diag || isDiscrete X) x₁ x₂ e hd hx)
        (fun e₁ hy => ihG ((diag || isDiscrete X) || isDiscrete Y)
          (semMor h X Y x₁) (semMor h X Y x₂) e₁
          (fun hcond => by
            cases h1 : (diag || isDiscrete X)
            · simp [h1] at hcond; exact eq_of_isDiscrete hcond hy
            · exact congrArg (semMor h X Y) (hd h1))
          hy)
      exact sound_compExprL wfF (by simpa only [semMor_comp] using ghRes)
        (fun e₁ hz => ihF ((diag || isDiscrete X) || isDiscrete Z)
          (semMor g Y Z (semMor h X Y x₁)) (semMor g Y Z (semMor h X Y x₂)) e₁
          (fun hcond => by
            cases h1 : (diag || isDiscrete X)
            · simp [h1] at hcond; exact eq_of_isDiscrete hcond hz
            · exact congrArg (fun x => semMor g Y Z (semMor h X Y x)) (hd h1))
          hz)

theorem soundProof_leftId {X Y : RawOb} {f : RawMor} (wfY : WfOb Y) (wfF : WfMor f X Y)
    (ihF : SoundMorFull X Y f) :
    SoundProofFull X Y (.comp X Y Y (.id Y) f) f (.leftId X Y f) where
  soundF := soundMor_comp (.id wfY) wfF (soundMor_id Y) ihF
  soundG := ihF
  extEq := fun _ _ _ _ => by simp only [semMor_comp, semMor_id]
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    simp only [semMor_comp, semMor_id, compileRawProof]
    exact ihF diag x₁ x₂ e hdiag hx

theorem soundProof_rightId {X Y : RawOb} {f : RawMor} (wfX : WfOb X) (wfF : WfMor f X Y)
    (ihF : SoundMorFull X Y f) :
    SoundProofFull X Y (.comp X X Y f (.id X)) f (.rightId X Y f) where
  soundF := soundMor_comp wfF (.id wfX) ihF (soundMor_id X)
  soundG := ihF
  extEq := fun _ _ _ _ => by simp only [semMor_comp, semMor_id]
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    simp only [semMor_comp, semMor_id, compileRawProof]
    exact ihF diag x₁ x₂ e hdiag hx

theorem soundProof_term {X : RawOb} {f g : RawMor}
    (ihF : SoundMorFull X .top f) (ihG : SoundMorFull X .top g) :
    SoundProofFull X .top f g (.term X f g) where
  soundF := ihF
  soundG := ihG
  extEq := fun _ x _ _ => by cases (semMor f X .top x); cases (semMor g X .top x); rfl
  soundAt := by
    intro _ x₁ x₂ _ _ _
    cases (semMor f X .top x₁); cases (semMor g X .top x₂)
    exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩

theorem soundProof_pi1Pi2 {X Y S : RawOb} {f g : RawMor}
    (wfF : WfMor f X S) (wfG : WfMor g Y S)
    (ihF : SoundMorFull X S f) (ihG : SoundMorFull Y S g) :
    SoundProofFull (.fib X Y S f g) S
      (.comp (.fib X Y S f g) X S f (.pi1 X Y S f g))
      (.comp (.fib X Y S f g) Y S g (.pi2 X Y S f g))
      (.pi1Pi2 X Y S f g) where
  soundF := soundMor_comp wfF (.pi1 wfF wfG) ihF (soundMor_pi1 X Y S f g)
  soundG := soundMor_comp wfG (.pi2 wfF wfG) ihG (soundMor_pi2 X Y S f g)
  extEq := by
    intro hExt ⟨a, b, es⟩ ex hx
    simp only [isExtEq] at hExt
    rw [semOb_fib] at hx
    rcases hx with ⟨_, _, _, _, _, hS, _⟩
    simp only [semMor_comp, semMor_pi1, semMor_pi2]
    exact eq_of_isDiscrete hExt hS
  soundAt := by
    intro diag ⟨a₁, b₁, es₁⟩ ⟨a₂, b₂, es₂⟩ e hdiag hx
    rw [semOb_fib] at hx
    rcases hx with ⟨ea, eb, rfl, ha, hb, hS₁, hS₂⟩
    simp only [semMor_comp, semMor_pi1, semMor_pi2, compileRawProof]
    cases S with
    | top =>
      cases (semMor f X .top a₁); cases (semMor g Y .top b₂)
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      rcases ihG false b₁ b₂ eb (fun h => Bool.noConfusion h) hb with ⟨_, _, hgb⟩
      rw [semOb_nat] at hS₁ hgb
      refine ⟨es₁, EvalClosedApp.of_clam (Eval.thd4 (Eval.var rfl)), ?_⟩
      rw [semOb_nat]
      exact ⟨hS₁.1.trans hgb.1, hS₁.2⟩
    | omega | fib _ _ _ _ _ | exp _ _ =>
      cases diag with
      | true =>
        have hxy := hdiag rfl
        have hbEq : b₁ = b₂ := by cases hxy; rfl
        rw [← hbEq]
        exact ⟨es₁, EvalClosedApp.of_clam (Eval.thd4 (Eval.var rfl)), hS₁⟩
      | false =>
        rcases ihG false b₁ b₂ eb (fun h => Bool.noConfusion h) hb with ⟨eg, heg, hgb⟩
        rcases (perOps_sound _).trans_sound hS₁ hgb with ⟨e', he', hS'⟩
        exact ⟨e', EvalClosedApp.of_clam (Eval.app2_closed he'
          (Eval.thd4 (Eval.var rfl)) (Eval.app_closed heg (Eval.snd4 (Eval.var rfl)))), hS'⟩

theorem soundProof_fib1 {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (wfF : WfMor f X S) (wfG : WfMor g Y S) (wfU : WfMor u Z X) (wfV : WfMor v Z Y)
    (wfP : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (ihU : SoundMorFull Z X u) (ihV : SoundMorFull Z Y v)
    (ihP : SoundProofFull Z S (.comp Z X S f u) (.comp Z Y S g v) p) :
    SoundProofFull Z X
      (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p)) u
      (.fib1 X Y S Z f g u v p) where
  soundF := soundMor_comp (.pi1 wfF wfG) (.fib wfF wfG wfU wfV wfP) (soundMor_pi1 X Y S f g)
    (soundMor_fib (wfOb_of_wfMor wfF).2 ihU ihV ihP)
  soundG := ihU
  extEq := fun _ _ _ _ => by simp only [semMor_comp, semMor_fib, semMor_pi1]
  soundAt := by
    intro diag z₁ z₂ e hdiag hz
    simp only [semMor_comp, semMor_fib, semMor_pi1, compileRawProof]
    exact ihU diag z₁ z₂ e hdiag hz

theorem soundProof_fib2 {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (wfF : WfMor f X S) (wfG : WfMor g Y S) (wfU : WfMor u Z X) (wfV : WfMor v Z Y)
    (wfP : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (ihU : SoundMorFull Z X u) (ihV : SoundMorFull Z Y v)
    (ihP : SoundProofFull Z S (.comp Z X S f u) (.comp Z Y S g v) p) :
    SoundProofFull Z Y
      (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p)) v
      (.fib2 X Y S Z f g u v p) where
  soundF := soundMor_comp (.pi2 wfF wfG) (.fib wfF wfG wfU wfV wfP) (soundMor_pi2 X Y S f g)
    (soundMor_fib (wfOb_of_wfMor wfF).2 ihU ihV ihP)
  soundG := ihV
  extEq := fun _ _ _ _ => by simp only [semMor_comp, semMor_fib, semMor_pi2]
  soundAt := by
    intro diag z₁ z₂ e hdiag hz
    simp only [semMor_comp, semMor_fib, semMor_pi2, compileRawProof]
    exact ihV diag z₁ z₂ e hdiag hz

theorem soundProof_fibUnique {X Y S Z : RawOb} {f g a b : RawMor} {p₁ p₂ : RawProof}
    (ihA : SoundMorFull Z (.fib X Y S f g) a)
    (ihB : SoundMorFull Z (.fib X Y S f g) b)
    (ihP₁ : SoundProofFull Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
      (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b) p₁)
    (ihP₂ : SoundProofFull Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
      (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b) p₂) :
    SoundProofFull Z (.fib X Y S f g) a b (.fibUnique X Y S Z f g a b p₁ p₂) where
  soundF := ihA
  soundG := ihB
  extEq := by
    intro hExt z ez hz
    cases S with
    | top =>
      simp only [isExtEq, Bool.and_eq_true] at hExt
      rcases hExt with ⟨hp₁, hp₂⟩
      rcases ihA false z z ez (fun h => Bool.noConfusion h) hz with ⟨_, _, haSem⟩
      rcases ihB false z z ez (fun h => Bool.noConfusion h) hz with ⟨_, _, hbSem⟩
      have hfst := ihP₁.extEq hp₁ z ez hz
      have hsnd := ihP₂.extEq hp₂ z ez hz
      simp only [semMor_comp] at hfst hsnd
      cases haEq : semMor a Z (.fib X Y .top f g) z with
      | mk a₁ a₂_pair =>
        cases a₂_pair with
        | mk a₂ aes =>
          cases hbEq : semMor b Z (.fib X Y .top f g) z with
          | mk b₁ b₂_pair =>
            cases b₂_pair with
            | mk b₂ bes =>
              rw [haEq, semMor_pi1] at hfst
              rw [hbEq, semMor_pi1] at hfst
              rw [haEq, semMor_pi2] at hsnd
              rw [hbEq, semMor_pi2] at hsnd
              rw [haEq] at haSem; rw [hbEq] at hbSem
              rw [semOb_fib] at haSem hbSem
              rcases haSem with ⟨_, _, _, _, _, haTop, _⟩
              rcases hbSem with ⟨_, _, _, _, _, hbTop, _⟩
              rw [semOb_top] at haTop hbTop
              subst hfst hsnd haTop hbTop
              rfl
    | nat | omega | fib _ _ _ _ _ | exp _ _ => simp [isExtEq] at hExt
  soundAt := by
    intro diag z₁ z₂ e hdiag hz
    have hd := diag_or_discrete hdiag hz
    simp only [compileRawProof]
    cases S with
    | top =>
      by_cases hExtBoth : (isExtEq p₁ && isExtEq p₂) = true
      · simp only [hExtBoth, ↓reduceIte]
        simp only [Bool.and_eq_true] at hExtBoth
        rcases (perOps_sound Z).cod_sound hz with ⟨_, hself₂⟩
        rcases ihA false z₂ z₂ (self Z z₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, ha₂⟩
        rcases ihB false z₂ z₂ (self Z z₂) (fun h => Bool.noConfusion h) hself₂ with ⟨_, _, hb₂⟩
        have hfst := ihP₁.extEq hExtBoth.1 z₂ (self Z z₂) hself₂
        have hsnd := ihP₂.extEq hExtBoth.2 z₂ (self Z z₂) hself₂
        simp only [semMor_comp] at hfst hsnd
        have hEq₂ : semMor a Z (.fib X Y .top f g) z₂ = semMor b Z (.fib X Y .top f g) z₂ := by
          cases haEq : semMor a Z (.fib X Y .top f g) z₂ with
          | mk a₁ a₂p => cases a₂p with | mk a₂ aes =>
            cases hbEq : semMor b Z (.fib X Y .top f g) z₂ with
            | mk b₁ b₂p => cases b₂p with | mk b₂ bes =>
              rw [haEq, semMor_pi1] at hfst; rw [hbEq, semMor_pi1] at hfst
              rw [haEq, semMor_pi2] at hsnd; rw [hbEq, semMor_pi2] at hsnd
              rw [haEq] at ha₂; rw [hbEq] at hb₂
              rw [semOb_fib] at ha₂ hb₂
              rcases ha₂ with ⟨_, _, _, _, _, haTop, _⟩
              rcases hb₂ with ⟨_, _, _, _, _, hbTop, _⟩
              rw [semOb_top] at haTop hbTop
              subst hfst hsnd haTop hbTop; rfl
        rcases ihA (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨e', he', haSem⟩
        rw [hEq₂] at haSem
        exact ⟨e', he', haSem⟩
      · simp only [hExtBoth, Bool.false_eq_true, ↓reduceIte]
        rcases ihP₁.soundAt (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨e₁, he₁, hx₁⟩
        rcases ihP₂.soundAt (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨e₂, he₂, hx₂⟩
        simp only [semMor_comp] at hx₁ hx₂
        cases haEq : semMor a Z (.fib X Y .top f g) z₁ with
        | mk a₁ a₂p => cases a₂p with | mk a₂ aes =>
          cases hbEq : semMor b Z (.fib X Y .top f g) z₂ with
          | mk b₁ b₂p => cases b₂p with | mk b₂ bes =>
            rw [haEq, semMor_pi1] at hx₁; rw [hbEq, semMor_pi1] at hx₁
            rw [haEq, semMor_pi2] at hx₂; rw [hbEq, semMor_pi2] at hx₂
            rcases (perOps_sound Z).dom_sound hz with ⟨_, hselfZ₁⟩
            rcases (perOps_sound Z).cod_sound hz with ⟨_, hselfZ₂⟩
            rcases ihA false z₁ z₁ (self Z z₁) (fun h => Bool.noConfusion h) hselfZ₁ with ⟨_, _, ha₁'⟩
            rcases ihB false z₂ z₂ (self Z z₂) (fun h => Bool.noConfusion h) hselfZ₂ with ⟨_, _, hb₂'⟩
            rw [haEq, semOb_fib] at ha₁'
            rw [hbEq, semOb_fib] at hb₂'
            rcases ha₁' with ⟨_, _, _, _, _, haTop, _⟩
            rcases hb₂' with ⟨_, _, _, _, _, hbTop, _⟩
            rw [semOb_top] at haTop hbTop
            refine ⟨Val.tuple4 e₁ e₂ .unit .unit, ?_, ?_⟩
            · exact EvalClosedApp.of_clam
                (Eval.tuple4 (Eval.app_closed he₁ (Eval.var rfl))
                  (Eval.app_closed he₂ (Eval.var rfl)) (Eval.unit _) (Eval.unit _))
            · rw [semOb_fib]
              exact ⟨e₁, e₂, by simp [haTop, hbTop], hx₁, hx₂, by simp [haTop], by simp [hbTop]⟩
    | nat | omega | fib _ _ _ _ _ | exp _ _ =>
      rcases ihP₁.soundAt (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨e₁, he₁, hx₁⟩
      rcases ihP₂.soundAt (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨e₂, he₂, hx₂⟩
      rcases ihA (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨ea', hea', haSem⟩
      rcases ihB (diag || isDiscrete Z) z₁ z₂ e hd hz with ⟨eb', heb', hbSem⟩
      simp only [semMor_comp] at hx₁ hx₂
      cases haEq : semMor a Z (.fib X Y _ f g) z₁ with
      | mk a₁ a₂p => cases a₂p with | mk a₂ aes =>
        cases hbEq : semMor b Z (.fib X Y _ f g) z₂ with
        | mk b₁ b₂p => cases b₂p with | mk b₂ bes =>
          rw [haEq, semMor_pi1] at hx₁; rw [hbEq, semMor_pi1] at hx₁
          rw [haEq, semMor_pi2] at hx₂; rw [hbEq, semMor_pi2] at hx₂
          rw [haEq] at haSem; rw [hbEq] at hbSem
          rw [semOb_fib] at haSem hbSem
          rcases haSem with ⟨ea₁, eb₁, haValEq, _, _, hSa, _⟩
          rcases hbSem with ⟨ea₂, eb₂, hbValEq, _, _, _, hSb⟩
          refine ⟨Val.tuple4 e₁ e₂ aes bes, ?_, ?_⟩
          · refine EvalClosedApp.of_clam
              (Eval.tuple4 (Eval.app_closed he₁ (Eval.var rfl))
                (Eval.app_closed he₂ (Eval.var rfl)) ?_ ?_)
            · rw [haValEq] at hea'; exact Eval.thd4 (Eval.app_closed hea' (Eval.var rfl))
            · rw [hbValEq] at heb'; exact Eval.fth4 (Eval.app_closed heb' (Eval.var rfl))
          · rw [semOb_fib]
            exact ⟨e₁, e₂, rfl, hx₁, hx₂, hSa, hSb⟩

theorem soundProof_curryEval {X Y Z : RawOb} {f : RawMor} {q : RawProof}
    (wfX : WfOb X) (wfY : WfOb Y) (wfZ : WfOb Z)
    (wfF : WfMor f (.fib Z X .top (.bang Z) (.bang X)) Y)
    (wfQ : WfProof q (.fib Z X .top (.bang Z) (.bang X)) .top
      (.comp (.fib Z X .top (.bang Z) (.bang X)) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X) (.curry X Y Z f)
          (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (.fib Z X .top (.bang Z) (.bang X)) X .top (.bang X)
        (.pi2 Z X .top (.bang Z) (.bang X))))
    (ihF : SoundMorFull (.fib Z X .top (.bang Z) (.bang X)) Y f)
    (ihQ : SoundProofFull (.fib Z X .top (.bang Z) (.bang X)) .top
      (.comp (.fib Z X .top (.bang Z) (.bang X)) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X) (.curry X Y Z f)
          (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (.fib Z X .top (.bang Z) (.bang X)) X .top (.bang X)
        (.pi2 Z X .top (.bang Z) (.bang X))) q) :
    SoundProofFull (.fib Z X .top (.bang Z) (.bang X)) Y
      (.comp (.fib Z X .top (.bang Z) (.bang X))
        (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
        (.eval X Y)
        (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X)) (.bang (.exp Y X)) (.bang X)
          (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X) (.curry X Y Z f)
            (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f
      (.curryEval X Y Z f q) where
  soundF := soundMor_comp (.eval wfX wfY)
    (.fib (.bang (.exp wfY wfX)) (.bang wfX)
      (.comp (.curry wfX wfY wfZ wfF) (.pi1 (.bang wfZ) (.bang wfX)))
      (.pi2 (.bang wfZ) (.bang wfX)) wfQ)
    (soundMor_eval X Y)
    (soundMor_fib .top
      (soundMor_comp (.curry wfX wfY wfZ wfF) (.pi1 (.bang wfZ) (.bang wfX))
        (soundMor_curry ihF) (soundMor_pi1 Z X .top (.bang Z) (.bang X)))
      (soundMor_pi2 Z X .top (.bang Z) (.bang X))
      ihQ)
  soundG := ihF
  extEq := by
    intro _ ⟨z, a, es⟩ _ hx
    rw [semOb_fib] at hx
    rcases hx with ⟨_, _, _, _, _, hTop, _⟩
    rw [semOb_top] at hTop
    subst hTop
    simp only [semMor_comp, semMor_fib, semMor_pi1_gen, semMor_pi2_gen, semMor_curry, semMor_eval_gen]
  soundAt := by
    intro diag ⟨z₁, a₁, es₁⟩ ⟨z₂, a₂, es₂⟩ e hdiag hx
    have hx' := hx
    rw [semOb_fib] at hx'
    rcases hx' with ⟨_, _, _, _, _, hTop₁, hTop₂⟩
    rw [semOb_top] at hTop₁ hTop₂
    subst hTop₁ hTop₂
    simp only [semMor_comp, semMor_fib, semMor_pi1_gen, semMor_pi2_gen, semMor_curry, semMor_eval_gen, compileRawProof]
    exact ihF diag (z₁, a₁, .unit) (z₂, a₂, .unit) e hdiag hx

theorem soundProof_curryUnique {X Y Z : RawOb} {f g : RawMor} {q p : RawProof}
    (ihF : SoundMorFull (.fib Z X .top (.bang Z) (.bang X)) Y f)
    (ihG : SoundMorFull Z (.exp Y X) g)
    (ihP : SoundProofFull (.fib Z X .top (.bang Z) (.bang X)) Y
      (.comp (.fib Z X .top (.bang Z) (.bang X))
        (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
        (.eval X Y)
        (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X)) (.bang (.exp Y X)) (.bang X)
          (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X) g
            (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f p) :
    SoundProofFull Z (.exp Y X) g (.curry X Y Z f) (.curryUnique X Y Z f g q p) where
  soundF := ihG
  soundG := soundMor_curry ihF
  extEq := by intro h; simp [isExtEq] at h
  soundAt := by
    intro diag z₁ z₂ ez hdiag hz
    have hd := diag_or_discrete hdiag hz
    simp only [semMor_curry]
    have mkPairWf : ∀ {z₁' z₂' ez' a₁ a₂ ea},
        semOb Z z₁' z₂' ez' → semOb X a₁ a₂ ea →
        semOb (.fib Z X .top (.bang Z) (.bang X)) (z₁', a₁, .unit) (z₂', a₂, .unit)
          (Val.tuple4 ez' ea .unit .unit) := by
      intro z₁' z₂' ez' a₁ a₂ ea hz' ha'
      rw [semOb_fib]; exact ⟨ez', ea, rfl, hz', ha', by simp, by simp⟩
    have lhsSimplify : ∀ z' a',
        semMor (.comp (.fib Z X .top (.bang Z) (.bang X))
          (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
          (.eval X Y)
          (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X)) (.bang (.exp Y X)) (.bang X)
            (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X) g
              (.pi1 Z X .top (.bang Z) (.bang X)))
            (.pi2 Z X .top (.bang Z) (.bang X)) q))
          (.fib Z X .top (.bang Z) (.bang X)) Y (z', a', .unit) =
        (semMor g Z (.exp Y X) z').1 a' := by
      intro z' a'
      simp only [semMor_comp, semMor_fib, semMor_pi1_gen, semMor_pi2_gen, semMor_eval_gen]
    by_cases hep : isExtEq p = true
    · have hMixSelf : ∀ {z : RawEl Z} {ez' : Val} (hz' : semOb Z z z ez') a₁ a₂ ea, semOb X a₁ a₂ ea →
          ∃ eb, AppEval (currySelfVal X f ez') ea eb ∧
            semOb Y ((semMor g Z (.exp Y X) z).1 a₁)
              (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z, a₂, .unit)) eb := by
        intro z ez' hz' a₁ a₂ ea ha
        rcases appEval_currySelfVal ihF hz' ha with ⟨eb, heval, hY⟩
        rcases (perOps_sound Z).dom_sound hz' with ⟨_, hselfZ⟩
        rcases (perOps_sound X).dom_sound ha with ⟨_, hselfX⟩
        have hExtStep := ihP.extEq hep (z, a₁, .unit) (Val.tuple4 (self Z z) (self X a₁) .unit .unit)
          (mkPairWf hselfZ hselfX)
        rw [lhsSimplify z a₁] at hExtStep
        rw [← hExtStep] at hY
        exact ⟨eb, heval, hY⟩
      have hMixOff : ∀ a₁ a₂ ea, semOb X a₁ a₂ ea →
          ∃ eb, AppEval (curryOffDiagVal f ez) ea eb ∧
            semOb Y ((semMor g Z (.exp Y X) z₁).1 a₁)
              (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z₂, a₂, .unit)) eb := by
        intro a₁ a₂ ea ha
        rcases appEval_curryOffDiagVal ihF hz ha with ⟨eb, heval, hY⟩
        rcases (perOps_sound Z).dom_sound hz with ⟨_, hselfZ₁⟩
        rcases (perOps_sound X).dom_sound ha with ⟨_, hselfX₁⟩
        have hExtStep := ihP.extEq hep (z₁, a₁, .unit) (Val.tuple4 (self Z z₁) (self X a₁) .unit .unit)
          (mkPairWf hselfZ₁ hselfX₁)
        rw [lhsSimplify z₁ a₁] at hExtStep
        rw [← hExtStep] at hY
        exact ⟨eb, heval, hY⟩
      cases Z with
      | top =>
        cases z₁; cases z₂
        have hzUnit : ez = .unit := by rw [semOb_top] at hz; exact hz
        subst hzUnit
        rcases ihG true () () .unit (fun _ => rfl) hz with ⟨vgT, hvgT, hgTSem⟩
        cases hgEq : semMor g .top (.exp Y X) () with
        | mk h₁ vf₁ =>
          rw [hgEq, semOb_exp] at hgTSem
          rcases hgTSem with ⟨efgT, rfl, hvf₁, _, _⟩
          refine ⟨Val.tuple3 vf₁ (currySelfVal X f .unit) (currySelfVal X f .unit), ?_, ?_⟩
          · simp only [compileRawProof, hep, ↓reduceIte]
            exact EvalClosedApp.of_clam
              (Eval.letE (Eval.app (eval_mkCurrySelf X f _) (Eval.unit _) (appEval_mkCurrySelf X f .unit))
                (Eval.tuple3 (Eval.fst3 (Eval.app_closed hvgT (Eval.var (idx := 1) rfl)))
                  (Eval.var rfl) (Eval.var rfl)))
          · dsimp only [self]
            rw [semOb_exp]
            refine ⟨currySelfVal X f .unit, rfl, hvf₁, ?_, ?_⟩
            · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF (by simp) ha
            · intro a₁ a₂ ea ha; simpa [hgEq] using hMixSelf (by simp : semOb .top () () .unit) a₁ a₂ ea ha
      | nat =>
        have hzn := hz; rw [semOb_nat] at hzn
        rcases hzn with ⟨rfl, rfl⟩
        rcases ihG true z₁ z₁ (.nat z₁) (fun _ => rfl) hz with ⟨vgN, hvgN, hgNSem⟩
        cases hgEq : semMor g .nat (.exp Y X) z₁ with
        | mk h₁ vf₁ =>
          rw [hgEq, semOb_exp] at hgNSem
          rcases hgNSem with ⟨efgN, rfl, hvf₁, _, _⟩
          refine ⟨Val.tuple3 vf₁ (currySelfVal X f (.nat z₁)) (currySelfVal X f (.nat z₁)), ?_, ?_⟩
          · simp only [compileRawProof, hep, ↓reduceIte]
            exact EvalClosedApp.of_clam
              (Eval.letE (Eval.app (eval_mkCurrySelf X f _) (Eval.var rfl) (appEval_mkCurrySelf X f (.nat z₁)))
                (Eval.tuple3 (Eval.fst3 (Eval.app_closed hvgN (Eval.var (idx := 1) rfl)))
                  (Eval.var rfl) (Eval.var rfl)))
          · dsimp only [self]
            rw [semOb_exp]
            refine ⟨currySelfVal X f (.nat z₁), rfl, hvf₁, ?_, ?_⟩
            · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hz ha
            · intro a₁ a₂ ea ha; simpa [hgEq] using hMixSelf hz a₁ a₂ ea ha
      | omega | fib _ _ _ _ _ | exp _ _ =>
        rcases (perOps_sound _).cod_sound hz with ⟨hcod, hselfZ₂⟩
        rcases ihG (diag || isDiscrete _) z₁ z₂ ez hd hz with ⟨vg', hvg', hgSem⟩
        cases hg₁ : semMor g _ (.exp Y X) z₁ with
        | mk h₁ vf₁ =>
          cases hg₂ : semMor g _ (.exp Y X) z₂ with
          | mk h₂ vf₂ =>
            rw [hg₁, hg₂, semOb_exp] at hgSem
            rcases hgSem with ⟨efg, rfl, hvf₁, _, _⟩
            cases diag with
            | false =>
              refine ⟨Val.tuple3 vf₁ (currySelfVal X f (self _ z₂)) (curryOffDiagVal f ez), ?_, ?_⟩
              · simp only [compileRawProof, hep, isDiscrete, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                simp only [isDiscrete, Bool.false_or] at hvg'
                exact EvalClosedApp.of_clam
                  (Eval.tuple3
                    (Eval.fst3 (Eval.app_closed hvg' (Eval.var rfl)))
                    (Eval.app (eval_mkCurrySelf X f [ez]) (Eval.app_closed hcod (Eval.var rfl))
                      (appEval_mkCurrySelf X f (self _ z₂)))
                    (Eval.app (eval_mkCurryOffDiag f [ez]) (Eval.var rfl)
                      (appEval_mkCurryOffDiag f ez)))
              · rw [semOb_exp]
                refine ⟨curryOffDiagVal f ez, rfl, hvf₁, ?_, ?_⟩
                · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hselfZ₂ ha
                · intro a₁ a₂ ea ha; simpa [hg₁] using hMixOff a₁ a₂ ea ha
            | true =>
              have hzEq : z₁ = z₂ := hd rfl
              subst hzEq
              refine ⟨Val.tuple3 vf₁ (currySelfVal X f (self _ z₁)) (currySelfVal X f (self _ z₁)), ?_, ?_⟩
              · simp only [compileRawProof, hep, Bool.true_or, ↓reduceIte]
                simp only [Bool.true_or] at hvg'
                exact EvalClosedApp.of_clam
                  (Eval.letE
                    (Eval.app (eval_mkCurrySelf X f [ez]) (Eval.app_closed hcod (Eval.var rfl))
                      (appEval_mkCurrySelf X f (self _ z₁)))
                    (Eval.tuple3
                      (Eval.fst3 (Eval.app_closed hvg' (Eval.var (idx := 1) rfl)))
                      (Eval.var rfl) (Eval.var rfl)))
              · rw [semOb_exp]
                refine ⟨currySelfVal X f (self _ z₁), rfl, hvf₁, ?_, ?_⟩
                · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hselfZ₂ ha
                · intro a₁ a₂ ea ha; simpa [hg₁] using hMixSelf hselfZ₂ a₁ a₂ ea ha
    · let bExp := Expr.app (compileRawProof ((diag || isDiscrete Z) && isDiscrete X) p) (.tuple4 (.var 1) (.var 0) .unit .unit)
      have hMix : ∀ a₁ a₂ ea, semOb X a₁ a₂ ea →
          ∃ eb, AppEval (.clos bExp [ez]) ea eb ∧
            semOb Y ((semMor g Z (.exp Y X) z₁).1 a₁)
              (semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z₂, a₂, .unit)) eb := by
        intro a₁ a₂ ea ha
        have hdP : ((diag || isDiscrete Z) && isDiscrete X) = true →
            (z₁, a₁, Val.unit) = (z₂, a₂, Val.unit) := by
          intro h
          have h' := (Bool.and_eq_true _ _).mp h
          have hzEq : z₁ = z₂ := hd h'.1
          have haEq : a₁ = a₂ := eq_of_isDiscrete h'.2 ha
          rw [hzEq, haEq]
        rcases ihP.soundAt ((diag || isDiscrete Z) && isDiscrete X)
            (z₁, a₁, .unit) (z₂, a₂, .unit) (Val.tuple4 ez ea .unit .unit)
            hdP (mkPairWf hz ha) with ⟨eb, heb, hY⟩
        rw [lhsSimplify z₁ a₁] at hY
        exact ⟨eb, ⟨bExp, [ez], rfl,
          Eval.app_closed heb (Eval.tuple4 (Eval.var (idx := 1) rfl) (Eval.var (idx := 0) rfl)
            (Eval.unit _) (Eval.unit _))⟩, hY⟩
      cases Z with
      | top =>
        cases z₁; cases z₂
        have hzUnit : ez = .unit := by rw [semOb_top] at hz; exact hz
        subst hzUnit
        rcases ihG true () () .unit (fun _ => rfl) hz with ⟨vgT, hvgT, hgTSem⟩
        cases hgEq : semMor g .top (.exp Y X) () with
        | mk h₁ vf₁ =>
          rw [hgEq, semOb_exp] at hgTSem
          rcases hgTSem with ⟨efgT, rfl, hvf₁, _, _⟩
          refine ⟨Val.tuple3 vf₁ (currySelfVal X f .unit) (.clos bExp [.unit]), ?_, ?_⟩
          · simp only [compileRawProof, hep, Bool.false_eq_true, ↓reduceIte]
            exact EvalClosedApp.of_clam
              (Eval.tuple3 (Eval.fst3 (Eval.app_closed hvgT (Eval.var rfl)))
                (Eval.app (eval_mkCurrySelf X f [.unit]) (Eval.unit _) (appEval_mkCurrySelf X f .unit))
                (Eval.lam bExp [.unit]))
          · dsimp only [self]
            rw [semOb_exp]
            refine ⟨.clos bExp [.unit], rfl, hvf₁, ?_, ?_⟩
            · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF (by simp) ha
            · intro a₁ a₂ ea ha; simpa [hgEq] using hMix a₁ a₂ ea ha
      | nat =>
        have hzn := hz; rw [semOb_nat] at hzn
        rcases hzn with ⟨rfl, rfl⟩
        rcases ihG true z₁ z₁ (.nat z₁) (fun _ => rfl) hz with ⟨vgN, hvgN, hgNSem⟩
        cases hgEq : semMor g .nat (.exp Y X) z₁ with
        | mk h₁ vf₁ =>
          rw [hgEq, semOb_exp] at hgNSem
          rcases hgNSem with ⟨efgN, rfl, hvf₁, _, _⟩
          refine ⟨Val.tuple3 vf₁ (currySelfVal X f (.nat z₁)) (.clos bExp [.nat z₁]), ?_, ?_⟩
          · simp only [compileRawProof, hep, Bool.false_eq_true, ↓reduceIte]
            exact EvalClosedApp.of_clam
              (Eval.tuple3 (Eval.fst3 (Eval.app_closed hvgN (Eval.var rfl)))
                (Eval.app (eval_mkCurrySelf X f [.nat z₁]) (Eval.var rfl) (appEval_mkCurrySelf X f (.nat z₁)))
                (Eval.lam bExp [.nat z₁]))
          · dsimp only [self]
            rw [semOb_exp]
            refine ⟨.clos bExp [.nat z₁], rfl, hvf₁, ?_, ?_⟩
            · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hz ha
            · intro a₁ a₂ ea ha; simpa [hgEq] using hMix a₁ a₂ ea ha
      | omega | fib _ _ _ _ _ | exp _ _ =>
        rcases (perOps_sound _).cod_sound hz with ⟨hcod, hselfZ₂⟩
        rcases ihG (diag || isDiscrete _) z₁ z₂ ez hd hz with ⟨vg', hvg', hgSem⟩
        cases hg₁ : semMor g _ (.exp Y X) z₁ with
        | mk h₁ vf₁ =>
          cases hg₂ : semMor g _ (.exp Y X) z₂ with
          | mk h₂ vf₂ =>
            rw [hg₁, hg₂, semOb_exp] at hgSem
            rcases hgSem with ⟨efg, rfl, hvf₁, _, _⟩
            refine ⟨Val.tuple3 vf₁ (currySelfVal X f (self _ z₂)) (.clos bExp [ez]), ?_, ?_⟩
            · simp only [compileRawProof, hep, Bool.false_eq_true, ↓reduceIte]
              exact EvalClosedApp.of_clam
                (Eval.tuple3 (Eval.fst3 (Eval.app_closed hvg' (Eval.var rfl)))
                  (Eval.app (eval_mkCurrySelf X f [ez]) (Eval.app_closed hcod (Eval.var rfl))
                    (appEval_mkCurrySelf X f (self _ z₂)))
                  (Eval.lam bExp [ez]))
            · rw [semOb_exp]
              refine ⟨.clos bExp [ez], rfl, hvf₁, ?_, ?_⟩
              · intro a₁ a₂ ea ha; exact appEval_currySelfVal ihF hselfZ₂ ha
              · intro a₁ a₂ ea ha; simpa [hg₁] using hMix a₁ a₂ ea ha

theorem soundProof_recZ {X : RawOb} {z s : RawMor}
    (wfZ : WfMor z .top X) (wfS : WfMor s X X)
    (ihZ : SoundMorFull .top X z) (ihS : SoundMorFull X X s) :
    SoundProofFull .top X (.comp .top .nat X (.natRec X z s) .zero) z (.recZ X z s) where
  soundF := soundMor_comp (.natRec wfZ wfS) .zero (soundMor_natRec ihZ ihS) soundMor_zero
  soundG := ihZ
  extEq := fun _ () _ _ => by simp only [semMor_comp, semMor_zero, semMor_natRec]; rfl
  soundAt := by
    intro diag () () e _ hx
    simp only [semMor_comp, semMor_zero, semMor_natRec, compileRawProof]
    exact ihZ true () () e (fun _ => rfl) hx

theorem soundProof_recS {X : RawOb} {z s : RawMor}
    (wfZ : WfMor z .top X) (wfS : WfMor s X X)
    (ihZ : SoundMorFull .top X z) (ihS : SoundMorFull X X s) :
    SoundProofFull .nat X
      (.comp .nat .nat X (.natRec X z s) .suc)
      (.comp .nat X X s (.natRec X z s))
      (.recS X z s) where
  soundF := soundMor_comp (.natRec wfZ wfS) .suc (soundMor_natRec ihZ ihS) soundMor_suc
  soundG := soundMor_comp wfS (.natRec wfZ wfS) ihS (soundMor_natRec ihZ ihS)
  extEq := fun _ _ _ _ => by simp only [semMor_comp, semMor_suc, semMor_natRec]
  soundAt := by
    intro _ m n _ _ hn
    rw [semOb_nat] at hn
    rcases hn with ⟨rfl, rfl⟩
    simp only [semMor_comp, semMor_suc, semMor_natRec, compileRawProof]
    let f : Nat → RawEl X := fun k => Nat.rec (semMor z .top X ()) (fun _ acc => semMor s X X acc) k
    let acc : Nat → Val := Nat.rec
      (evalClosedAppChoice (compileRawMor true z) .unit)
      (fun _ v => evalClosedAppChoice (compileRawMor true s) v)
    have hAcc : ∀ k, semOb X (f k) (f k) (acc k) := by
      intro k
      induction k with
      | zero =>
        rcases ihZ true () () .unit (fun _ => rfl) (by simp) with ⟨vz, hvz, hsz⟩
        have hEq : acc 0 = vz := evalClosedAppChoice_eq hvz
        rw [hEq]; exact hsz
      | succ k ihk =>
        rcases ihS true (f k) (f k) (acc k) (fun _ => rfl) ihk with ⟨vs, hvs, hss⟩
        have hEq : acc (k + 1) = vs := evalClosedAppChoice_eq hvs
        rw [hEq]; exact hss
    rcases ihZ true () () .unit (fun _ => rfl) (by simp) with ⟨vz, hvz, _⟩
    have hz0 : EvalClosedApp (compileRawMor true z) .unit (acc 0) := by
      have hEq : acc 0 = vz := evalClosedAppChoice_eq hvz
      rw [hEq]; exact hvz
    rcases eval_of_isClam (isClam_compileRawMor true s) with ⟨vs0, hvs0, hAppS⟩
    rcases ihS true (f m) (f m) (acc m) (fun _ => rfl) (hAcc m) with ⟨vsm, hvsm, _⟩
    have hsmApp : AppEval vs0 (acc m) (acc (m + 1)) := by
      have hEq : acc (m + 1) = vsm := evalClosedAppChoice_eq hvsm
      rw [hEq]
      exact hAppS (acc m) vsm hvsm
    have hstep : ∀ cur, cur < m → ∃ fn,
        AppEval (.clos (.lam (.app (.var 2) (.var 0))) [vs0, .nat m]) (.nat cur) fn ∧
        AppEval fn (acc cur) (acc (cur + 1)) := by
      intro cur _
      rcases ihS true (f cur) (f cur) (acc cur) (fun _ => rfl) (hAcc cur) with ⟨vsc, hvsc, _⟩
      rw [← evalClosedAppChoice_eq hvsc] at hvsc
      exact ⟨_, ⟨.lam (.app (.var 2) (.var 0)), [vs0, .nat m], rfl, Eval.lam _ _⟩,
        ⟨.app (.var 2) (.var 0), [.nat cur, vs0, .nat m], rfl,
          Eval.app (Eval.var (idx := 2) rfl) (Eval.var (idx := 0) rfl) (hAppS (acc cur) (acc (cur + 1)) hvsc)⟩⟩
    cases X with
    | top =>
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | omega =>
      exact ⟨.pair valId valId, eval_valIdOmegaExpr (.nat m), semOb_omega_valId _⟩
    | nat | fib _ _ _ _ _ | exp _ _ =>
      refine ⟨acc (m + 1), ?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.letE (hvs0 [.nat m])
            (Eval.app (Eval.var (idx := 0) rfl)
              (Eval.natRec acc (Eval.app_closed hz0 (Eval.unit _)) (Eval.lam _ _) (Eval.var (idx := 1) rfl) hstep)
              hsmApp))
      · change semOb _ (f (m + 1)) (f (m + 1)) (acc (m + 1))
        exact hAcc (m + 1)

theorem soundProof_recUnique {X : RawOb} {z s f : RawMor} {pz ps : RawProof}
    (wfZ : WfMor z .top X) (wfS : WfMor s X X)
    (ihZ : SoundMorFull .top X z) (ihS : SoundMorFull X X s) (ihF : SoundMorFull .nat X f)
    (ihPz : SoundProofFull .top X (.comp .top .nat X f .zero) z pz)
    (ihPs : SoundProofFull .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f) ps) :
    SoundProofFull .nat X f (.natRec X z s) (.recUnique X z s f pz ps) where
  soundF := ihF
  soundG := soundMor_natRec ihZ ihS
  extEq := by
    intro hExt m _ hx
    rw [semOb_nat] at hx
    rcases hx with ⟨hmEq, rfl⟩
    clear hmEq
    simp only [isExtEq] at hExt
    induction m with
    | zero =>
      rcases ihPz.soundAt false () () .unit (fun h => Bool.noConfusion h) (by simp) with ⟨_, _, hy⟩
      simp only [semMor_comp, semMor_zero] at hy
      simpa [semMor_natRec] using eq_of_isDiscrete hExt hy
    | succ k ihk =>
      rcases ihPs.soundAt false k k (.nat k) (fun h => Bool.noConfusion h) (by simp) with ⟨_, _, hy⟩
      simp only [semMor_comp, semMor_suc] at hy
      have hStep := eq_of_isDiscrete hExt hy
      simpa [semMor_natRec] using hStep.trans (congrArg (semMor s X X) ihk)
  soundAt := by
    intro _ m n _ _ hn
    rw [semOb_nat] at hn
    rcases hn with ⟨rfl, rfl⟩
    simp only [semMor_natRec, compileRawProof]
    let nr : Nat → RawEl X := fun k => Nat.rec (semMor z .top X ()) (fun _ acc => semMor s X X acc) k
    have hPz0 : ∃ v₀, EvalClosedApp (compileRawProof true pz) .unit v₀ ∧
        semOb X (semMor f .nat X 0) (nr 0) v₀ := by
      rcases ihPz.soundAt true () () .unit (fun _ => rfl) (by simp) with ⟨v₀, hv₀, hsem⟩
      simp only [semMor_comp, semMor_zero] at hsem
      exact ⟨v₀, hv₀, hsem⟩
    let stepChoice : Nat → Val → Val := fun k vk => Classical.epsilon (fun out =>
      ∃ ePs eS, EvalClosedApp (compileRawProof true ps) (.nat k) ePs ∧
        EvalClosedApp (compileRawMor false s) vk eS ∧
        EvalClosedApp2 (perOps X).trans ePs eS out ∧
        semOb X (semMor f .nat X (k + 1)) (nr (k + 1)) out)
    let acc : Nat → Val := Nat.rec (Classical.epsilon (fun v₀ =>
      EvalClosedApp (compileRawProof true pz) .unit v₀ ∧
      semOb X (semMor f .nat X 0) (nr 0) v₀)) stepChoice
    have hAcc : ∀ k, semOb X (semMor f .nat X k) (nr k) (acc k) := by
      intro k
      induction k with
      | zero => exact (Classical.epsilon_spec hPz0).2
      | succ k ihk =>
        have hEx : ∃ out ePs eS,
            EvalClosedApp (compileRawProof true ps) (.nat k) ePs ∧
            EvalClosedApp (compileRawMor false s) (acc k) eS ∧
            EvalClosedApp2 (perOps X).trans ePs eS out ∧
            semOb X (semMor f .nat X (k + 1)) (nr (k + 1)) out := by
          rcases ihPs.soundAt true k k (.nat k) (fun _ => rfl) (by simp) with ⟨ePs, hePs, hsemPs⟩
          simp only [semMor_comp, semMor_suc] at hsemPs
          rcases ihS false (semMor f .nat X k) (nr k) (acc k)
            (fun h => Bool.noConfusion h) ihk with ⟨eS, heS, hsemS⟩
          rcases (perOps_sound X).trans_sound hsemPs hsemS with ⟨out, hout, hsem⟩
          exact ⟨out, ePs, eS, hePs, heS, hout, hsem⟩
        rcases Classical.epsilon_spec hEx with ⟨_, _, _, _, _, h⟩
        exact h
    have hStep : ∀ cur, cur < m → ∃ fn,
        AppEval (.clos (.lam (.app2 (perOps X).trans (.app (compileRawProof true ps) (.var 1))
          (.app (compileRawMor false s) (.var 0)))) [.nat m]) (.nat cur) fn ∧
        AppEval fn (acc cur) (acc (cur + 1)) := by
      intro cur _
      have hEx : ∃ out ePs eS,
          EvalClosedApp (compileRawProof true ps) (.nat cur) ePs ∧
          EvalClosedApp (compileRawMor false s) (acc cur) eS ∧
          EvalClosedApp2 (perOps X).trans ePs eS out ∧
          semOb X (semMor f .nat X (cur + 1)) (nr (cur + 1)) out := by
        rcases ihPs.soundAt true cur cur (.nat cur) (fun _ => rfl) (by simp) with ⟨ePs, hePs, hsemPs⟩
        simp only [semMor_comp, semMor_suc] at hsemPs
        rcases ihS false (semMor f .nat X cur) (nr cur) (acc cur)
          (fun h => Bool.noConfusion h) (hAcc cur) with ⟨eS, heS, hsemS⟩
        rcases (perOps_sound X).trans_sound hsemPs hsemS with ⟨out, hout, hsem⟩
        exact ⟨out, ePs, eS, hePs, heS, hout, hsem⟩
      rcases Classical.epsilon_spec hEx with ⟨ePs, eS, hePs, heS, hout, _⟩
      exact ⟨_, ⟨_, [.nat m], rfl, Eval.lam _ _⟩,
        ⟨_, [.nat cur, .nat m], rfl,
          Eval.app2_closed hout (Eval.app_closed hePs (Eval.var (idx := 1) rfl))
            (Eval.app_closed heS (Eval.var (idx := 0) rfl))⟩⟩
    cases X with
    | top =>
      cases (semMor f .nat .top m)
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      have hRecEq : ∀ k, semMor f .nat .nat k = Nat.rec (semMor z .top .nat ()) (fun _ acc => semMor s .nat .nat acc) k := by
        intro k
        induction k with
        | zero =>
          rcases ihPz.soundAt false () () .unit (fun h => Bool.noConfusion h) (by simp) with ⟨_, _, hy⟩
          rw [semMor_comp, semMor_zero, semOb_nat] at hy; exact hy.1
        | succ k ihk =>
          rcases ihPs.soundAt false k k (.nat k) (fun h => Bool.noConfusion h) (by simp) with ⟨_, _, hy⟩
          simp only [semMor_comp, semMor_suc, semOb_nat] at hy
          exact hy.1.trans (congrArg (semMor s .nat .nat) ihk)
      rcases ihF true m m (.nat m) (fun _ => rfl) (by simp) with ⟨e', he', hy⟩
      simp only [semOb_nat] at hy ⊢
      exact ⟨e', he', hRecEq m, hy.2⟩
    | omega | fib _ _ _ _ _ | exp _ _ =>
      refine ⟨acc m, ?_, hAcc m⟩
      exact EvalClosedApp.of_clam
        (Eval.natRec acc (Eval.app_closed (Classical.epsilon_spec hPz0).1 (Eval.unit _))
          (Eval.lam _ _) (Eval.var rfl) hStep)

theorem soundProof_chiComm {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (wfF : WfMor f X Y) (wfMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (ihF : SoundMorFull X Y f) :
    SoundProofFull X .omega
      (.comp X Y .omega (.chi X Y f mono) f)
      (.comp X .top .omega .true (.bang X))
      (.chiComm X Y f mono) where
  soundF := soundMor_comp (.chi wfF wfMono) wfF soundMor_chi ihF
  soundG := soundMor_comp .true (.bang (wfOb_of_wfMor wfF).1) soundMor_true (soundMor_bang X)
  extEq := fun h => by simp [isExtEq] at h
  soundAt := by
    intro _ x₁ x₂ ex _ hx
    rcases (perOps_sound X).dom_sound hx with ⟨hdom, hself₁⟩
    rcases ihF true x₁ x₁ (self X x₁) (fun _ => rfl) hself₁ with ⟨ef, hef, hYf⟩
    let bFwd := Expr.unit
    let bBwd := Expr.pair (.var 1) (.app (compileRawMor true f) (.var 1))
    simp only [semMor_comp, semMor_chi, semMor_bang, semMor_true, compileRawProof]
    refine ⟨.pair (.clos bFwd [self X x₁, ex]) (.clos bBwd [self X x₁, ex]), ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.letE (Eval.app_closed hdom (Eval.var rfl))
          (Eval.pair (Eval.lam bFwd _) (Eval.lam bBwd _)))
    · rw [semOb_omega]
      refine ⟨.clos bFwd [self X x₁, ex], .clos bBwd [self X x₁, ex], rfl, ?_, ?_⟩
      · intro w _
        exact ⟨.unit, ⟨bFwd, [self X x₁, ex], rfl, Eval.unit _⟩, trivial⟩
      · intro w _
        refine ⟨.pair (self X x₁) ef, ⟨bBwd, [self X x₁, ex], rfl, ?_⟩, ?_⟩
        · exact Eval.pair (Eval.var (idx := 1) rfl) (Eval.app_closed hef (Eval.var (idx := 1) rfl))
        · exact ⟨x₁, self X x₁, ef, rfl, hself₁, hYf⟩

theorem soundProof_omegaFactor {X Y : RawOb} {f : RawMor} {mono : RawProof}
    (wfF : WfMor f X Y) (wfMono : WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f))
    (ihF : SoundMorFull X Y f)
    (ihMono : SoundProofFull (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) mono) :
    SoundProofFull (.fib Y .top .omega (.chi X Y f mono) .true) Y
      (.comp (.fib Y .top .omega (.chi X Y f mono) .true) X Y f (.omega X Y f mono))
      (.pi1 Y .top .omega (.chi X Y f mono) .true)
      (.omegaFactor X Y f mono) where
  soundF := soundMor_comp wfF (.omega wfF wfMono) ihF (soundMor_omega ihMono)
  soundG := soundMor_pi1 Y .top .omega (.chi X Y f mono) .true
  extEq := by
    intro hExt ⟨y, ⟨⟩, es⟩ _ hx
    simp only [isExtEq] at hExt
    rw [semOb_fib] at hx
    rcases hx with ⟨_, _, _, _, _, hes, _⟩
    simp only [semMor_true] at hes
    have hex : ∃ x : RawEl X, ∃ vx ef, SndAppEval es .unit (.pair vx ef) ∧
        semOb X x x vx ∧ semOb Y (semMor f X Y x) y ef := by
      rw [semOb_omega] at hes
      rcases hes with ⟨fwd, bwd, hesEq, _, hbwd'⟩
      rcases hbwd' .unit trivial with ⟨_, ⟨b, env, rfl, hev⟩, hw'⟩
      rw [semMor_chi] at hw'
      rcases hw' with ⟨x₀, vx₀, ef₀, rfl, hvx₀, hef₀⟩
      exact ⟨x₀, vx₀, ef₀, ⟨fwd, .clos b env, hesEq, b, env, rfl, hev⟩, hvx₀, hef₀⟩
    simp only [semMor_comp, semMor_omega_gen, semMor_pi1_gen]
    rcases Classical.epsilon_spec hex with ⟨vx₁, ef₁, _, _, hef₁⟩
    exact eq_of_isDiscrete hExt hef₁
  soundAt := by
    intro diag ⟨y₁, ⟨⟩, es₁⟩ ⟨y₂, ⟨⟩, es₂⟩ e hdiag hx
    rw [semOb_fib] at hx
    rcases hx with ⟨ea, eb, rfl, hy, _, hes₁, _⟩
    simp only [semMor_true] at hes₁
    have hEx₁ : ∃ x : RawEl X, ∃ vx ef, SndAppEval es₁ .unit (.pair vx ef) ∧
        semOb X x x vx ∧ semOb Y (semMor f X Y x) y₁ ef := by
      rw [semOb_omega] at hes₁
      rcases hes₁ with ⟨fwd, bwd, hesEq, _, hbwd⟩
      rcases hbwd .unit trivial with ⟨w, ⟨b, env, rfl, hev⟩, hw⟩
      rw [semMor_chi] at hw
      rcases hw with ⟨x₀, vx₀, ef₀, rfl, hvx₀, hef₀⟩
      exact ⟨x₀, vx₀, ef₀, ⟨fwd, .clos b env, hesEq, b, env, rfl, hev⟩, hvx₀, hef₀⟩
    let x₁ := Classical.epsilon (fun x : RawEl X => ∃ vx ef, SndAppEval es₁ .unit (.pair vx ef) ∧
      semOb X x x vx ∧ semOb Y (semMor f X Y x) y₁ ef)
    rcases Classical.epsilon_spec hEx₁ with ⟨vx₁, ef₁, hsnd₁, hvx₁, hef₁⟩
    simp only [semMor_comp, semMor_omega_gen, semMor_pi1_gen, compileRawProof]
    change ∃ e', EvalClosedApp (compileRawProof diag (.omegaFactor X Y f mono))
        (Val.tuple4 ea eb es₁ es₂) e' ∧ semOb Y (semMor f X Y x₁) y₂ e'
    cases Y with
    | top =>
      cases (semMor f X .top x₁); cases y₂
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      rw [semOb_nat] at hy hef₁
      refine ⟨ea, EvalClosedApp.of_clam (Eval.fst4 (Eval.var rfl)), ?_⟩
      rw [semOb_nat]
      exact ⟨hef₁.1.trans hy.1, by rw [hef₁.1]; exact hy.2⟩
    | omega | fib _ _ _ _ _ | exp _ _ =>
      cases diag with
      | true =>
        have hxy := hdiag rfl
        have hyEq : y₁ = y₂ := by cases hxy; rfl
        subst hyEq
        exact ⟨ef₁, EvalClosedApp.of_clam
          (Eval.snd (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hsnd₁)), hef₁⟩
      | false =>
        rcases (perOps_sound _).trans_sound hef₁ hy with ⟨e', he', hSem⟩
        exact ⟨e', EvalClosedApp.of_clam
          (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hsnd₁)
            (Eval.app2_closed he' (Eval.snd (Eval.var (idx := 0) rfl)) (Eval.fst4 (Eval.var (idx := 1) rfl)))),
          hSem⟩

theorem soundProof_chiUnique {Y : RawOb} {f g u v : RawMor} {p₁ p₂ : RawProof}
    (ihF : SoundMorFull Y .omega f)
    (ihG : SoundMorFull Y .omega g)
    (ihU : SoundMorFull (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) u)
    (ihV : SoundMorFull (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) v)
    (ihP₁ : SoundProofFull (.fib Y .top .omega f .true) Y
      (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y
        (.pi1 Y .top .omega g .true) u)
      (.pi1 Y .top .omega f .true) p₁)
    (ihP₂ : SoundProofFull (.fib Y .top .omega g .true) Y
      (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y
        (.pi1 Y .top .omega f .true) v)
      (.pi1 Y .top .omega g .true) p₂) :
    SoundProofFull Y .omega f g (.chiUnique Y f g u v p₁ p₂) where
  soundF := ihF
  soundG := ihG
  extEq := fun h => by simp [isExtEq] at h
  soundAt := by
    intro diag y₁ y₂ ey hdiag hy
    have hd := diag_or_discrete hdiag hy
    rcases (perOps_sound Y).dom_sound hy with ⟨hdomY, hself₁⟩
    rcases (perOps_sound Y).cod_sound hy with ⟨hcodY, hself₂⟩
    rcases (perOps_sound Y).sym_sound hy with ⟨eySym, heySym, hySym⟩
    let opsY := perOps Y
    let fwdBody :=
      if isExtEq p₁ then
        if diag || isDiscrete Y then
          Expr.letE (.pair (.lam .unit) (.lam (.var 1)))
          (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
          (.letE (.app (compileRawMor true u) (.var 0))
            (.app (.snd (.thd4 (.var 0))) .unit)))
        else
          Expr.letE (.pair (.lam .unit) (.lam (.var 1)))
          (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
          (.letE (.app (compileRawMor true u) (.var 0))
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
            (.app (.fst (.app (compileRawMor false g) (.var 5))) (.var 0)))))
      else
        Expr.letE (.pair (.lam .unit) (.lam (.var 1)))
        (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
        (.letE (.app (compileRawMor true u) (.var 0))
        (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.letE (.app (compileRawProof true p₁) (.var 2))
        (.letE (.app2 opsY.trans (.var 0) (.var 6))
          (.app (.fst (.app (compileRawMor false g) (.var 0))) (.var 2)))))))
    let bwdBody :=
      if isExtEq p₂ then
        if diag || isDiscrete Y then
          Expr.letE (.pair (.lam .unit) (.lam (.var 1)))
          (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
          (.letE (.app (compileRawMor true v) (.var 0))
            (.app (.snd (.thd4 (.var 0))) .unit)))
        else
          Expr.letE (.pair (.lam .unit) (.lam (.var 1)))
          (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
          (.letE (.app (compileRawMor true v) (.var 0))
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
            (.app (.fst (.app (compileRawMor false f) (.app opsY.sym (.var 5)))) (.var 0)))))
      else
        Expr.letE (.pair (.lam .unit) (.lam (.var 1)))
        (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
        (.letE (.app (compileRawMor true v) (.var 0))
        (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.letE (.app (compileRawProof true p₂) (.var 2))
        (.letE (.app2 opsY.trans (.var 0) (.app opsY.sym (.var 6)))
          (.app (.fst (.app (compileRawMor false f) (.var 0))) (.var 2)))))))
    change ∃ e', EvalClosedApp (Expr.clam (.pair (.lam fwdBody) (.lam bwdBody))) ey e' ∧
      semOb .omega (semMor f Y .omega y₁) (semMor g Y .omega y₂) e'
    refine ⟨.pair (.clos fwdBody [ey]) (.clos bwdBody [ey]),
      EvalClosedApp.of_clam (Eval.pair (Eval.lam fwdBody [ey]) (Eval.lam bwdBody [ey])), ?_⟩
    rw [semOb_omega]
    refine ⟨.clos fwdBody [ey], .clos bwdBody [ey], rfl, ?_, ?_⟩
    · intro w hw
      let esF : Val := .pair (.clos .unit [w, ey]) (.clos (.var 1) [w, ey])
      have hesF : semOb .omega (semMor f Y .omega y₁) (semMor .true .top .omega ()) esF := by
        rw [semOb_omega, semMor_true]
        exact ⟨.clos .unit [w, ey], .clos (.var 1) [w, ey], rfl,
          fun _ _ => ⟨.unit, ⟨.unit, [w, ey], rfl, Eval.unit _⟩, trivial⟩,
          fun _ _ => ⟨w, ⟨.var 1, [w, ey], rfl, Eval.var rfl⟩, hw⟩⟩
      let vt₁ : Val := Val.tuple4 (self Y y₁) .unit esF esF
      have hvt₁ : semOb (.fib Y .top .omega f .true) (y₁, (), esF) (y₁, (), esF) vt₁ := by
        rw [semOb_fib]
        exact ⟨self Y y₁, .unit, rfl, hself₁, by simp, hesF, hesF⟩
      rcases ihU true (y₁, (), esF) (y₁, (), esF) vt₁ (fun _ => rfl) hvt₁ with ⟨vu, hvu, hvuSem⟩
      cases huEq : semMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) (y₁, (), esF) with
      | mk yu urest =>
        cases urest with
        | mk uunit esU =>
          cases uunit
          rw [huEq, semOb_fib] at hvuSem
          rcases hvuSem with ⟨eau, ebu, hvuEq, _, _, hesU, _⟩
          rw [semOb_omega, semMor_true] at hesU
          rcases hesU with ⟨fwdU, bwdU, hesUEq, _, hbwdU⟩
          rcases hbwdU .unit trivial with ⟨wg, ⟨bU, envU, rfl, hevU⟩, hwg⟩
          have hsndU : SndAppEval esU .unit wg := ⟨fwdU, .clos bU envU, hesUEq, bU, envU, rfl, hevU⟩
          have hSetup : ∀ {rest : Expr} {out : Val},
              Eval rest [vu, vt₁, esF, w, ey] out →
              Eval (.letE (.pair (.lam .unit) (.lam (.var 1)))
                (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
                (.letE (.app (compileRawMor true u) (.var 0)) rest))) [w, ey] out := by
            intro rest out hrest
            exact Eval.letE (Eval.pair (Eval.lam _ _) (Eval.lam _ _))
              (Eval.letE (Eval.tuple4 (Eval.app_closed hdomY (Eval.var (idx := 2) rfl))
                  (Eval.unit _) (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                (Eval.letE (Eval.app_closed hvu (Eval.var (idx := 0) rfl)) hrest))
          have hvuVar : Eval (.var 0) [vu, vt₁, esF, w, ey] (Val.tuple4 eau ebu esU esU) :=
            Eval.var (idx := 0) (congrArg some hvuEq)
          dsimp only [fwdBody]
          by_cases hep₁ : isExtEq p₁ = true
          · simp only [hep₁, ↓reduceIte]
            have hyu₁ : yu = y₁ := by
              have hEq := ihP₁.extEq hep₁ (y₁, (), esF) vt₁ hvt₁
              simp only [semMor_comp] at hEq
              rw [huEq, semMor_pi1_gen, semMor_pi1_gen] at hEq
              exact hEq
            by_cases hdy : (diag || isDiscrete Y) = true
            · simp only [hdy, ↓reduceIte]
              have hyEq := hd hdy
              have hyu₂ : yu = y₂ := hyu₁.trans hyEq
              refine ⟨wg, ⟨_, [ey], rfl, hSetup (eval_snd_app_gen (Eval.thd4 hvuVar)
                (Eval.unit _) hsndU)⟩, by rw [← hyu₂]; exact hwg⟩
            · simp only [hdy, Bool.false_eq_true, ↓reduceIte]
              rcases ihG false y₁ y₂ ey (fun h => Bool.noConfusion h) hy with ⟨eg, heg, hge⟩
              rw [semOb_omega] at hge
              rcases hge with ⟨fwdG, bwdG, rfl, hfwdG, _⟩
              rcases hfwdG wg (by rw [← hyu₁]; exact hwg) with ⟨wg', hwgApp, hwg'⟩
              refine ⟨wg', ⟨_, [ey], rfl, hSetup (Eval.letE
                (eval_snd_app_gen (Eval.thd4 hvuVar) (Eval.unit _) hsndU)
                (Eval.app (Eval.fst (Eval.app_closed heg (Eval.var (idx := 5) rfl)))
                  (Eval.var (idx := 0) rfl) hwgApp))⟩, hwg'⟩
          · simp only [hep₁, Bool.false_eq_true, ↓reduceIte]
            rcases ihP₁.soundAt true (y₁, (), esF) (y₁, (), esF) vt₁ (fun _ => rfl) hvt₁ with ⟨ep₁, hep₁', hYp₁⟩
            simp only [semMor_comp] at hYp₁
            rw [huEq, semMor_pi1_gen, semMor_pi1_gen] at hYp₁
            rcases (perOps_sound Y).trans_sound hYp₁ hy with ⟨eyu₂, heyu₂, hYu₂⟩
            rcases ihG false yu y₂ eyu₂ (fun h => Bool.noConfusion h) hYu₂ with ⟨eg, heg, hge⟩
            rw [semOb_omega] at hge
            rcases hge with ⟨fwdG, bwdG, rfl, hfwdG, _⟩
            rcases hfwdG wg hwg with ⟨wg', hwgApp, hwg'⟩
            refine ⟨wg', ⟨_, [ey], rfl, hSetup
              (Eval.letE (eval_snd_app_gen (Eval.thd4 hvuVar) (Eval.unit _) hsndU)
              (Eval.letE (Eval.app_closed hep₁' (Eval.var (idx := 2) rfl))
              (Eval.letE (Eval.app2_closed heyu₂ (Eval.var (idx := 0) rfl) (Eval.var (idx := 6) rfl))
              (Eval.app (Eval.fst (Eval.app_closed heg (Eval.var (idx := 0) rfl)))
                (Eval.var (idx := 2) rfl) hwgApp))))⟩, hwg'⟩
    · intro w hw
      let esG : Val := .pair (.clos .unit [w, ey]) (.clos (.var 1) [w, ey])
      have hesG : semOb .omega (semMor g Y .omega y₂) (semMor .true .top .omega ()) esG := by
        rw [semOb_omega, semMor_true]
        exact ⟨.clos .unit [w, ey], .clos (.var 1) [w, ey], rfl,
          fun _ _ => ⟨.unit, ⟨.unit, [w, ey], rfl, Eval.unit _⟩, trivial⟩,
          fun _ _ => ⟨w, ⟨.var 1, [w, ey], rfl, Eval.var rfl⟩, hw⟩⟩
      let vt₂ : Val := Val.tuple4 (self Y y₂) .unit esG esG
      have hvt₂ : semOb (.fib Y .top .omega g .true) (y₂, (), esG) (y₂, (), esG) vt₂ := by
        rw [semOb_fib]
        exact ⟨self Y y₂, .unit, rfl, hself₂, by simp, hesG, hesG⟩
      rcases ihV true (y₂, (), esG) (y₂, (), esG) vt₂ (fun _ => rfl) hvt₂ with ⟨vv, hvv, hvvSem⟩
      cases hvEq : semMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) (y₂, (), esG) with
      | mk yv vrest =>
        cases vrest with
        | mk vunit esV =>
          cases vunit
          rw [hvEq, semOb_fib] at hvvSem
          rcases hvvSem with ⟨eav, ebv, hvvEq, _, _, hesV, _⟩
          rw [semOb_omega, semMor_true] at hesV
          rcases hesV with ⟨fwdV, bwdV, hesVEq, _, hbwdV⟩
          rcases hbwdV .unit trivial with ⟨wf, ⟨bV, envV, rfl, hevV⟩, hwf⟩
          have hsndV : SndAppEval esV .unit wf := ⟨fwdV, .clos bV envV, hesVEq, bV, envV, rfl, hevV⟩
          have hSetup : ∀ {rest : Expr} {out : Val},
              Eval rest [vv, vt₂, esG, w, ey] out →
              Eval (.letE (.pair (.lam .unit) (.lam (.var 1)))
                (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
                (.letE (.app (compileRawMor true v) (.var 0)) rest))) [w, ey] out := by
            intro rest out hrest
            exact Eval.letE (Eval.pair (Eval.lam _ _) (Eval.lam _ _))
              (Eval.letE (Eval.tuple4 (Eval.app_closed hcodY (Eval.var (idx := 2) rfl))
                  (Eval.unit _) (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                (Eval.letE (Eval.app_closed hvv (Eval.var (idx := 0) rfl)) hrest))
          have hvvVar : Eval (.var 0) [vv, vt₂, esG, w, ey] (Val.tuple4 eav ebv esV esV) :=
            Eval.var (idx := 0) (congrArg some hvvEq)
          dsimp only [bwdBody]
          by_cases hep₂ : isExtEq p₂ = true
          · simp only [hep₂, ↓reduceIte]
            have hyv₂ : yv = y₂ := by
              have hEq := ihP₂.extEq hep₂ (y₂, (), esG) vt₂ hvt₂
              simp only [semMor_comp] at hEq
              rw [hvEq, semMor_pi1_gen, semMor_pi1_gen] at hEq
              exact hEq
            by_cases hdy : (diag || isDiscrete Y) = true
            · simp only [hdy, ↓reduceIte]
              have hyEq := hd hdy
              have hyv₁ : yv = y₁ := hyv₂.trans hyEq.symm
              refine ⟨wf, ⟨_, [ey], rfl, hSetup (eval_snd_app_gen (Eval.thd4 hvvVar)
                (Eval.unit _) hsndV)⟩, by rw [← hyv₁]; exact hwf⟩
            · simp only [hdy, Bool.false_eq_true, ↓reduceIte]
              rcases ihF false y₂ y₁ eySym (fun h => Bool.noConfusion h) hySym with ⟨ef, hef, hfe⟩
              rw [semOb_omega] at hfe
              rcases hfe with ⟨fwdF, bwdF, rfl, hfwdF, _⟩
              rcases hfwdF wf (by rw [← hyv₂]; exact hwf) with ⟨wf', hwfApp, hwf'⟩
              refine ⟨wf', ⟨_, [ey], rfl, hSetup (Eval.letE
                (eval_snd_app_gen (Eval.thd4 hvvVar) (Eval.unit _) hsndV)
                (Eval.app (Eval.fst (Eval.app_closed hef (Eval.app_closed heySym (Eval.var (idx := 5) rfl))))
                  (Eval.var (idx := 0) rfl) hwfApp))⟩, hwf'⟩
          · simp only [hep₂, Bool.false_eq_true, ↓reduceIte]
            rcases ihP₂.soundAt true (y₂, (), esG) (y₂, (), esG) vt₂ (fun _ => rfl) hvt₂ with ⟨ep₂, hep₂', hYp₂⟩
            simp only [semMor_comp] at hYp₂
            rw [hvEq, semMor_pi1_gen, semMor_pi1_gen] at hYp₂
            rcases (perOps_sound Y).trans_sound hYp₂ hySym with ⟨eyv₁, heyv₁, hYv₁⟩
            rcases ihF false yv y₁ eyv₁ (fun h => Bool.noConfusion h) hYv₁ with ⟨ef, hef, hfe⟩
            rw [semOb_omega] at hfe
            rcases hfe with ⟨fwdF, bwdF, rfl, hfwdF, _⟩
            rcases hfwdF wf hwf with ⟨wf', hwfApp, hwf'⟩
            refine ⟨wf', ⟨_, [ey], rfl, hSetup
              (Eval.letE (eval_snd_app_gen (Eval.thd4 hvvVar) (Eval.unit _) hsndV)
              (Eval.letE (Eval.app_closed hep₂' (Eval.var (idx := 2) rfl))
              (Eval.letE (Eval.app2_closed heyv₁ (Eval.var (idx := 0) rfl)
                  (Eval.app_closed heySym (Eval.var (idx := 6) rfl)))
              (Eval.app (Eval.fst (Eval.app_closed hef (Eval.var (idx := 0) rfl)))
                (Eval.var (idx := 2) rfl) hwfApp))))⟩, hwf'⟩

theorem soundProof_imIntro {E B : RawOb} {p : RawMor}
    (wfP : WfMor p E B) (ihP : SoundMorFull E B p) :
    SoundProofFull E .omega
      (.comp E B .omega (.im E B p) p)
      (.comp E .top .omega .true (.bang E))
      (.imIntro E B p) where
  soundF := soundMor_comp (.im wfP) wfP soundMor_im ihP
  soundG := soundMor_comp .true (.bang (wfOb_of_wfMor wfP).1) soundMor_true (soundMor_bang E)
  extEq := fun h => by simp [isExtEq] at h
  soundAt := by
    intro diag x₁ x₂ ex hdiag hx
    simp only [semMor_comp, semMor_im, semMor_bang, semMor_true, compileRawProof]
    cases hdx : (diag || isDiscrete E) with
    | true =>
      have hxEq := diag_or_discrete hdiag hx hdx
      subst hxEq
      rcases ihP true x₁ x₁ ex (fun _ => rfl) hx with ⟨ef, hef, hBf⟩
      let bFwd := Expr.unit
      let bBwd := Expr.pair (.var 1) (.app (compileRawMor true p) (.var 1))
      refine ⟨.pair (.clos bFwd [ex]) (.clos bBwd [ex]), ?_, ?_⟩
      · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam bFwd _) (Eval.lam bBwd _))
      · rw [semOb_omega]
        refine ⟨.clos bFwd [ex], .clos bBwd [ex], rfl, ?_, ?_⟩
        · intro w _
          exact ⟨.unit, ⟨bFwd, [ex], rfl, Eval.unit _⟩, trivial⟩
        · intro w _
          refine ⟨.pair ex ef, ⟨bBwd, [ex], rfl, ?_⟩, ?_⟩
          · exact Eval.pair (Eval.var (idx := 1) rfl) (Eval.app_closed hef (Eval.var (idx := 1) rfl))
          · exact ⟨x₁, ex, ef, rfl, hx, hBf⟩
    | false =>
      rcases (perOps_sound E).dom_sound hx with ⟨hdom, hself₁⟩
      rcases ihP true x₁ x₁ (self E x₁) (fun _ => rfl) hself₁ with ⟨ef, hef, hBf⟩
      let bFwd := Expr.unit
      let bBwd := Expr.letE (.app (perOps E).dom (.var 1)) (.pair (.var 0) (.app (compileRawMor true p) (.var 0)))
      refine ⟨.pair (.clos bFwd [ex]) (.clos bBwd [ex]), ?_, ?_⟩
      · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam bFwd _) (Eval.lam bBwd _))
      · rw [semOb_omega]
        refine ⟨.clos bFwd [ex], .clos bBwd [ex], rfl, ?_, ?_⟩
        · intro w _
          exact ⟨.unit, ⟨bFwd, [ex], rfl, Eval.unit _⟩, trivial⟩
        · intro w _
          refine ⟨.pair (self E x₁) ef, ⟨bBwd, [ex], rfl, ?_⟩, ?_⟩
          · exact Eval.letE (Eval.app_closed hdom (Eval.var (idx := 1) rfl))
              (Eval.pair (Eval.var (idx := 0) rfl) (Eval.app_closed hef (Eval.var (idx := 0) rfl)))
          · exact ⟨x₁, self E x₁, ef, rfl, hself₁, hBf⟩

theorem soundProof_imElim {E B : RawOb} {p ψ : RawMor} {h : RawProof}
    (wfP : WfMor p E B) (wfPsi : WfMor ψ B .omega)
    (ihPsi : SoundMorFull B .omega ψ)
    (ihH : SoundProofFull E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E)) h) :
    SoundProofFull (.fib B .top .omega (.im E B p) .true) .omega
      (.comp (.fib B .top .omega (.im E B p) .true) B .omega ψ (.pi1 B .top .omega (.im E B p) .true))
      (.comp (.fib B .top .omega (.im E B p) .true) .top .omega .true (.bang (.fib B .top .omega (.im E B p) .true)))
      (.imElim E B p ψ h) where
  soundF := soundMor_comp wfPsi (.pi1 (.im wfP) .true) ihPsi (soundMor_pi1 B .top .omega (.im E B p) .true)
  soundG := soundMor_comp .true (.bang (.fib (wfOb_of_wfMor wfP).2 .top .omega (.im wfP) .true))
    soundMor_true (soundMor_bang _)
  extEq := fun hEq => by simp [isExtEq] at hEq
  soundAt := by
    intro _ ⟨b₁, ⟨⟩, es₁⟩ ⟨b₂, ⟨⟩, es₂⟩ e _ hx
    rw [semOb_fib] at hx
    rcases hx with ⟨ea, eb, rfl, _, _, hes₁, _⟩
    simp only [semMor_true] at hes₁
    rw [semOb_omega] at hes₁
    rcases hes₁ with ⟨fwd, bwd, hesEq, _, hbwd⟩
    rcases hbwd .unit trivial with ⟨w, ⟨b_es, env_es, rfl, hev_es⟩, hw⟩
    rw [semMor_im] at hw
    rcases hw with ⟨x₀, vx₀, eb₀, rfl, hvx₀, heb₀⟩
    have hSnd : SndAppEval es₁ .unit (.pair vx₀ eb₀) :=
      ⟨fwd, .clos b_es env_es, hesEq, b_es, env_es, rfl, hev_es⟩
    let env0 : List Val := [.pair vx₀ eb₀, Val.tuple4 ea eb es₁ es₂]
    let bBwd : Expr := .app (.fst (.app (compileRawMor false ψ) (.snd (.var 1))))
      (.app (.snd (.app (compileRawProof true h) (.fst (.var 1)))) (.var 0))
    simp only [semMor_comp, semMor_pi1_gen, semMor_bang, semMor_true, compileRawProof]
    refine ⟨.pair (.clos .unit env0) (.clos bBwd env0), ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.var rfl)) (Eval.unit _) hSnd)
          (Eval.pair (Eval.lam .unit env0) (Eval.lam bBwd env0)))
    · rw [semOb_omega]
      refine ⟨.clos .unit env0, .clos bBwd env0, rfl, ?_, ?_⟩
      · intro a _
        exact ⟨.unit, ⟨.unit, env0, rfl, Eval.unit _⟩, trivial⟩
      · intro a _
        rcases ihH.soundAt true x₀ x₀ vx₀ (fun _ => rfl) hvx₀ with ⟨eh, heh, hsemH⟩
        simp only [semMor_comp, semMor_bang, semMor_true] at hsemH
        rw [semOb_omega] at hsemH
        rcases hsemH with ⟨_, bwdH, rfl, _, hbwdH⟩
        rcases hbwdH a trivial with ⟨c₀, hc₀App, hPsiPx⟩
        rcases ihPsi false (semMor p E B x₀) b₁ eb₀ (fun hF => Bool.noConfusion hF) heb₀ with ⟨eψ, heψ, hsemPsi⟩
        rw [semOb_omega] at hsemPsi
        rcases hsemPsi with ⟨fwdPsi, _, rfl, hfwdPsi, _⟩
        rcases hfwdPsi c₀ hPsiPx with ⟨c, hcApp, hcSem⟩
        refine ⟨c, ⟨bBwd, env0, rfl, ?_⟩, hcSem⟩
        exact Eval.app
          (Eval.fst (Eval.app_closed heψ (Eval.snd (Eval.var (idx := 1) rfl))))
          (Eval.app (Eval.snd (Eval.app_closed heh (Eval.fst (Eval.var (idx := 1) rfl))))
            (Eval.var (idx := 0) rfl) hc₀App)
          hcApp

theorem soundProof_imElimParam {P E B : RawOb} {p ρ : RawMor} {h : RawProof}
    (wfM : WfMor p E B) (wfρ : WfMor ρ (rawProd P (rawImComp E B p)) .omega)
    (ihP : SoundMorFull E B p)
    (ihρ : SoundMorFull (rawProd P (rawImComp E B p)) .omega ρ)
    (ihH : SoundProofFull (rawProd P E) .omega
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
      (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))) h) :
    SoundProofFull (rawProd P (rawImComp E B p)) .omega
      ρ
      (.comp (rawProd P (rawImComp E B p)) .top .omega .true (.bang (rawProd P (rawImComp E B p))))
      (.imElimParam P E B p ρ h) where
  soundF := ihρ
  soundG := soundMor_comp .true (.bang (wfOb_of_wfMor wfρ).1) soundMor_true (soundMor_bang _)
  extEq := fun hEq => by simp [isExtEq] at hEq
  soundAt := by
    intro _ ⟨a₁, ⟨b₁, ⟨⟩, es₁⟩, ep₁⟩ ⟨a₂, ⟨b₂, ⟨⟩, es₂⟩, ep₂⟩ e _ hx
    rw [semOb_fib] at hx
    rcases hx with ⟨ea, ei, rfl, hPa, hI, hTopOuter, _⟩
    rw [semOb_fib] at hI
    rcases hI with ⟨eb, eu, rfl, _, _, hes₁, _⟩
    rcases (perOps_sound P).dom_sound hPa with ⟨hdomP, hselfP⟩
    have hes₁' := hes₁
    simp only [semMor_true] at hes₁'
    rw [semOb_omega] at hes₁'
    rcases hes₁' with ⟨fwd₁, bwd₁, hesEq, _, hbwd₁⟩
    rcases hbwd₁ .unit trivial with ⟨w₁, ⟨b_es, env_es, rfl, hev_es⟩, hw₁⟩
    rw [semMor_im] at hw₁
    rcases hw₁ with ⟨x₀, vx₀, eb₀, rfl, hvx₀, heb₀⟩
    have hSnd : SndAppEval es₁ .unit (.pair vx₀ eb₀) :=
      ⟨fwd₁, .clos b_es env_es, hesEq, b_es, env_es, rfl, hev_es⟩
    rcases (perOps_sound E).dom_sound hvx₀ with ⟨hdomE, hselfE⟩
    rcases sound_wrapFibWitness .omega (soundProof_imIntro wfM ihP) hselfE with ⟨es₀, hes₀Eval, hes₀Sem⟩
    simp only [semMor_comp, semMor_bang] at hes₀Sem
    have hesIntroEq : evalClosedAppChoice (wrapFibWitness .omega (compileRawProof true (.imIntro E B p))) (self E x₀) = es₀ :=
      evalClosedAppChoice_eq hes₀Eval
    have hMapEq : semMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) (a₁, x₀, .unit) =
        (a₁, (semMor p E B x₀, (), es₀), .unit) := by
      simp only [rawImParamMap, rawImLift, rawImComp, semMor_fib, semMor_comp, semMor_id, semMor_pi1, semMor_pi2, semMor_bang]
      rw [hesIntroEq]
      simp only [wrapFibWitness]
      rw [evalClosedAppChoice_eq (EvalClosedApp.of_clam (Eval.unit _) : EvalClosedApp (.clam .unit) _ .unit)]
    let eFull := Val.tuple4 ea (Val.tuple4 eb eu es₁ es₂) ep₁ ep₂
    let ezDom : Expr := .tuple4 (.var 3) (.var 1) .unit .unit
    let ezTr : Expr := .tuple4 (.var 3)
      (.tuple4 (.snd (.var 2)) .unit (.var 0) (.thd4 (.snd4 (.var 5)))) .unit (.thd4 (.var 5))
    let bBwd : Expr :=
      .letE (.app (perOps P).dom (.fst4 (.var 1)))
      (.letE (.app (.snd (.thd4 (.snd4 (.var 2)))) .unit)
      (.letE (.app (perOps E).dom (.fst (.var 0)))
      (.letE (.app (wrapFibWitness .omega (compileRawProof true (.imIntro E B p))) (.var 0))
        (.app (.fst (.app (compileRawMor false ρ) ezTr))
          (.app (.snd (.app (compileRawProof true h) ezDom)) (.var 4))))))
    simp only [semMor_comp, semMor_bang, semMor_true, compileRawProof]
    refine ⟨.pair (.clos .unit [eFull]) (.clos bBwd [eFull]), ?_, ?_⟩
    · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam .unit [eFull]) (Eval.lam bBwd [eFull]))
    · rw [semOb_omega]
      refine ⟨.clos .unit [eFull], .clos bBwd [eFull], rfl, ?_, ?_⟩
      · intro w _
        exact ⟨.unit, ⟨.unit, [eFull], rfl, Eval.unit _⟩, trivial⟩
      · intro a _
        have hDomSem : semOb (rawProd P E) (a₁, x₀, .unit) (a₁, x₀, .unit)
            (.tuple4 (self P a₁) (self E x₀) .unit .unit) := by
          rw [semOb_fib]
          exact ⟨self P a₁, self E x₀, rfl, hselfP, hselfE, by simp, by simp⟩
        rcases ihH.soundAt true (a₁, x₀, .unit) (a₁, x₀, .unit)
            (.tuple4 (self P a₁) (self E x₀) .unit .unit) (fun _ => rfl) hDomSem with ⟨eh, heh, hsemH⟩
        simp only [semMor_comp, semMor_bang, semMor_true] at hsemH
        rw [hMapEq] at hsemH
        rw [semOb_omega] at hsemH
        rcases hsemH with ⟨_, bwdH, rfl, _, hbwdH⟩
        rcases hbwdH a trivial with ⟨c₀, hc₀App, hRhoMap⟩
        have hTrSem : semOb (rawProd P (rawImComp E B p))
            (a₁, (semMor p E B x₀, (), es₀), .unit)
            (a₁, (b₁, (), es₁), ep₁)
            (.tuple4 (self P a₁) (.tuple4 eb₀ .unit es₀ es₁) .unit ep₁) := by
          rw [semOb_fib]
          refine ⟨self P a₁, .tuple4 eb₀ .unit es₀ es₁, rfl, hselfP, ?_, by simp, hTopOuter⟩
          rw [semOb_fib]
          exact ⟨eb₀, .unit, rfl, heb₀, by simp, hes₀Sem, hes₁⟩
        rcases ihρ false _ _ (.tuple4 (self P a₁) (.tuple4 eb₀ .unit es₀ es₁) .unit ep₁)
            (fun hF => Bool.noConfusion hF) hTrSem with ⟨eρ, heρ, hsemρ⟩
        rw [semOb_omega] at hsemρ
        rcases hsemρ with ⟨fwdρ, _, rfl, hfwdρ, _⟩
        rcases hfwdρ c₀ hRhoMap with ⟨c, hcApp, hcSem⟩
        refine ⟨c, ⟨bBwd, [eFull], rfl, ?_⟩, hcSem⟩
        let envInner : List Val := [es₀, self E x₀, .pair vx₀ eb₀, self P a₁, a, eFull]
        have hezDom : Eval ezDom envInner (.tuple4 (self P a₁) (self E x₀) .unit .unit) :=
          Eval.tuple4 (Eval.var (idx := 3) rfl) (Eval.var (idx := 1) rfl) (Eval.unit _) (Eval.unit _)
        have hezTr : Eval ezTr envInner
            (.tuple4 (self P a₁) (.tuple4 eb₀ .unit es₀ es₁) .unit ep₁) :=
          Eval.tuple4 (Eval.var (idx := 3) rfl)
            (Eval.tuple4 (Eval.snd (Eval.var (idx := 2) rfl)) (Eval.unit _) (Eval.var (idx := 0) rfl)
              (Eval.thd4 (Eval.snd4 (Eval.var (idx := 5) rfl))))
            (Eval.unit _) (Eval.thd4 (Eval.var (idx := 5) rfl))
        exact Eval.letE (Eval.app_closed hdomP (Eval.fst4 (Eval.var (idx := 1) rfl)))
          (Eval.letE (eval_snd_app_gen (Eval.thd4 (Eval.snd4 (Eval.var (idx := 2) rfl))) (Eval.unit _) hSnd)
          (Eval.letE (Eval.app_closed hdomE (Eval.fst (Eval.var rfl)))
          (Eval.letE (Eval.app_closed hes₀Eval (Eval.var rfl))
            (Eval.app
              (Eval.fst (Eval.app_closed heρ hezTr))
              (Eval.app (Eval.snd (Eval.app_closed heh hezDom)) (Eval.var (idx := 4) rfl) hc₀App)
              hcApp))))

private theorem semMor_rawPair_eq (Γ X Y : RawOb) (t u : RawMor) (x : RawEl Γ) :
    semMor (rawPair Γ X Y t u) Γ (rawProd X Y) x = (semMor t Γ X x, semMor u Γ Y x, .unit) := by
  simp only [rawPair, rawProd, semMor_fib, wrapFibWitness]
  rw [evalClosedAppChoice_eq (EvalClosedApp.of_clam (Eval.unit _) : EvalClosedApp (.clam .unit) _ .unit)]

private theorem semMor_rawDiag_eq (X : RawOb) (z : RawEl X) :
    semMor (rawDiag X) X (rawProd X X) z = (z, z, .unit) := by
  simp only [rawDiag, rawPair, semMor_fib, semMor_id, wrapFibWitness]
  rw [evalClosedAppChoice_eq (EvalClosedApp.of_clam (Eval.unit _) : EvalClosedApp (.clam .unit) _ .unit)]

private theorem compileRawProof_diagElim_nonDiscrete
    (d : Bool) (Γ X : RawOb) (mono : RawProof) (t u : RawMor) (h : RawProof)
    (hX : isDiscrete X = false) :
    compileRawProof d (.diagElim Γ X mono t u h) =
      let opsX := perOps X
      let opsG := perOps Γ
      if d || isDiscrete Γ then
        .clam
          (.app (.app (.app opsX.lazyEq
            (.app (compileRawMor true t) (.var 0)))
            (.app (compileRawMor true u) (.var 0)))
            (.lam
              (.letE (.snd (.app (.snd (.app (compileRawProof true h) (.var 1))) .unit))
                (.app2 opsX.trans (.app opsX.sym (.fst4 (.var 0))) (.snd4 (.var 0))))))
      else
        .clam
          (.letE (.app opsG.dom (.var 0))
            (.app (.app (.app opsX.lazyEq
              (.app (compileRawMor true t) (.var 0)))
              (.app (compileRawMor true u) (.app opsG.cod (.var 1))))
              (.lam
                (.letE (.snd (.app (.snd (.app (compileRawProof true h) (.var 1))) .unit))
                  (.app2 opsX.trans
                    (.app2 opsX.trans (.app opsX.sym (.fst4 (.var 0))) (.snd4 (.var 0)))
                    (.app (compileRawMor false u) (.var 3))))))) := by
  cases X with
  | top | nat => simp [isDiscrete] at hX
  | omega | fib _ _ _ _ _ | exp _ _ => rfl

private theorem soundAt_diagElim_nonDiscrete
    {Γ X : RawOb} {mono : RawProof} {t u : RawMor} {h : RawProof}
    (ihT : SoundMorFull Γ X t)
    (ihU : SoundMorFull Γ X u)
    (ihH : SoundProofFull Γ .omega
      (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
      (.comp Γ .top .omega .true (.bang Γ)) h)
    (hX : isDiscrete X = false)
    (diag : Bool) (x₁ x₂ : RawEl Γ) (e : Val) (hdiag : diag = true → x₁ = x₂) (hx : semOb Γ x₁ x₂ e) :
    ∃ e', EvalClosedApp (compileRawProof diag (.diagElim Γ X mono t u h)) e e' ∧
      semOb X (semMor t Γ X x₁) (semMor u Γ X x₂) e' := by
  have mkWitness : ∀ (x₀ : RawEl Γ) (e₀ : Val), semOb Γ x₀ x₀ e₀ →
      ∃ fwdH bwdH vz ea eb ea' eq12,
        EvalClosedApp (compileRawProof true h) e₀ (.pair fwdH bwdH) ∧
        AppEval bwdH .unit (.pair vz (.tuple4 ea eb .unit .unit)) ∧
        EvalClosedApp (perOps X).sym ea ea' ∧
        EvalClosedApp2 (perOps X).trans ea' eb eq12 ∧
        semOb X (semMor t Γ X x₀) (semMor u Γ X x₀) eq12 := by
    intro x₀ e₀ hx₀
    rcases ihH.soundAt true x₀ x₀ e₀ (fun _ => rfl) hx₀ with ⟨eh, heh, hsemH⟩
    simp only [semMor_comp, semMor_bang, semMor_true] at hsemH
    rw [semMor_rawPair_eq] at hsemH
    rw [semOb_omega] at hsemH
    rcases hsemH with ⟨fwdH, bwdH, rfl, _, hbwdH⟩
    rcases hbwdH .unit trivial with ⟨w, hwApp, hwSem⟩
    rw [semMor_chi] at hwSem
    rcases hwSem with ⟨z, vz, ef, rfl, _, heff⟩
    rw [semMor_rawDiag_eq] at heff
    rw [semOb_fib] at heff
    rcases heff with ⟨ea, eb, rfl, hza, hzb, _, _⟩
    rcases (perOps_sound X).sym_sound hza with ⟨ea', hea', haz⟩
    rcases (perOps_sound X).trans_sound haz hzb with ⟨eq12, heq12, hsem12⟩
    exact ⟨fwdH, bwdH, vz, ea, eb, ea', eq12, heh, hwApp, hea', heq12, hsem12⟩
  rw [compileRawProof_diagElim_nonDiscrete diag Γ X mono t u h hX]
  cases hdx : (diag || isDiscrete Γ) with
  | true =>
    simp only [if_true]
    have hxEq : x₁ = x₂ := diag_or_discrete hdiag hx hdx
    subst hxEq
    rcases ihT true x₁ x₁ e (fun _ => rfl) hx with ⟨vF, hvF, hsemF⟩
    rcases ihU true x₁ x₁ e (fun _ => rfl) hx with ⟨vG, hvG, hsemG⟩
    let thBody : Expr :=
      .letE (.snd (.app (.snd (.app (compileRawProof true h) (.var 1))) .unit))
        (.app2 (perOps X).trans (.app (perOps X).sym (.fst4 (.var 0))) (.snd4 (.var 0)))
    let thunkP : Val := .clos thBody [e]
    have hP : ∃ vP, AppEval thunkP .unit vP ∧ semOb X (semMor t Γ X x₁) (semMor u Γ X x₁) vP := by
      rcases mkWitness x₁ e hx with ⟨_, _, _, _, _, _, eq12, heh, hwApp, hea', heq12, hsem12⟩
      refine ⟨eq12, ⟨thBody, [e], rfl, ?_⟩, hsem12⟩
      exact Eval.letE
        (Eval.snd (Eval.app (Eval.snd (Eval.app_closed heh (Eval.var (idx := 1) rfl))) (Eval.unit _) hwApp))
        (Eval.app2_closed heq12 (Eval.app_closed hea' (Eval.fst4 (Eval.var rfl))) (Eval.snd4 (Eval.var rfl)))
    rcases (perOps_sound X).lazyEq_sound hsemF hsemG hP with ⟨e', he', hsem'⟩
    refine ⟨e', EvalClosedApp.of_clam ?_, hsem'⟩
    exact Eval.app3_closed he'
      (Eval.app_closed hvF (Eval.var rfl))
      (Eval.app_closed hvG (Eval.var rfl))
      (Eval.lam thBody [e])
  | false =>
    rcases (perOps_sound Γ).dom_sound hx with ⟨hdomEval, hdomSem⟩
    rcases (perOps_sound Γ).cod_sound hx with ⟨hcodEval, hcodSem⟩
    rcases ihT true x₁ x₁ (self Γ x₁) (fun _ => rfl) hdomSem with ⟨vF, hvF, hsemF⟩
    rcases ihU true x₂ x₂ (self Γ x₂) (fun _ => rfl) hcodSem with ⟨vG, hvG, hsemG⟩
    let thBody : Expr :=
      .letE (.snd (.app (.snd (.app (compileRawProof true h) (.var 1))) .unit))
        (.app2 (perOps X).trans
          (.app2 (perOps X).trans (.app (perOps X).sym (.fst4 (.var 0))) (.snd4 (.var 0)))
          (.app (compileRawMor false u) (.var 3)))
    let thunkP : Val := .clos thBody [self Γ x₁, e]
    have hP : ∃ vP, AppEval thunkP .unit vP ∧ semOb X (semMor t Γ X x₁) (semMor u Γ X x₂) vP := by
      rcases mkWitness x₁ (self Γ x₁) hdomSem with ⟨_, _, _, _, _, _, eq12, heh, hwApp, hea', heq12, hsem12⟩
      rcases ihU false x₁ x₂ e (fun hF => Bool.noConfusion hF) hx with ⟨eu12, heu12, hsemu12⟩
      rcases (perOps_sound X).trans_sound hsem12 hsemu12 with ⟨vP, hvP, hsemP⟩
      refine ⟨vP, ⟨thBody, [self Γ x₁, e], rfl, ?_⟩, hsemP⟩
      exact Eval.letE
        (Eval.snd (Eval.app (Eval.snd (Eval.app_closed heh (Eval.var (idx := 1) rfl))) (Eval.unit _) hwApp))
        (Eval.app2_closed hvP
          (Eval.app2_closed heq12 (Eval.app_closed hea' (Eval.fst4 (Eval.var rfl))) (Eval.snd4 (Eval.var rfl)))
          (Eval.app_closed heu12 (Eval.var (idx := 3) rfl)))
    rcases (perOps_sound X).lazyEq_sound hsemF hsemG hP with ⟨e', he', hsem'⟩
    refine ⟨e', EvalClosedApp.of_clam ?_, hsem'⟩
    exact Eval.letE (Eval.app_closed hdomEval (Eval.var rfl))
      (Eval.app3_closed he'
        (Eval.app_closed hvF (Eval.var rfl))
        (Eval.app_closed hvG (Eval.app_closed hcodEval (Eval.var (idx := 1) rfl)))
        (Eval.lam thBody [self Γ x₁, e]))

theorem soundProof_diagElim {Γ X : RawOb} {mono : RawProof} {t u : RawMor} {h : RawProof}
    (_wfT : WfMor t Γ X) (_wfU : WfMor u Γ X)
    (ihT : SoundMorFull Γ X t)
    (ihU : SoundMorFull Γ X u)
    (ihH : SoundProofFull Γ .omega
      (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
      (.comp Γ .top .omega .true (.bang Γ)) h) :
    SoundProofFull Γ X t u (.diagElim Γ X mono t u h) where
  soundF := ihT
  soundG := ihU
  extEq := by
    intro hEq x ex hx
    simp only [isExtEq] at hEq
    rcases ihH.soundAt true x x ex (fun _ => rfl) hx with ⟨eh, _, hsemH⟩
    simp only [semMor_comp, semMor_bang, semMor_true] at hsemH
    rw [semMor_rawPair_eq] at hsemH
    rw [semOb_omega] at hsemH
    rcases hsemH with ⟨_, bwdH, _, _, hbwdH⟩
    rcases hbwdH .unit trivial with ⟨w, _, hwSem⟩
    rw [semMor_chi] at hwSem
    rcases hwSem with ⟨z, vz, ef, _, _, heff⟩
    rw [semMor_rawDiag_eq] at heff
    rw [semOb_fib] at heff
    rcases heff with ⟨ea, eb, _, hza, hzb, _, _⟩
    rcases (perOps_sound X).sym_sound hza with ⟨ea', _, haz⟩
    rcases (perOps_sound X).trans_sound haz hzb with ⟨eq12, _, hsem12⟩
    exact eq_of_isDiscrete hEq hsem12
  soundAt := by
    intro diag x₁ x₂ e hdiag hx
    cases X with
    | top =>
      cases semMor t Γ .top x₁; cases semMor u Γ .top x₂
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      rcases (perOps_sound Γ).dom_sound hx with ⟨_, hdomSem⟩
      rcases ihH.soundAt true x₁ x₁ (self Γ x₁) (fun _ => rfl) hdomSem with ⟨_, _, hsemH⟩
      simp only [semMor_comp, semMor_bang, semMor_true] at hsemH
      rw [semMor_rawPair_eq] at hsemH
      rw [semOb_omega] at hsemH
      rcases hsemH with ⟨_, bwdH, _, _, hbwdH⟩
      rcases hbwdH .unit trivial with ⟨w, _, hwSem⟩
      rw [semMor_chi] at hwSem
      rcases hwSem with ⟨z, vz, ef, _, _, heff⟩
      rw [semMor_rawDiag_eq] at heff
      rw [semOb_fib] at heff
      rcases heff with ⟨ea, eb, _, hza, hzb, _, _⟩
      rw [semOb_nat] at hza hzb
      have htu1 : semMor t Γ .nat x₁ = semMor u Γ .nat x₁ := hza.1.symm.trans hzb.1
      rcases ihU false x₁ x₂ e (fun hF => Bool.noConfusion hF) hx with ⟨_, _, hu12⟩
      rw [semOb_nat] at hu12
      have htu12 : semMor t Γ .nat x₁ = semMor u Γ .nat x₂ := htu1.trans hu12.1
      rcases ihT (diag || isDiscrete Γ) x₁ x₂ e (diag_or_discrete hdiag hx) hx with ⟨e', he', htSem⟩
      rw [semOb_nat] at htSem
      simp only [compileRawProof]
      refine ⟨e', he', ?_⟩
      rw [semOb_nat]
      exact ⟨htu12, htSem.2⟩
    | omega | fib _ _ _ _ _ | exp _ _ =>
      exact soundAt_diagElim_nonDiscrete ihT ihU ihH rfl diag x₁ x₂ e hdiag hx

private theorem compileRawMor_rawSecBodyLhs (E Γ : RawOb) (p : RawMor) :
    compileRawMor true (RawMor.comp (rawProd (.exp E .nat) .nat) E (rawProd Γ .nat) p (.eval .nat E)) =
      compExpr p (.eval .nat E) (compileRawMor true p) (acNatEvalExpr E) := by
  cases E <;> rfl

theorem soundProof_acNat {E Γ : RawOb} {p : RawMor} {hSurj : RawProof}
    (wfE : WfOb E) (wfΓ : WfOb Γ) (wfP : WfMor p E (rawProd Γ .nat))
    (ihP : SoundMorFull E (rawProd Γ .nat) p)
    (ihSurj : SoundProofFull (rawProd Γ .nat) .omega
      (.im E (rawProd Γ .nat) p) (.comp (rawProd Γ .nat) .top .omega .true (.bang (rawProd Γ .nat))) hSurj) :
    SoundProofFull Γ .omega
      (.im (rawSecOb E Γ p) Γ (rawSecProj E Γ p))
      (.comp Γ .top .omega .true (.bang Γ))
      (.acNat E Γ p hSurj) where
  soundF := soundMor_im
  soundG := soundMor_comp .true (.bang wfΓ) soundMor_true (soundMor_bang Γ)
  extEq := fun hEq => by simp [isExtEq] at hEq
  soundAt := by
    intro _ γ₁ _ eγ _ hx
    rcases (perOps_sound Γ).dom_sound hx with ⟨hdom, hDomSem⟩
    let compBodyLhs := compExpr p (.eval .nat E) (compileRawMor true p) (acNatEvalExpr E)
    let rawBodyLhs := RawMor.comp (rawProd (.exp E .nat) .nat) E (rawProd Γ .nat) p (.eval .nat E)
    have hEqBody : compileRawMor true rawBodyLhs = compBodyLhs := compileRawMor_rawSecBodyLhs E Γ p
    let mkSelfLhs : Expr := .clam (.lam (.app compBodyLhs (.tuple4 (.var 1) (.var 0) .unit .unit)))
    let mkSelfRhs : Expr := .clam (.lam (.app (.clam (.var 0)) (.tuple4 (.var 1) (.var 0) .unit .unit)))
    let vfS : Expr := .lam (.fst (.app (.snd (.app (compileRawProof true hSurj)
      (.tuple4 (.var 2) (.var 0) .unit .unit))) .unit))
    let efSec : Expr := .lam (.snd (.app (.snd (.app (compileRawProof true hSurj)
      (.tuple4 (.var 4) (.var 0) .unit .unit))) .unit))
    let esSec : Expr := .tuple3 (.app mkSelfLhs (.var 0)) (.app mkSelfRhs (.var 3)) efSec
    let bwdBody : Expr := .letE vfS
      (.letE (.tuple3 (.var 0) (.var 0) (.var 0))
        (.letE esSec (.pair (.tuple4 (.var 1) (.var 4) (.var 0) (.var 0)) (.var 4))))
    let env0 : List Val := [self Γ γ₁, eγ]
    simp only [semMor_comp, semMor_im, semMor_bang, semMor_true, compileRawProof]
    refine ⟨.pair (.clos .unit env0) (.clos bwdBody env0), ?_, ?_⟩
    · exact EvalClosedApp.of_clam
        (Eval.letE (Eval.app_closed hdom (Eval.var rfl))
          (Eval.pair (Eval.lam .unit env0) (Eval.lam bwdBody env0)))
    · rw [semOb_omega]
      refine ⟨.clos .unit env0, .clos bwdBody env0, rfl, ?_, ?_⟩
      · intro w _
        exact ⟨.unit, ⟨.unit, env0, rfl, Eval.unit _⟩, trivial⟩
      · intro a _
        let envBwd := a :: env0
        let vfSVal : Val := .clos (.fst (.app (.snd (.app (compileRawProof true hSurj)
          (.tuple4 (.var 2) (.var 0) .unit .unit))) .unit)) envBwd
        let vsVal : Val := .tuple3 vfSVal vfSVal vfSVal
        let envEf := vsVal :: vfSVal :: envBwd
        let efSecVal : Val := .clos (.snd (.app (.snd (.app (compileRawProof true hSurj)
          (.tuple4 (.var 4) (.var 0) .unit .unit))) .unit)) envEf
        have hWit : ∀ n : Nat, ∃ (x : RawEl E) (vx ef : Val),
            semOb E x x vx ∧
            semOb (rawProd Γ .nat) (semMor p E (rawProd Γ .nat) x) (γ₁, n, .unit) ef ∧
            AppEval vfSVal (.nat n) vx ∧
            AppEval efSecVal (.nat n) ef := by
          intro n
          have hgn : semOb (rawProd Γ .nat) (γ₁, n, .unit) (γ₁, n, .unit) (.tuple4 (self Γ γ₁) (.nat n) .unit .unit) := by
            rw [semOb_fib]
            refine ⟨self Γ γ₁, .nat n, rfl, hDomSem, ?_, by simp, by simp⟩
            rw [semOb_nat]; exact ⟨rfl, rfl⟩
          rcases ihSurj.soundAt true (γ₁, n, .unit) (γ₁, n, .unit)
              (.tuple4 (self Γ γ₁) (.nat n) .unit .unit) (fun _ => rfl) hgn with ⟨eH, heH, hsemH⟩
          simp only [semMor_comp, semMor_bang, semMor_true] at hsemH
          rw [semOb_omega] at hsemH
          rcases hsemH with ⟨fwdH, bwdH, rfl, _, hbwdH⟩
          rcases hbwdH .unit trivial with ⟨wH, hwHApp, hwHSem⟩
          rw [semMor_im] at hwHSem
          rcases hwHSem with ⟨x, vx, ef, rfl, hvx, hef⟩
          refine ⟨x, vx, ef, hvx, hef, ?_, ?_⟩
          · refine ⟨_, envBwd, rfl, ?_⟩
            exact Eval.fst (Eval.app (Eval.snd (Eval.app_closed heH
              (Eval.tuple4 (Eval.var (idx := 2) rfl) (Eval.var (idx := 0) rfl) (Eval.unit _) (Eval.unit _))))
              (Eval.unit _) hwHApp)
          · refine ⟨_, envEf, rfl, ?_⟩
            exact Eval.snd (Eval.app (Eval.snd (Eval.app_closed heH
              (Eval.tuple4 (Eval.var (idx := 4) rfl) (Eval.var (idx := 0) rfl) (Eval.unit _) (Eval.unit _))))
              (Eval.unit _) hwHApp)
        let fn_x : Nat → RawEl E := fun n => Classical.choose (hWit n)
        let fn_vx : Nat → Val := fun n => Classical.choose (Classical.choose_spec (hWit n))
        let fn_ef : Nat → Val := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hWit n)))
        have hWitSpec : ∀ n : Nat,
            semOb E (fn_x n) (fn_x n) (fn_vx n) ∧
            semOb (rawProd Γ .nat) (semMor p E (rawProd Γ .nat) (fn_x n)) (γ₁, n, .unit) (fn_ef n) ∧
            AppEval vfSVal (.nat n) (fn_vx n) ∧
            AppEval efSecVal (.nat n) (fn_ef n) := fun n =>
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hWit n)))
        have hvsSem : semOb (.exp E .nat) (fn_x, vfSVal) (fn_x, vfSVal) vsVal := by
          rw [semOb_exp]
          refine ⟨vfSVal, rfl, ?_, ?_, ?_⟩ <;>
          · intro a₁ a₂ ea ha
            rw [semOb_nat] at ha
            rcases ha with ⟨rfl, rfl⟩
            exact ⟨fn_vx a₁, (hWitSpec a₁).2.2.1, (hWitSpec a₁).1⟩
        let es_sec : Val := .tuple3
          (currySelfVal .nat rawBodyLhs vsVal)
          (currySelfVal .nat (.id (rawProd Γ .nat)) (self Γ γ₁))
          efSecVal
        let sEl : RawEl (rawSecOb E Γ p) := ((fn_x, vfSVal), γ₁, es_sec)
        have hLhsEval : Eval (.app mkSelfLhs (.var 0)) envEf (currySelfVal .nat rawBodyLhs vsVal) := by
          have heqSelf : mkSelfLhs = mkCurrySelf .nat rawBodyLhs := by
            dsimp only [mkSelfLhs, mkCurrySelf, isDiscrete]
            rw [hEqBody]
          rw [heqSelf]
          exact Eval.app (eval_mkCurrySelf .nat rawBodyLhs envEf) (Eval.var rfl) (appEval_mkCurrySelf .nat rawBodyLhs vsVal)
        have hRhsEval : Eval (.app mkSelfRhs (.var 3)) envEf (currySelfVal .nat (.id (rawProd Γ .nat)) (self Γ γ₁)) := by
          change Eval (.app (mkCurrySelf .nat (.id (rawProd Γ .nat))) (.var 3)) envEf _
          exact Eval.app (eval_mkCurrySelf .nat (.id (rawProd Γ .nat)) envEf)
            (Eval.var (idx := 3) rfl) (appEval_mkCurrySelf .nat (.id (rawProd Γ .nat)) (self Γ γ₁))
        have hesSecEval : Eval esSec envEf es_sec :=
          Eval.tuple3 hLhsEval hRhsEval (Eval.lam _ envEf)
        have hbwdEval : Eval bwdBody envBwd (.pair (.tuple4 vsVal (self Γ γ₁) es_sec es_sec) (self Γ γ₁)) :=
          Eval.letE (Eval.lam _ envBwd)
            (Eval.letE (Eval.tuple3 (Eval.var rfl) (Eval.var rfl) (Eval.var rfl))
              (Eval.letE hesSecEval
                (Eval.pair (Eval.tuple4 (Eval.var (idx := 1) rfl) (Eval.var (idx := 4) rfl)
                  (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                  (Eval.var (idx := 4) rfl))))
        have hBodyLhsSound : SoundMorFull (rawProd (.exp E .nat) .nat) (rawProd Γ .nat) rawBodyLhs :=
          soundMor_comp wfP (.eval .nat wfE) ihP (soundMor_eval .nat E)
        have hesSecSem : semOb (.exp (rawProd Γ .nat) .nat)
            (semMor (rawSecLhs E Γ p) (.exp E .nat) (.exp (rawProd Γ .nat) .nat) (fn_x, vfSVal))
            (semMor (rawSecRhs Γ) Γ (.exp (rawProd Γ .nat) .nat) γ₁)
            es_sec := by
          simp only [rawSecLhs, rawSecRhs, semMor_curry]
          change semOb (.exp (rawProd Γ .nat) .nat)
            (fun a => semMor rawBodyLhs (rawProd (.exp E .nat) .nat) (rawProd Γ .nat) ((fn_x, vfSVal), a, .unit),
              currySelfVal .nat rawBodyLhs (self (.exp E .nat) (fn_x, vfSVal)))
            (fun a => semMor (.id (rawProd Γ .nat)) (rawProd Γ .nat) (rawProd Γ .nat) (γ₁, a, .unit),
              currySelfVal .nat (.id (rawProd Γ .nat)) (self Γ γ₁))
            es_sec
          rw [semOb_exp]
          refine ⟨efSecVal, rfl, ?_, ?_, ?_⟩
          · intro a₁ a₂ ea ha
            exact appEval_currySelfVal hBodyLhsSound hvsSem ha
          · intro a₁ a₂ ea ha
            exact appEval_currySelfVal (soundMor_id (rawProd Γ .nat)) hDomSem ha
          · intro a₁ a₂ ea ha
            rw [semOb_nat] at ha
            rcases ha with ⟨rfl, rfl⟩
            refine ⟨fn_ef a₁, (hWitSpec a₁).2.2.2, ?_⟩
            dsimp only [rawBodyLhs]
            rw [semMor_comp, semMor_eval (X := .nat) (Y := E), semMor_id]
            exact (hWitSpec a₁).2.1
        have hsElSem : semOb (rawSecOb E Γ p) sEl sEl (.tuple4 vsVal (self Γ γ₁) es_sec es_sec) := by
          rw [semOb_fib]
          exact ⟨vsVal, self Γ γ₁, rfl, hvsSem, hDomSem, hesSecSem, hesSecSem⟩
        refine ⟨.pair (.tuple4 vsVal (self Γ γ₁) es_sec es_sec) (self Γ γ₁), ⟨bwdBody, env0, rfl, hbwdEval⟩, ?_⟩
        have hProj : semMor (rawSecProj E Γ p) (rawSecOb E Γ p) Γ sEl = γ₁ := by
          dsimp only [rawSecProj, rawSecOb, sEl]
          exact semMor_pi2 (E.exp .nat) Γ ((rawProd Γ .nat).exp .nat) (rawSecLhs E Γ p) (rawSecRhs Γ)
            (X := E.exp .nat) (Y := Γ) (fn_x, vfSVal) γ₁ es_sec
        exact ⟨sEl, .tuple4 vsVal (self Γ γ₁) es_sec es_sec, self Γ γ₁, rfl, hsElSem, hProj ▸ hDomSem⟩

theorem soundProof_imDescParamBeta {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof}
    (wfP : WfOb P) (wfZ : WfOb Z)
    (wfM : WfMor p E B) (wfF : WfMor f (rawProd P E) Z)
    (wfResp : WfProof hResp (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))))
    (ihP : SoundMorFull E B p)
    (ihF : SoundMorFull (rawProd P E) Z f)
    (ihResp : SoundProofFull (rawProd P (.fib E E B p p)) Z
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
      (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p)))
      hResp) :
    SoundProofFull (rawProd P E) Z
      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z
        (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
      f
      (.imDescParamBeta P E B Z p f hResp) where
  soundF :=
    let wfE := (wfOb_of_wfMor wfM).1
    let wfB := (wfOb_of_wfMor wfM).2
    let wfIm := WfMor.im wfM
    let wfI := WfOb.fib wfB .top .omega wfIm .true
    let wfImLift := WfMor.fib wfIm .true wfM (.bang wfE) (.imIntro wfM)
    let wfU1 := WfMor.comp (.id wfP) (.pi1 (.bang wfP) (.bang wfE))
    let wfV1 := WfMor.comp wfImLift (.pi2 (.bang wfP) (.bang wfE))
    let wfImMap : WfMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) :=
      WfMor.fib (.bang wfP) (.bang wfI) wfU1 wfV1 (.term (.comp (.bang wfP) wfU1) (.comp (.bang wfI) wfV1))
    let ihImLift : SoundMorFull E (rawImComp E B p) (rawImLift E B p) :=
      soundMor_fib .omega ihP (soundMor_bang E) (soundProof_imIntro wfM ihP)
    let ihU1 := soundMor_comp (.id wfP) (.pi1 (.bang wfP) (.bang wfE)) (soundMor_id P) (soundMor_pi1 _ _ _ _ _)
    let ihV1 := soundMor_comp wfImLift (.pi2 (.bang wfP) (.bang wfE)) ihImLift (soundMor_pi2 _ _ _ _ _)
    let ihImMap : SoundMorFull (rawProd P E) (rawProd P (rawImComp E B p)) (rawImParamMap P E B p) :=
      soundMor_fib .top ihU1 ihV1 (soundProof_term (soundMor_comp (.bang wfP) wfU1 (soundMor_bang P) ihU1)
        (soundMor_comp (.bang wfI) wfV1 (soundMor_bang _) ihV1))
    soundMor_comp (.imDescParam wfP wfZ wfM wfF wfResp) wfImMap (soundMor_imDescParam ihResp ihF) ihImMap
  soundG := ihF
  extEq := by
    intro hExt ⟨xP, e₀, ut⟩ ex hx
    have hDisc : isDiscrete Z = true := hExt
    rw [semOb_fib] at hx
    rcases hx with ⟨eP, eE, rfl, hxP, heE, hut, _⟩
    simp only [semMor_bang, semOb_top] at hut
    subst hut
    rcases (perOps_sound P).dom_sound hxP with ⟨_, hselfP⟩
    rcases (perOps_sound E).dom_sound heE with ⟨_, hselfE⟩
    rcases ihP true e₀ e₀ (self E e₀) (fun _ => rfl) hselfE with ⟨ep₁, hep₁Eval, hep₁Sem⟩
    let cp := compileRawProof true (.imIntro E B p)
    have hcp : cp = .clam (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true p) (.var 1))))) := by
      simp only [cp, compileRawProof, Bool.true_or, ↓reduceIte]
    let fwd₀ := Val.clos (.app (.fst (.app cp (.var 1))) (.var 0)) [self E e₀]
    let bwd₀ := Val.clos (.app (.snd (.app cp (.var 1))) (.var 0)) [self E e₀]
    let es₀ := Val.pair fwd₀ bwd₀
    have hes₀Eval : EvalClosedApp (wrapFibWitness .omega cp) (self E e₀) es₀ := by
      dsimp only [wrapFibWitness, lazyOmegaOf]
      exact EvalClosedApp.of_clam (Eval.pair (Eval.lam _ [self E e₀]) (Eval.lam _ [self E e₀]))
    rcases sound_wrapFibWitness .omega (soundProof_imIntro wfM ihP) hselfE with ⟨es₀', hes₀'Eval, hes₀'Sem⟩
    have hesEq := EvalClosedApp.det hes₀'Eval hes₀Eval
    subst hesEq
    simp only [semMor_comp, semMor_bang, semMor_true] at hes₀'Sem
    have hSndIntro : SndAppEval es₀ .unit (.pair (self E e₀) ep₁) := by
      refine ⟨fwd₀, bwd₀, rfl, _, [self E e₀], rfl, ?_⟩
      have hcpEval : AppEval (Val.clos (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true p) (.var 1))))) [])
          (self E e₀)
          (.pair (.clos .unit [self E e₀]) (.clos (.pair (.var 1) (.app (compileRawMor true p) (.var 1))) [self E e₀])) := by
        exact ⟨_, [], rfl, Eval.pair (Eval.lam _ _) (Eval.lam _ _)⟩
      have hcpApp : Eval (.app cp (.var 1)) [.unit, self E e₀]
          (.pair (.clos .unit [self E e₀]) (.clos (.pair (.var 1) (.app (compileRawMor true p) (.var 1))) [self E e₀])) := by
        rw [hcp]
        exact Eval.app (Eval.clam _ _) (Eval.var (idx := 1) rfl) hcpEval
      refine Eval.app (Eval.snd hcpApp) (Eval.var rfl) ⟨_, [self E e₀], rfl, ?_⟩
      exact Eval.pair (Eval.var (idx := 1) rfl) (Eval.app_closed hep₁Eval (Eval.var (idx := 1) rfl))
    have hExWit : ∃ eWit : RawEl E, ∃ ve eb, SndAppEval es₀ .unit (.pair ve eb) ∧
        semOb E eWit eWit ve ∧ semOb B (semMor p E B eWit) (semMor p E B e₀) eb := by
      rw [semOb_omega] at hes₀'Sem
      rcases hes₀'Sem with ⟨fwd, bwd, hesEq', _, hbwd⟩
      rcases hbwd .unit trivial with ⟨w, hwApp, hwSem⟩
      have hwSnd : SndAppEval es₀ .unit w := by
        rcases hwApp with ⟨b', env', rfl, hev'⟩
        exact ⟨fwd, .clos b' env', hesEq', b', env', rfl, hev'⟩
      rw [semMor_im] at hwSem
      rcases hwSem with ⟨eWit, ve, eb, rfl, hve, heb⟩
      exact ⟨eWit, ve, eb, hwSnd, hve, heb⟩
    let eWit := Classical.epsilon (fun eWit : RawEl E =>
      ∃ ve eb, SndAppEval es₀ .unit (.pair ve eb) ∧
        semOb E eWit eWit ve ∧ semOb B (semMor p E B eWit) (semMor p E B e₀) eb)
    have heWitSpec : ∃ ve eb, SndAppEval es₀ .unit (.pair ve eb) ∧
        semOb E eWit eWit ve ∧ semOb B (semMor p E B eWit) (semMor p E B e₀) eb := Classical.epsilon_spec hExWit
    rcases heWitSpec with ⟨veWit, ebWit, hsndWit, hveWit, hebWit⟩
    have hPairEq := SndAppEval.det hsndWit hSndIntro
    injection hPairEq with hVeEq hEbEq
    rw [hVeEq] at hveWit
    rw [hEbEq] at hebWit
    have hesIntroEq : evalClosedAppChoice (wrapFibWitness .omega (compileRawProof true (.imIntro E B p))) (self E e₀) = es₀ :=
      evalClosedAppChoice_eq hes₀Eval
    have hLhsEq : semMor (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z
          (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
        (rawProd P E) Z (xP, e₀, .unit) = semMor f (rawProd P E) Z (xP, eWit, .unit) := by
      simp only [semMor_comp, rawImParamMap, rawImLift, rawImComp, semMor_fib, semMor_id, semMor_pi1, semMor_pi2, semMor_bang]
      rw [hesIntroEq]
      simp only [wrapFibWitness]
      rw [evalClosedAppChoice_eq (EvalClosedApp.of_clam (Eval.unit _) : EvalClosedApp (.clam .unit) _ .unit)]
      exact semMor_imDescParam P E B Z p f hResp (.im E B p) (.bang P) (.bang (rawImComp E B p))
        xP (semMor p E B e₀) es₀ .unit
    rw [hLhsEq]
    let k : RawEl (.fib E E B p p) := (eWit, e₀, ep₁)
    let ek : Val := .tuple4 (self E e₀) (self E e₀) ep₁ ep₁
    have hkSem : semOb (.fib E E B p p) k k ek := by
      rw [semOb_fib]; exact ⟨self E e₀, self E e₀, rfl, hveWit, hselfE, hebWit, hebWit⟩
    have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP, k, .unit) (xP, k, .unit)
        (.tuple4 (self P xP) ek .unit .unit) := by
      rw [semOb_fib]; exact ⟨self P xP, ek, rfl, hselfP, hkSem, by simp, by simp⟩
    rcases ihResp.soundAt true (xP, k, .unit) (xP, k, .unit) (.tuple4 (self P xP) ek .unit .unit)
        (fun _ => rfl) hProdKSem with ⟨_, _, hSemZ⟩
    rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
        semMor_id, semMor_pi1, semMor_pi2] at hSemZ
    exact eq_of_isDiscrete hDisc hSemZ
  soundAt := by
    intro diag ⟨xP₁, e₁, ut₁⟩ ⟨xP₂, e₂, ut₂⟩ e hdiag hx
    rw [semOb_fib] at hx
    rcases hx with ⟨eP, eE, rfl, hxP, heE, hut₁, hut₂⟩
    simp only [semMor_bang, semOb_top] at hut₁ hut₂
    subst hut₁ hut₂
    rcases (perOps_sound P).dom_sound hxP with ⟨hdomP, hselfP₁⟩
    rcases (perOps_sound P).cod_sound hxP with ⟨hcodP, hselfP₂⟩
    rcases (perOps_sound E).dom_sound heE with ⟨hdomE, hselfE₁⟩
    rcases (perOps_sound E).cod_sound heE with ⟨hcodE, hselfE₂⟩
    rcases ihP true e₁ e₁ (self E e₁) (fun _ => rfl) hselfE₁ with ⟨ep₁, hep₁Eval, hep₁Sem⟩
    let cp := compileRawProof true (.imIntro E B p)
    have hcp : cp = .clam (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true p) (.var 1))))) := by
      simp only [cp, compileRawProof, Bool.true_or, ↓reduceIte]
    let fwd₀ := Val.clos (.app (.fst (.app cp (.var 1))) (.var 0)) [self E e₁]
    let bwd₀ := Val.clos (.app (.snd (.app cp (.var 1))) (.var 0)) [self E e₁]
    let es₀ := Val.pair fwd₀ bwd₀
    have hes₀Eval : EvalClosedApp (wrapFibWitness .omega cp) (self E e₁) es₀ := by
      dsimp only [wrapFibWitness, lazyOmegaOf]
      exact EvalClosedApp.of_clam (Eval.pair (Eval.lam _ [self E e₁]) (Eval.lam _ [self E e₁]))
    rcases sound_wrapFibWitness .omega (soundProof_imIntro wfM ihP) hselfE₁ with ⟨es₀', hes₀'Eval, hes₀'Sem⟩
    have hesEq := EvalClosedApp.det hes₀'Eval hes₀Eval
    subst hesEq
    simp only [semMor_comp, semMor_bang, semMor_true] at hes₀'Sem
    have hSndIntro : SndAppEval es₀ .unit (.pair (self E e₁) ep₁) := by
      refine ⟨fwd₀, bwd₀, rfl, _, [self E e₁], rfl, ?_⟩
      have hcpEval : AppEval (Val.clos (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true p) (.var 1))))) [])
          (self E e₁)
          (.pair (.clos .unit [self E e₁]) (.clos (.pair (.var 1) (.app (compileRawMor true p) (.var 1))) [self E e₁])) := by
        exact ⟨_, [], rfl, Eval.pair (Eval.lam _ _) (Eval.lam _ _)⟩
      have hcpApp : Eval (.app cp (.var 1)) [.unit, self E e₁]
          (.pair (.clos .unit [self E e₁]) (.clos (.pair (.var 1) (.app (compileRawMor true p) (.var 1))) [self E e₁])) := by
        rw [hcp]
        exact Eval.app (Eval.clam _ _) (Eval.var (idx := 1) rfl) hcpEval
      refine Eval.app (Eval.snd hcpApp) (Eval.var rfl) ⟨_, [self E e₁], rfl, ?_⟩
      exact Eval.pair (Eval.var (idx := 1) rfl) (Eval.app_closed hep₁Eval (Eval.var (idx := 1) rfl))
    have hExWit : ∃ eWit : RawEl E, ∃ ve eb, SndAppEval es₀ .unit (.pair ve eb) ∧
        semOb E eWit eWit ve ∧ semOb B (semMor p E B eWit) (semMor p E B e₁) eb := by
      rw [semOb_omega] at hes₀'Sem
      rcases hes₀'Sem with ⟨fwd, bwd, hesEq', _, hbwd⟩
      rcases hbwd .unit trivial with ⟨w, hwApp, hwSem⟩
      have hwSnd : SndAppEval es₀ .unit w := by
        rcases hwApp with ⟨b', env', rfl, hev'⟩
        exact ⟨fwd, .clos b' env', hesEq', b', env', rfl, hev'⟩
      rw [semMor_im] at hwSem
      rcases hwSem with ⟨eWit, ve, eb, rfl, hve, heb⟩
      exact ⟨eWit, ve, eb, hwSnd, hve, heb⟩
    let e₁Wit := Classical.epsilon (fun eWit : RawEl E =>
      ∃ ve eb, SndAppEval es₀ .unit (.pair ve eb) ∧
        semOb E eWit eWit ve ∧ semOb B (semMor p E B eWit) (semMor p E B e₁) eb)
    have he₁WitSpec : ∃ ve eb, SndAppEval es₀ .unit (.pair ve eb) ∧
        semOb E e₁Wit e₁Wit ve ∧ semOb B (semMor p E B e₁Wit) (semMor p E B e₁) eb := Classical.epsilon_spec hExWit
    rcases he₁WitSpec with ⟨veWit, ebWit, hsndWit, hveWit, hebWit⟩
    have hPairEq := SndAppEval.det hsndWit hSndIntro
    injection hPairEq with hVeEq hEbEq
    rw [hVeEq] at hveWit
    rw [hEbEq] at hebWit
    have hesIntroEq : evalClosedAppChoice (wrapFibWitness .omega (compileRawProof true (.imIntro E B p))) (self E e₁) = es₀ :=
      evalClosedAppChoice_eq hes₀Eval
    have hLhsEq : semMor (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z
          (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
        (rawProd P E) Z (xP₁, e₁, .unit) = semMor f (rawProd P E) Z (xP₁, e₁Wit, .unit) := by
      simp only [semMor_comp, rawImParamMap, rawImLift, rawImComp, semMor_fib, semMor_id, semMor_pi1, semMor_pi2, semMor_bang]
      rw [hesIntroEq]
      simp only [wrapFibWitness]
      rw [evalClosedAppChoice_eq (EvalClosedApp.of_clam (Eval.unit _) : EvalClosedApp (.clam .unit) _ .unit)]
      exact semMor_imDescParam P E B Z p f hResp (.im E B p) (.bang P) (.bang (rawImComp E B p))
        xP₁ (semMor p E B e₁) es₀ .unit
    rw [hLhsEq]
    cases Z with
    | top =>
      simp only [compileRawProof]
      cases (semMor f (rawProd P E) .top (xP₁, e₁Wit, .unit))
      cases (semMor f (rawProd P E) .top (xP₂, e₂, .unit))
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    | nat =>
      simp only [compileRawProof]
      let k : RawEl (.fib E E B p p) := (e₁Wit, e₁, ep₁)
      let ek : Val := .tuple4 (self E e₁) (self E e₁) ep₁ ep₁
      have hkSem : semOb (.fib E E B p p) k k ek := by
        rw [semOb_fib]; exact ⟨self E e₁, self E e₁, rfl, hveWit, hselfE₁, hebWit, hebWit⟩
      have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₁, k, .unit)
          (.tuple4 (self P xP₁) ek .unit .unit) := by
        rw [semOb_fib]; exact ⟨self P xP₁, ek, rfl, hselfP₁, hkSem, by simp, by simp⟩
      rcases ihResp.soundAt true (xP₁, k, .unit) (xP₁, k, .unit) (.tuple4 (self P xP₁) ek .unit .unit)
          (fun _ => rfl) hProdKSem with ⟨_, _, hNatSem⟩
      rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
          semMor_id, semMor_pi1, semMor_pi2] at hNatSem
      rw [semOb_nat] at hNatSem
      have hEqStar : semMor f (rawProd P E) .nat (xP₁, e₁Wit, .unit) =
          semMor f (rawProd P E) .nat (xP₁, e₁, .unit) := hNatSem.1
      rcases ihF diag (xP₁, e₁, .unit) (xP₂, e₂, .unit) (.tuple4 eP eE .unit .unit)
          (by intro hd; have hxy := hdiag hd; cases hxy; rfl)
          (by rw [semOb_fib]; exact ⟨eP, eE, rfl, hxP, heE, by simp, by simp⟩) with ⟨e', he', hSemF⟩
      rw [semOb_nat] at hSemF
      refine ⟨e', he', ?_⟩
      rw [semOb_nat, hEqStar]
      exact hSemF
    | omega =>
      simp only [compileRawProof]
      cases diag with
      | true =>
        have hxy := hdiag rfl
        have hEqP : xP₁ = xP₂ := by cases hxy; rfl
        have hEqE : e₁ = e₂ := by cases hxy; rfl
        subst hEqP hEqE
        let k : RawEl (.fib E E B p p) := (e₁Wit, e₁, ep₁)
        let ek : Val := .tuple4 (self E e₁) eE ep₁ ep₁
        have hkSem : semOb (.fib E E B p p) k k ek := by
          rw [semOb_fib]; exact ⟨self E e₁, eE, rfl, hveWit, heE, hebWit, hebWit⟩
        have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₁, k, .unit)
            (.tuple4 eP ek .unit .unit) := by
          rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
        rcases ihResp.soundAt true (xP₁, k, .unit) (xP₁, k, .unit) (.tuple4 eP ek .unit .unit)
            (fun _ => rfl) hProdKSem with ⟨eOm, heOm, hSemOm⟩
        rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
            semMor_id, semMor_pi1, semMor_pi2] at hSemOm
        rw [semOb_omega] at hSemOm
        rcases hSemOm with ⟨fwdOm, bwdOm, rfl, hfwdOm, hbwdOm⟩
        let hBetaT : Expr :=
          .letE (.app (perOps E).dom (.snd4 (.var 1)))
          (.letE (.app (compileRawMor true p) (.var 0))
            (.app (compileRawProof true hResp)
              (.tuple4 (.fst4 (.var 3))
                (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
                .unit .unit)))
        let env0 := [Val.tuple4 eP eE .unit .unit]
        let bFwd := Expr.app (.fst hBetaT) (.var 0)
        let bBwd := Expr.app (.snd hBetaT) (.var 0)
        refine ⟨.pair (.clos bFwd env0) (.clos bBwd env0), ?_, ?_⟩
        · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam bFwd env0) (Eval.lam bBwd env0))
        · rw [semOb_omega]
          refine ⟨.clos bFwd env0, .clos bBwd env0, rfl, ?_, ?_⟩
          · intro a ha
            rcases hfwdOm a ha with ⟨b, hab, hb⟩
            refine ⟨b, ⟨bFwd, env0, rfl, ?_⟩, hb⟩
            exact Eval.app (Eval.fst
              (Eval.letE (Eval.app_closed hdomE (Eval.snd4 (Eval.var (idx := 1) rfl)))
              (Eval.letE (Eval.app_closed hep₁Eval (Eval.var rfl))
                (Eval.app_closed heOm
                  (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 3) rfl))
                    (Eval.tuple4 (Eval.var (idx := 1) rfl) (Eval.snd4 (Eval.var (idx := 3) rfl))
                      (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                    (Eval.unit _) (Eval.unit _))))))
              (Eval.var rfl) hab
          · intro b hb
            rcases hbwdOm b hb with ⟨a, hba, ha⟩
            refine ⟨a, ⟨bBwd, env0, rfl, ?_⟩, ha⟩
            exact Eval.app (Eval.snd
              (Eval.letE (Eval.app_closed hdomE (Eval.snd4 (Eval.var (idx := 1) rfl)))
              (Eval.letE (Eval.app_closed hep₁Eval (Eval.var rfl))
                (Eval.app_closed heOm
                  (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 3) rfl))
                    (Eval.tuple4 (Eval.var (idx := 1) rfl) (Eval.snd4 (Eval.var (idx := 3) rfl))
                      (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                    (Eval.unit _) (Eval.unit _))))))
              (Eval.var rfl) hba
      | false =>
        rcases ihP false e₁ e₂ eE (fun h => Bool.noConfusion h) heE with ⟨ep₁₂, hep₁₂Eval, hep₁₂Sem⟩
        rcases (perOps_sound B).trans_sound hebWit hep₁₂Sem with ⟨eb, hebEval, hebSem⟩
        let k : RawEl (.fib E E B p p) := (e₁Wit, e₂, eb)
        let ek : Val := .tuple4 (self E e₁) (self E e₂) eb eb
        have hkSem : semOb (.fib E E B p p) k k ek := by
          rw [semOb_fib]; exact ⟨self E e₁, self E e₂, rfl, hveWit, hselfE₂, hebSem, hebSem⟩
        have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₂, k, .unit)
            (.tuple4 eP ek .unit .unit) := by
          rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
        rcases ihResp.soundAt false (xP₁, k, .unit) (xP₂, k, .unit) (.tuple4 eP ek .unit .unit)
            (fun h => Bool.noConfusion h) hProdKSem with ⟨eOm, heOm, hSemOm⟩
        rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
            semMor_id, semMor_id, semMor_pi1, semMor_pi2] at hSemOm
        rw [semOb_omega] at hSemOm
        rcases hSemOm with ⟨fwdOm, bwdOm, rfl, hfwdOm, hbwdOm⟩
        let ob := perOps B
        let oe := perOps E
        let hBetaF : Expr :=
          .letE (.app oe.dom (.snd4 (.var 1)))
          (.letE (.app2 ob.trans (.app (compileRawMor true p) (.var 0)) (.app (compileRawMor false p) (.snd4 (.var 2))))
            (.app (compileRawProof false hResp)
              (.tuple4 (.fst4 (.var 3))
                (.tuple4 (.var 1) (.app oe.cod (.snd4 (.var 3))) (.var 0) (.var 0))
                .unit .unit)))
        let env0 := [Val.tuple4 eP eE .unit .unit]
        let bFwd := Expr.app (.fst hBetaF) (.var 0)
        let bBwd := Expr.app (.snd hBetaF) (.var 0)
        refine ⟨.pair (.clos bFwd env0) (.clos bBwd env0), ?_, ?_⟩
        · exact EvalClosedApp.of_clam (Eval.pair (Eval.lam bFwd env0) (Eval.lam bBwd env0))
        · rw [semOb_omega]
          refine ⟨.clos bFwd env0, .clos bBwd env0, rfl, ?_, ?_⟩
          · intro a ha
            rcases hfwdOm a ha with ⟨b, hab, hb⟩
            refine ⟨b, ⟨bFwd, env0, rfl, ?_⟩, hb⟩
            exact Eval.app (Eval.fst
              (Eval.letE (Eval.app_closed hdomE (Eval.snd4 (Eval.var (idx := 1) rfl)))
              (Eval.letE (Eval.app2_closed hebEval (Eval.app_closed hep₁Eval (Eval.var rfl))
                (Eval.app_closed hep₁₂Eval (Eval.snd4 (Eval.var (idx := 2) rfl))))
                (Eval.app_closed heOm
                  (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 3) rfl))
                    (Eval.tuple4 (Eval.var (idx := 1) rfl)
                      (Eval.app_closed hcodE (Eval.snd4 (Eval.var (idx := 3) rfl)))
                      (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                    (Eval.unit _) (Eval.unit _))))))
              (Eval.var rfl) hab
          · intro b hb
            rcases hbwdOm b hb with ⟨a, hba, ha⟩
            refine ⟨a, ⟨bBwd, env0, rfl, ?_⟩, ha⟩
            exact Eval.app (Eval.snd
              (Eval.letE (Eval.app_closed hdomE (Eval.snd4 (Eval.var (idx := 1) rfl)))
              (Eval.letE (Eval.app2_closed hebEval (Eval.app_closed hep₁Eval (Eval.var rfl))
                (Eval.app_closed hep₁₂Eval (Eval.snd4 (Eval.var (idx := 2) rfl))))
                (Eval.app_closed heOm
                  (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 3) rfl))
                    (Eval.tuple4 (Eval.var (idx := 1) rfl)
                      (Eval.app_closed hcodE (Eval.snd4 (Eval.var (idx := 3) rfl)))
                      (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                    (Eval.unit _) (Eval.unit _))))))
              (Eval.var rfl) hba
    | fib _ _ _ _ _ | exp _ _ =>
      simp only [compileRawProof]
      cases diag with
      | true =>
        have hxy := hdiag rfl
        have hEqP : xP₁ = xP₂ := by cases hxy; rfl
        have hEqE : e₁ = e₂ := by cases hxy; rfl
        subst hEqP hEqE
        have hFSem : semOb (rawProd P E) (xP₁, e₁Wit, .unit) (xP₁, e₁Wit, .unit) (.tuple4 eP (self E e₁) .unit .unit) := by
          rw [semOb_fib]; exact ⟨eP, self E e₁, rfl, hxP, hveWit, by simp, by simp⟩
        have hGSem : semOb (rawProd P E) (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 eP eE .unit .unit) := by
          rw [semOb_fib]; exact ⟨eP, eE, rfl, hxP, heE, by simp, by simp⟩
        rcases ihF true (xP₁, e₁Wit, .unit) (xP₁, e₁Wit, .unit) (.tuple4 eP (self E e₁) .unit .unit)
            (fun _ => rfl) hFSem with ⟨vF, hvF, hsemF⟩
        rcases ihF true (xP₁, e₁, .unit) (xP₁, e₁, .unit) (.tuple4 eP eE .unit .unit)
            (fun _ => rfl) hGSem with ⟨vG, hvG, hsemG⟩
        let k : RawEl (.fib E E B p p) := (e₁Wit, e₁, ep₁)
        let ek : Val := .tuple4 (self E e₁) eE ep₁ ep₁
        have hkSem : semOb (.fib E E B p p) k k ek := by
          rw [semOb_fib]; exact ⟨self E e₁, eE, rfl, hveWit, heE, hebWit, hebWit⟩
        have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₁, k, .unit)
            (.tuple4 eP ek .unit .unit) := by
          rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
        rcases ihResp.soundAt true (xP₁, k, .unit) (xP₁, k, .unit) (.tuple4 eP ek .unit .unit)
            (fun _ => rfl) hProdKSem with ⟨eZ, heZ, hsemZ⟩
        rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
            semMor_id, semMor_pi1, semMor_pi2] at hsemZ
        let oe := perOps E
        let hBetaT : Expr :=
          .letE (.app oe.dom (.snd4 (.var 1)))
          (.letE (.app (compileRawMor true p) (.var 0))
            (.app (compileRawProof true hResp)
              (.tuple4 (.fst4 (.var 3))
                (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
                .unit .unit)))
        let eIn := Val.tuple4 eP eE .unit .unit
        have hBetaPEval : AppEval (.clos hBetaT [eIn]) .unit eZ :=
          ⟨hBetaT, [eIn], rfl,
            Eval.letE (Eval.app_closed hdomE (Eval.snd4 (Eval.var (idx := 1) rfl)))
              (Eval.letE (Eval.app_closed hep₁Eval (Eval.var rfl))
                (Eval.app_closed heZ
                  (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 3) rfl))
                    (Eval.tuple4 (Eval.var (idx := 1) rfl) (Eval.snd4 (Eval.var (idx := 3) rfl))
                      (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                    (Eval.unit _) (Eval.unit _))))⟩
        rcases (perOps_sound _).lazyEq_sound hsemF hsemG ⟨eZ, hBetaPEval, hsemZ⟩ with ⟨e', he', hsem'⟩
        refine ⟨e', EvalClosedApp.of_clam (Eval.app3_closed he'
          (Eval.app_closed hvF (Eval.tuple4 (Eval.fst4 (Eval.var rfl))
            (Eval.app_closed hdomE (Eval.snd4 (Eval.var rfl))) (Eval.unit _) (Eval.unit _)))
          (Eval.app_closed hvG (Eval.var rfl))
          (Eval.lam hBetaT [eIn])), hsem'⟩
      | false =>
        have hFSem : semOb (rawProd P E) (xP₁, e₁Wit, .unit) (xP₁, e₁Wit, .unit)
            (.tuple4 (self P xP₁) (self E e₁) .unit .unit) := by
          rw [semOb_fib]; exact ⟨self P xP₁, self E e₁, rfl, hselfP₁, hveWit, by simp, by simp⟩
        have hGSem : semOb (rawProd P E) (xP₂, e₂, .unit) (xP₂, e₂, .unit)
            (.tuple4 (self P xP₂) (self E e₂) .unit .unit) := by
          rw [semOb_fib]; exact ⟨self P xP₂, self E e₂, rfl, hselfP₂, hselfE₂, by simp, by simp⟩
        rcases ihF true (xP₁, e₁Wit, .unit) (xP₁, e₁Wit, .unit)
            (.tuple4 (self P xP₁) (self E e₁) .unit .unit) (fun _ => rfl) hFSem with ⟨vF, hvF, hsemF⟩
        rcases ihF true (xP₂, e₂, .unit) (xP₂, e₂, .unit)
            (.tuple4 (self P xP₂) (self E e₂) .unit .unit) (fun _ => rfl) hGSem with ⟨vG, hvG, hsemG⟩
        rcases ihP false e₁ e₂ eE (fun h => Bool.noConfusion h) heE with ⟨ep₁₂, hep₁₂Eval, hep₁₂Sem⟩
        rcases (perOps_sound B).trans_sound hebWit hep₁₂Sem with ⟨eb, hebEval, hebSem⟩
        let k : RawEl (.fib E E B p p) := (e₁Wit, e₂, eb)
        let ek : Val := .tuple4 (self E e₁) (self E e₂) eb eb
        have hkSem : semOb (.fib E E B p p) k k ek := by
          rw [semOb_fib]; exact ⟨self E e₁, self E e₂, rfl, hveWit, hselfE₂, hebSem, hebSem⟩
        have hProdKSem : semOb (rawProd P (.fib E E B p p)) (xP₁, k, .unit) (xP₂, k, .unit)
            (.tuple4 eP ek .unit .unit) := by
          rw [semOb_fib]; exact ⟨eP, ek, rfl, hxP, hkSem, by simp, by simp⟩
        rcases ihResp.soundAt false (xP₁, k, .unit) (xP₂, k, .unit) (.tuple4 eP ek .unit .unit)
            (fun h => Bool.noConfusion h) hProdKSem with ⟨eZ, heZ, hsemZ⟩
        rw [semMor_comp, semMor_comp, semMor_rawProdMap_eq, semMor_rawProdMap_eq,
            semMor_id, semMor_id, semMor_pi1, semMor_pi2] at hsemZ
        let oe := perOps E
        let ob := perOps B
        let hBetaF : Expr :=
          .letE (.app oe.dom (.snd4 (.var 1)))
          (.letE (.app2 ob.trans (.app (compileRawMor true p) (.var 0)) (.app (compileRawMor false p) (.snd4 (.var 2))))
            (.app (compileRawProof false hResp)
              (.tuple4 (.fst4 (.var 3))
                (.tuple4 (.var 1) (.app oe.cod (.snd4 (.var 3))) (.var 0) (.var 0))
                .unit .unit)))
        let eIn := Val.tuple4 eP eE .unit .unit
        have hBetaPEval : AppEval (.clos hBetaF [eIn]) .unit eZ :=
          ⟨hBetaF, [eIn], rfl,
            Eval.letE (Eval.app_closed hdomE (Eval.snd4 (Eval.var (idx := 1) rfl)))
              (Eval.letE (Eval.app2_closed hebEval (Eval.app_closed hep₁Eval (Eval.var rfl))
                (Eval.app_closed hep₁₂Eval (Eval.snd4 (Eval.var (idx := 2) rfl))))
                (Eval.app_closed heZ
                  (Eval.tuple4 (Eval.fst4 (Eval.var (idx := 3) rfl))
                    (Eval.tuple4 (Eval.var (idx := 1) rfl)
                      (Eval.app_closed hcodE (Eval.snd4 (Eval.var (idx := 3) rfl)))
                      (Eval.var (idx := 0) rfl) (Eval.var (idx := 0) rfl))
                    (Eval.unit _) (Eval.unit _))))⟩
        rcases (perOps_sound _).lazyEq_sound hsemF hsemG ⟨eZ, hBetaPEval, hsemZ⟩ with ⟨e', he', hsem'⟩
        refine ⟨e', EvalClosedApp.of_clam (Eval.app3_closed he'
          (Eval.app_closed hvF (Eval.tuple4 (Eval.app_closed hdomP (Eval.fst4 (Eval.var rfl)))
            (Eval.app_closed hdomE (Eval.snd4 (Eval.var rfl))) (Eval.unit _) (Eval.unit _)))
          (Eval.app_closed hvG (Eval.tuple4 (Eval.app_closed hcodP (Eval.fst4 (Eval.var rfl)))
            (Eval.app_closed hcodE (Eval.snd4 (Eval.var rfl))) (Eval.unit _) (Eval.unit _)))
          (Eval.lam hBetaF [eIn])), hsem'⟩

-- ============================================================
-- Mutual structural soundness theorem
-- ============================================================

mutual
  theorem wfMor_sound : ∀ {f : RawMor} {X Y : RawOb}, WfMor f X Y → SoundMorFull X Y f
    | _, _, _, .id _ => soundMor_id _
    | _, _, _, .comp hf hg => soundMor_comp hf hg (wfMor_sound hf) (wfMor_sound hg)
    | _, _, _, .bang _ => soundMor_bang _
    | _, _, _, .pi1 _ _ => soundMor_pi1 _ _ _ _ _
    | _, _, _, .pi2 _ _ => soundMor_pi2 _ _ _ _ _
    | _, _, _, .fib hf _ hu hv hp =>
      soundMor_fib (wfOb_of_wfMor hf).2 (wfMor_sound hu) (wfMor_sound hv) (wfProof_sound hp)
    | _, _, _, .eval _ _ => soundMor_eval _ _
    | _, _, _, .curry _ _ _ hf => soundMor_curry (wfMor_sound hf)
    | _, _, _, .zero => soundMor_zero
    | _, _, _, .suc => soundMor_suc
    | _, _, _, .natRec hz hs => soundMor_natRec (wfMor_sound hz) (wfMor_sound hs)
    | _, _, _, .true => soundMor_true
    | _, _, _, .chi _ _ => soundMor_chi
    | _, _, _, .omega _ hm => soundMor_omega (wfProof_sound hm)
    | _, _, _, .im _ => soundMor_im
    | _, _, _, .imDescParam _ _ _ hf hResp => soundMor_imDescParam (wfProof_sound hResp) (wfMor_sound hf)

  theorem wfProof_sound : ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor},
      WfProof p X Y f g → SoundProofFull X Y f g p
    | _, _, _, _, _, .refl hf => soundProof_refl (wfMor_sound hf)
    | _, _, _, _, _, .sym hp => soundProof_sym (wfProof_sound hp)
    | _, _, _, _, _, .trans hp hq =>
      let ⟨hX, _⟩ := wfOb_of_wfMor (wfProof_wfMor hp).1
      soundProof_trans hX (wfProof_wfMor hp).1 (wfProof_wfMor hq).2 (wfProof_sound hp) (wfProof_sound hq)
    | _, _, _, _, _, .cong hp hq =>
      let ⟨hf₁, hf₂⟩ := wfProof_wfMor hp
      let ⟨hg₁, hg₂⟩ := wfProof_wfMor hq
      soundProof_cong hf₁ hf₂ hg₁ hg₂ (wfProof_sound hp) (wfProof_sound hq)
    | _, _, _, _, _, .ass hf hg hh =>
      soundProof_ass hf hg hh (wfMor_sound hf) (wfMor_sound hg) (wfMor_sound hh)
    | _, _, _, _, _, .leftId hf => soundProof_leftId (wfOb_of_wfMor hf).2 hf (wfMor_sound hf)
    | _, _, _, _, _, .rightId hf => soundProof_rightId (wfOb_of_wfMor hf).1 hf (wfMor_sound hf)
    | _, _, _, _, _, .term hf hg => soundProof_term (wfMor_sound hf) (wfMor_sound hg)
    | _, _, _, _, _, .pi1Pi2 hf hg => soundProof_pi1Pi2 hf hg (wfMor_sound hf) (wfMor_sound hg)
    | _, _, _, _, _, .fib1 hf hg hu hv hp =>
      soundProof_fib1 hf hg hu hv hp (wfMor_sound hu) (wfMor_sound hv) (wfProof_sound hp)
    | _, _, _, _, _, .fib2 hf hg hu hv hp =>
      soundProof_fib2 hf hg hu hv hp (wfMor_sound hu) (wfMor_sound hv) (wfProof_sound hp)
    | _, _, _, _, _, .fibUnique _ _ ha hb hp₁ hp₂ =>
      soundProof_fibUnique (wfMor_sound ha) (wfMor_sound hb) (wfProof_sound hp₁) (wfProof_sound hp₂)
    | _, _, _, _, _, .curryEval hX hY hZ hf hq =>
      soundProof_curryEval hX hY hZ hf hq (wfMor_sound hf) (wfProof_sound hq)
    | _, _, _, _, _, .curryUnique _ _ _ hf hg _ hp =>
      soundProof_curryUnique (wfMor_sound hf) (wfMor_sound hg) (wfProof_sound hp)
    | _, _, _, _, _, .recZ hz hs => soundProof_recZ hz hs (wfMor_sound hz) (wfMor_sound hs)
    | _, _, _, _, _, .recS hz hs => soundProof_recS hz hs (wfMor_sound hz) (wfMor_sound hs)
    | _, _, _, _, _, .recUnique hz hs hf hpz hps =>
      soundProof_recUnique hz hs (wfMor_sound hz) (wfMor_sound hs) (wfMor_sound hf)
        (wfProof_sound hpz) (wfProof_sound hps)
    | _, _, _, _, _, .chiComm hf hm => soundProof_chiComm hf hm (wfMor_sound hf)
    | _, _, _, _, _, .omegaFactor hf hm =>
      soundProof_omegaFactor hf hm (wfMor_sound hf) (wfProof_sound hm)
    | _, _, _, _, _, .chiUnique hf hg hu hv hp₁ hp₂ =>
      soundProof_chiUnique (wfMor_sound hf) (wfMor_sound hg) (wfMor_sound hu) (wfMor_sound hv)
        (wfProof_sound hp₁) (wfProof_sound hp₂)
    | _, _, _, _, _, .imIntro hp => soundProof_imIntro hp (wfMor_sound hp)
    | _, _, _, _, _, .imElim hp hψ hh =>
      soundProof_imElim hp hψ (wfMor_sound hψ) (wfProof_sound hh)
    | _, _, _, _, _, .imElimParam _ hp hρ hh =>
      soundProof_imElimParam hp hρ (wfMor_sound hp) (wfMor_sound hρ) (wfProof_sound hh)
    | _, _, _, _, _, .imDescParamBeta hP hZ hp hf hResp =>
      soundProof_imDescParamBeta hP hZ hp hf hResp (wfMor_sound hp) (wfMor_sound hf) (wfProof_sound hResp)
    | _, _, _, _, _, .diagElim _ _ _ ht hu hh =>
      soundProof_diagElim ht hu (wfMor_sound ht) (wfMor_sound hu) (wfProof_sound hh)
    | _, _, _, _, _, .acNat hp hh =>
      let ⟨hE, hGProd⟩ := wfOb_of_wfMor hp
      match hGProd with
      | .fib hΓ _ _ _ _ =>
        soundProof_acNat hE hΓ hp (wfMor_sound hp) (wfProof_sound hh)
end

-- ============================================================
-- Public API: Soundness, Adequacy, Consistency
-- ============================================================

theorem soundMor {X Y : Ob} (f : X ⟶ Y) : SoundMor X.raw Y.raw f.raw :=
  (wfMor_sound f.wf).toSoundMor

theorem soundProof {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) :
    SoundProof X.raw Y.raw f.raw g.raw p.raw :=
  (wfProof_sound p.wf).toSoundProof

theorem adequacy_nat (pt : Ob.top ⟶ Ob.nat) :
    ∃ fuel, evalNat fuel pt = .ok (semMor pt.raw .top .nat ()) := by
  rcases soundMor pt () () .unit (by change semOb .top () () .unit; simp) with ⟨e', he', hsem⟩
  change semOb .nat _ _ _ at hsem
  rw [semOb_nat] at hsem
  rcases hsem with ⟨_, heEq⟩
  rw [heEq] at he'
  exact EvalClosedApp.to_evalNat he'

theorem adequacy (pt : Ob.top ⟶ Ob.nat) :
    ∃ n fuel, evalNat fuel pt = .ok n :=
  let ⟨fuel, hfuel⟩ := adequacy_nat pt
  ⟨semMor pt.raw .top .nat (), fuel, hfuel⟩

theorem proof_sound_nat {X : Ob} {f g : X ⟶ Ob.nat} (p : f ≅ g)
    {x₁ x₂ : RawEl X.raw} {e : Val} (h : semOb X.raw x₁ x₂ e) :
    semMor f.raw X.raw .nat x₁ = semMor g.raw X.raw .nat x₂ := by
  rcases soundProof p x₁ x₂ e h with ⟨_, _, hsem⟩
  change semOb .nat _ _ _ at hsem
  rw [semOb_nat] at hsem
  exact hsem.1

theorem eval_eq_of_proof {pt₁ pt₂ : Ob.top ⟶ Ob.nat} (p : pt₁ ≅ pt₂)
    {fuel₁ fuel₂ n₁ n₂ : Nat}
    (h₁ : evalNat fuel₁ pt₁ = .ok n₁) (h₂ : evalNat fuel₂ pt₂ = .ok n₂) :
    n₁ = n₂ := by
  rcases adequacy_nat pt₁ with ⟨f₁, hf₁⟩
  rcases adequacy_nat pt₂ with ⟨f₂, hf₂⟩
  have heq₁ : Eval (.app (compileRawMor false pt₁.raw) .unit) [] (.nat n₁) :=
    evalNat_to_EvalClosedApp h₁
  have heq₁' : Eval (.app (compileRawMor false pt₁.raw) .unit) [] (.nat (semMor pt₁.raw .top .nat ())) :=
    evalNat_to_EvalClosedApp hf₁
  have heq₂ : Eval (.app (compileRawMor false pt₂.raw) .unit) [] (.nat n₂) :=
    evalNat_to_EvalClosedApp h₂
  have heq₂' : Eval (.app (compileRawMor false pt₂.raw) .unit) [] (.nat (semMor pt₂.raw .top .nat ())) :=
    evalNat_to_EvalClosedApp hf₂
  have hn₁ : n₁ = semMor pt₁.raw .top .nat () := by
    have := Eval.det heq₁ heq₁'; cases this; rfl
  have hn₂ : n₂ = semMor pt₂.raw .top .nat () := by
    have := Eval.det heq₂ heq₂'; cases this; rfl
  have hsem : semMor pt₁.raw .top .nat () = semMor pt₂.raw .top .nat () :=
    proof_sound_nat p (x₁ := ()) (x₂ := ()) (e := .unit) (by change semOb .top () () .unit; simp)
  exact hn₁.trans (hsem.trans hn₂.symm)

theorem numeral_injective {m n : Nat} (p : Mor.numeral m ≅ Mor.numeral n) : m = n := by
  have h : semMor (Mor.numeral m).raw .top .nat () = semMor (Mor.numeral n).raw .top .nat () :=
    proof_sound_nat p (x₁ := ()) (x₂ := ()) (e := .unit) (by change semOb .top () () .unit; simp)
  simp only [semMor_numeral] at h
  exact h

theorem consistent : ¬ Nonempty (Mor.numeral 0 ≅ Mor.numeral 1) := by
  rintro ⟨p⟩
  exact absurd (numeral_injective p) (by decide)

end Protop.Eff


