import Protop.Syntax
import Protop.Combinators
import Protop.VM.Compile
import Protop.Eff.Operational

set_option relaxedAutoImplicit false

namespace Protop.Eff

open Protop
open Protop.VM
open scoped Classical

@[reducible] def RawEl : RawOb → Type 0
  | .top => Unit
  | .nat => Nat
  | .omega => Val → Prop
  | .fib X Y _ _ _ => RawEl X × RawEl Y × Val
  | .exp Y X => (RawEl X → RawEl Y) × Val

def RawEl.default : (X : RawOb) → RawEl X
  | .top => ()
  | .nat => 0
  | .omega => fun _ => False
  | .fib X Y _ _ _ => (RawEl.default X, RawEl.default Y, .unit)
  | .exp Y _ => (fun _ => RawEl.default Y, .unit)

instance (X : RawOb) : Nonempty (RawEl X) := ⟨RawEl.default X⟩
instance : Nonempty Val := ⟨.unit⟩

def valId : Val :=
  .clos (.var 0) []

def currySelfVal (X : RawOb) (f : RawMor) (vz : Val) : Val :=
  .clos (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit)) [vz]

def curryOffDiagVal (f : RawMor) (vz : Val) : Val :=
  .clos (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit)) [vz]

def self : (X : RawOb) → RawEl X → Val
  | .top, () => .unit
  | .nat, n => .nat n
  | .omega, _ => .pair valId valId
  | .fib X Y _ _ _, (x, y, es) => Val.tuple4 (self X x) (self Y y) es es
  | .exp _ _, (_, vf) => Val.tuple3 vf vf vf

noncomputable def evalClosedAppChoice (e : Expr) (arg : Val) : Val :=
  Classical.epsilon (fun v => EvalClosedApp e arg v)

theorem evalClosedAppChoice_spec {e : Expr} {arg : Val}
    (h : ∃ v, EvalClosedApp e arg v) :
    EvalClosedApp e arg (evalClosedAppChoice e arg) :=
  Classical.epsilon_spec h

theorem evalClosedAppChoice_eq {e : Expr} {arg v : Val}
    (h : EvalClosedApp e arg v) :
    evalClosedAppChoice e arg = v :=
  EvalClosedApp.det (evalClosedAppChoice_spec ⟨v, h⟩) h

mutual
  noncomputable def semOb : (X : RawOb) → RawEl X → RawEl X → Val → Prop
    | .top, (), (), e => e = .unit
    | .nat, m, n, e => m = n ∧ e = .nat m
    | .omega, P, Q, e =>
      ∃ fwd bwd, e = .pair fwd bwd ∧
        (∀ a, P a → ∃ b, AppEval fwd a b ∧ Q b) ∧
        (∀ b, Q b → ∃ a, AppEval bwd b a ∧ P a)
    | .fib X Y S f g, (x₁, y₁, es₁), (x₂, y₂, es₂), e =>
      ∃ ea eb, e = Val.tuple4 ea eb es₁ es₂ ∧
        semOb X x₁ x₂ ea ∧ semOb Y y₁ y₂ eb ∧
        semOb S (semMor f X S x₁) (semMor g Y S y₁) es₁ ∧
        semOb S (semMor f X S x₂) (semMor g Y S y₂) es₂
    | .exp Y X, (h₁, vf₁), (h₂, vf₂), e =>
      ∃ ef, e = Val.tuple3 vf₁ vf₂ ef ∧
        (∀ a₁ a₂ ea, semOb X a₁ a₂ ea → ∃ eb, AppEval vf₁ ea eb ∧ semOb Y (h₁ a₁) (h₁ a₂) eb) ∧
        (∀ a₁ a₂ ea, semOb X a₁ a₂ ea → ∃ eb, AppEval vf₂ ea eb ∧ semOb Y (h₂ a₁) (h₂ a₂) eb) ∧
        (∀ a₁ a₂ ea, semOb X a₁ a₂ ea → ∃ eb, AppEval ef ea eb ∧ semOb Y (h₁ a₁) (h₂ a₂) eb)
  termination_by X _ _ _ => sizeOf X

  noncomputable def semMor : (f : RawMor) → (X Y : RawOb) → RawEl X → RawEl Y
    | .id _, X, Y, x =>
      if h : X = Y then h ▸ x else RawEl.default Y
    | .comp _ Y _ f g, X, Z, x =>
      semMor f Y Z (semMor g X Y x)
    | .bang _, _, .top, _ => ()
    | .pi1 _ _ _ _ _, .fib X₁ _ _ _ _, X₂, (a, _, _) =>
      if h : X₁ = X₂ then h ▸ a else RawEl.default X₂
    | .pi2 _ _ _ _ _, .fib _ Y₁ _ _ _, Y₂, (_, b, _) =>
      if h : Y₁ = Y₂ then h ▸ b else RawEl.default Y₂
    | .fib _ _ S₀ Z₀ _ _ u v p, Z, .fib X Y _ _ _, z =>
      if hZ : Z = Z₀ then
        (semMor u Z X z, semMor v Z Y z, evalClosedAppChoice (wrapFibWitness S₀ (compileRawProof true p)) (self Z₀ (hZ ▸ z)))
      else
        (semMor u Z X z, semMor v Z Y z, .unit)
    | .eval _ _, .fib (.exp Y₁ X₁) X₂ _ _ _, Y₃, ((h, _), a, _) =>
      if hX : X₂ = X₁ then
        if hY : Y₁ = Y₃ then hY ▸ h (hX ▸ a) else RawEl.default Y₃
      else RawEl.default Y₃
    | .curry _ _ _ f, Z, .exp Y X, z =>
      (fun a => semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z, a, .unit),
        currySelfVal X f (self Z z))
    | .zero, .top, .nat, () => 0
    | .suc, .nat, .nat, n => n + 1
    | .natRec _ z s, .nat, X, n =>
      Nat.rec (semMor z .top X ()) (fun _ acc => semMor s X X acc) n
    | .true, .top, .omega, () => fun _ => True
    | .chi X₀ Y₀ f _, Y, .omega, y =>
      if hY : Y = Y₀ then
        fun w => ∃ (x : RawEl X₀) (vx ef : Val), w = .pair vx ef ∧
          semOb X₀ x x vx ∧ semOb Y₀ (semMor f X₀ Y₀ x) (hY ▸ y) ef
      else fun _ => False
    | .omega X₀ Y₀ f _, .fib Y .top .omega _ .true, X, (y, (), es) =>
      if hX : X₀ = X then
        if hY : Y = Y₀ then
          hX ▸ Classical.epsilon (fun x : RawEl X₀ =>
            ∃ vx ef, SndAppEval es .unit (.pair vx ef) ∧
              semOb X₀ x x vx ∧ semOb Y₀ (semMor f X₀ Y₀ x) (hY ▸ y) ef)
        else RawEl.default X
      else RawEl.default X
    | .im E₀ B₀ p, B, .omega, b =>
      if hB : B = B₀ then
        fun w => ∃ (e : RawEl E₀) (ve eb : Val), w = .pair ve eb ∧
          semOb E₀ e e ve ∧ semOb B₀ (semMor p E₀ B₀ e) (hB ▸ b) eb
      else fun _ => False
    | .imDescParam P₀ E₀ B₀ Z₀ p f _, .fib P (.fib B .top .omega _ .true) .top _ _, Z, (xP, (b, (), es), _) =>
      if hP : P = P₀ then
        if hB : B = B₀ then
          if hZ : Z₀ = Z then
            let e : RawEl E₀ := Classical.epsilon (fun e : RawEl E₀ =>
              ∃ ve eb, SndAppEval es .unit (.pair ve eb) ∧
                semOb E₀ e e ve ∧ semOb B₀ (semMor p E₀ B₀ e) (hB ▸ b) eb)
            hZ ▸ semMor f (rawProd P₀ E₀) Z₀ (hP ▸ xP, e, .unit)
          else RawEl.default Z
        else RawEl.default Z
      else RawEl.default Z
    | _, _, Y, _ => RawEl.default Y
  termination_by f _ _ _ => sizeOf f
end

section SemObSimp

@[simp] theorem semOb_top (x₁ x₂ : RawEl .top) (e : Val) :
    semOb .top x₁ x₂ e ↔ e = .unit := by
  conv => lhs; unfold semOb

@[simp] theorem semOb_nat (m n : RawEl .nat) (e : Val) :
    semOb .nat m n e ↔ (m = n ∧ e = .nat m) := by
  conv => lhs; unfold semOb

@[simp] theorem semOb_omega (P Q : RawEl .omega) (e : Val) :
    semOb .omega P Q e ↔
      (∃ fwd bwd, e = .pair fwd bwd ∧
        (∀ a, P a → ∃ b, AppEval fwd a b ∧ Q b) ∧
        (∀ b, Q b → ∃ a, AppEval bwd b a ∧ P a)) := by
  conv => lhs; unfold semOb

@[simp] theorem semOb_fib (X Y S : RawOb) (f g : RawMor)
    (x₁ : RawEl X) (y₁ : RawEl Y) (es₁ : Val)
    (x₂ : RawEl X) (y₂ : RawEl Y) (es₂ : Val) (e : Val) :
    semOb (.fib X Y S f g) (x₁, y₁, es₁) (x₂, y₂, es₂) e ↔
      (∃ ea eb, e = Val.tuple4 ea eb es₁ es₂ ∧
        semOb X x₁ x₂ ea ∧ semOb Y y₁ y₂ eb ∧
        semOb S (semMor f X S x₁) (semMor g Y S y₁) es₁ ∧
        semOb S (semMor f X S x₂) (semMor g Y S y₂) es₂) := by
  conv => lhs; unfold semOb

@[simp] theorem semOb_exp (Y X : RawOb)
    (h₁ : RawEl X → RawEl Y) (vf₁ : Val)
    (h₂ : RawEl X → RawEl Y) (vf₂ : Val) (e : Val) :
    semOb (.exp Y X) (h₁, vf₁) (h₂, vf₂) e ↔
      (∃ ef, e = Val.tuple3 vf₁ vf₂ ef ∧
        (∀ a₁ a₂ ea, semOb X a₁ a₂ ea → ∃ eb, AppEval vf₁ ea eb ∧ semOb Y (h₁ a₁) (h₁ a₂) eb) ∧
        (∀ a₁ a₂ ea, semOb X a₁ a₂ ea → ∃ eb, AppEval vf₂ ea eb ∧ semOb Y (h₂ a₁) (h₂ a₂) eb) ∧
        (∀ a₁ a₂ ea, semOb X a₁ a₂ ea → ∃ eb, AppEval ef ea eb ∧ semOb Y (h₁ a₁) (h₂ a₂) eb)) := by
  conv => lhs; unfold semOb

end SemObSimp

section SemMorSimp

@[simp] theorem semMor_id (X₀ X : RawOb) (x : RawEl X) :
    semMor (.id X₀) X X x = x := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_comp (X₀ Y₀ Z₀ : RawOb) (f g : RawMor) (X Z : RawOb) (x : RawEl X) :
    semMor (.comp X₀ Y₀ Z₀ f g) X Z x = semMor f Y₀ Z (semMor g X Y₀ x) := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_bang (X₀ X : RawOb) (x : RawEl X) :
    semMor (.bang X₀) X .top x = () := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_pi1 (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y S : RawOb} {f g : RawMor} (a : RawEl X) (b : RawEl Y) (es : Val) :
    semMor (.pi1 X₀ Y₀ S₀ f₀ g₀) (.fib X Y S f g) X (a, b, es) = a := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_pi2 (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y S : RawOb} {f g : RawMor} (a : RawEl X) (b : RawEl Y) (es : Val) :
    semMor (.pi2 X₀ Y₀ S₀ f₀ g₀) (.fib X Y S f g) Y (a, b, es) = b := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_fib (X₀ Y₀ S₀ Z : RawOb) (f₀ g₀ u v : RawMor) (p : RawProof)
    {X Y S : RawOb} {f g : RawMor} (z : RawEl Z) :
    semMor (.fib X₀ Y₀ S₀ Z f₀ g₀ u v p) Z (.fib X Y S f g) z =
      (semMor u Z X z, semMor v Z Y z, evalClosedAppChoice (wrapFibWitness S₀ (compileRawProof true p)) (self Z z)) := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_eval (X₀ Y₀ X Y : RawOb) (h : RawEl X → RawEl Y) (vf : Val) (a : RawEl X) (es : Val) :
    semMor (.eval X₀ Y₀) (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y ((h, vf), a, es) = h a := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_curry (X₀ Y₀ Z₀ : RawOb) (f : RawMor) (Z Y X : RawOb) (z : RawEl Z) :
    semMor (.curry X₀ Y₀ Z₀ f) Z (.exp Y X) z =
      (fun a => semMor f (.fib Z X .top (.bang Z) (.bang X)) Y (z, a, .unit), currySelfVal X f (self Z z)) := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_zero :
    semMor .zero .top .nat () = 0 := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_suc (n : Nat) :
    semMor .suc .nat .nat n = n + 1 := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_natRec (X₀ X : RawOb) (z s : RawMor) (n : Nat) :
    semMor (.natRec X₀ z s) .nat X n =
      Nat.rec (semMor z .top X ()) (fun _ acc => semMor s X X acc) n := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_true :
    semMor .true .top .omega () = (fun _ => True) := by
  conv => lhs; unfold semMor

@[simp] theorem semMor_chi (X Y : RawOb) (f : RawMor) (mono : RawProof) (y : RawEl Y) :
    semMor (.chi X Y f mono) Y .omega y =
      (fun w => ∃ (x : RawEl X) (vx ef : Val), w = .pair vx ef ∧
        semOb X x x vx ∧ semOb Y (semMor f X Y x) y ef) := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_omega (X Y : RawOb) (f : RawMor) (mono : RawProof)
    (c : RawMor) (y : RawEl Y) (es : Val) :
    semMor (.omega X Y f mono) (.fib Y .top .omega c .true) X (y, (), es) =
      Classical.epsilon (fun x : RawEl X =>
        ∃ vx ef, SndAppEval es .unit (.pair vx ef) ∧
          semOb X x x vx ∧ semOb Y (semMor f X Y x) y ef) := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_im (E B : RawOb) (p : RawMor) (b : RawEl B) :
    semMor (.im E B p) B .omega b =
      (fun w => ∃ (e : RawEl E) (ve eb : Val), w = .pair ve eb ∧
        semOb E e e ve ∧ semOb B (semMor p E B e) b eb) := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_imDescParam (P E B Z : RawOb) (p f : RawMor) (hResp : RawProof)
    (c₁ g₁ g₂ : RawMor) (xP : RawEl P) (b : RawEl B) (es : Val) (ut : Val) :
    semMor (.imDescParam P E B Z p f hResp)
      (.fib P (.fib B .top .omega c₁ .true) .top g₁ g₂) Z (xP, (b, (), es), ut) =
      semMor f (rawProd P E) Z (xP, Classical.epsilon (fun e : RawEl E =>
        ∃ ve eb, SndAppEval es .unit (.pair ve eb) ∧
          semOb E e e ve ∧ semOb B (semMor p E B e) b eb), .unit) := by
  conv => lhs; unfold semMor
  simp

@[simp] theorem semMor_numeral (n : Nat) :
    semMor (Mor.numeral n).raw .top .nat () = n := by
  induction n with
  | zero => exact semMor_zero
  | succ k ih =>
    change semMor (.comp .top .nat .nat .suc (Mor.numeral k).raw) .top .nat () = k + 1
    rw [semMor_comp, ih, semMor_suc]

end SemMorSimp

structure PerSound (X : RawOb) : Prop where
  sym_sound   : ∀ {x₁ x₂ e}, semOb X x₁ x₂ e →
    ∃ e', EvalClosedApp (perOps X).sym e e' ∧ semOb X x₂ x₁ e'
  trans_sound : ∀ {x₁ x₂ x₃ e₁ e₂}, semOb X x₁ x₂ e₁ → semOb X x₂ x₃ e₂ →
    ∃ e', EvalClosedApp2 (perOps X).trans e₁ e₂ e' ∧ semOb X x₁ x₃ e'
  dom_sound   : ∀ {x₁ x₂ e}, semOb X x₁ x₂ e →
    EvalClosedApp (perOps X).dom e (self X x₁) ∧ semOb X x₁ x₁ (self X x₁)
  cod_sound   : ∀ {x₁ x₂ e}, semOb X x₁ x₂ e →
    EvalClosedApp (perOps X).cod e (self X x₂) ∧ semOb X x₂ x₂ (self X x₂)
  lazyEq_sound : ∀ {y₁ y₂ vF vG thunkP},
    semOb X y₁ y₁ vF →
    semOb X y₂ y₂ vG →
    (∃ vP, AppEval thunkP .unit vP ∧ semOb X y₁ y₂ vP) →
    ∃ e', EvalClosedApp3 (perOps X).lazyEq vF vG thunkP e' ∧ semOb X y₁ y₂ e'

theorem perOps_sound : (X : RawOb) → PerSound X
  | .top => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro () () e _
      exact ⟨.unit, EvalClosedApp.of_clam (Eval.unit _), by simp⟩
    · intro () () () e₁ e₂ _ _
      exact ⟨.unit, EvalClosedApp2.of_clam_lam (Eval.unit _), by simp⟩
    · intro () () e _
      exact ⟨EvalClosedApp.of_clam (Eval.unit _), by simp [self]⟩
    · intro () () e _
      exact ⟨EvalClosedApp.of_clam (Eval.unit _), by simp [self]⟩
    · intro () () _ _ _ _ _ _
      exact ⟨.unit, EvalClosedApp3.of_clam_lam_lam (Eval.unit _), by simp⟩
  | .nat => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m n e h
      rw [semOb_nat] at h
      rcases h with ⟨hm, he⟩
      subst hm he
      exact ⟨.nat m, EvalClosedApp.of_clam (Eval.var rfl), by simp⟩
    · intro m n k e₁ e₂ h₁ h₂
      rw [semOb_nat] at h₁ h₂
      rcases h₁ with ⟨hm₁, he₁⟩
      rcases h₂ with ⟨hm₂, he₂⟩
      subst hm₁ hm₂ he₁ he₂
      exact ⟨.nat m, EvalClosedApp2.of_clam_lam (Eval.var rfl), by simp⟩
    · intro m n e h
      rw [semOb_nat] at h
      rcases h with ⟨hm, he⟩
      subst hm he
      exact ⟨EvalClosedApp.of_clam (Eval.var rfl), by simp [self]⟩
    · intro m n e h
      rw [semOb_nat] at h
      rcases h with ⟨hm, he⟩
      subst hm he
      exact ⟨EvalClosedApp.of_clam (Eval.var rfl), by simp [self]⟩
    · intro m n vF vG _ hF _ ⟨vP, _, hP⟩
      rw [semOb_nat] at hF hP
      rcases hF with ⟨_, rfl⟩
      rcases hP with ⟨rfl, _⟩
      exact ⟨.nat m, EvalClosedApp3.of_clam_lam_lam (Eval.var rfl), by simp⟩
  | .omega => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro P Q e h
      rw [semOb_omega] at h
      rcases h with ⟨fwd, bwd, he, hfwd, hbwd⟩
      subst he
      refine ⟨.pair bwd fwd, ?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.pair (Eval.snd (Eval.var rfl)) (Eval.fst (Eval.var rfl)))
      · rw [semOb_omega]
        exact ⟨bwd, fwd, rfl, hbwd, hfwd⟩
    · intro P Q R e₁ e₂ h₁ h₂
      rw [semOb_omega] at h₁ h₂
      rcases h₁ with ⟨fwd₁, bwd₁, he₁, hfwd₁, hbwd₁⟩
      rcases h₂ with ⟨fwd₂, bwd₂, he₂, hfwd₂, hbwd₂⟩
      subst he₁ he₂
      let bodyF := Expr.app (.fst (.var 1)) (.app (.fst (.var 2)) (.var 0))
      let bodyB := Expr.app (.snd (.var 2)) (.app (.snd (.var 1)) (.var 0))
      let env := [Val.pair fwd₂ bwd₂, Val.pair fwd₁ bwd₁]
      refine ⟨.pair (.clos bodyF env) (.clos bodyB env), ?_, ?_⟩
      · exact EvalClosedApp2.of_clam_lam
          (Eval.pair (Eval.lam bodyF env) (Eval.lam bodyB env))
      · rw [semOb_omega]
        refine ⟨.clos bodyF env, .clos bodyB env, rfl, ?_, ?_⟩
        · intro a ha
          rcases hfwd₁ a ha with ⟨b, hab, hb⟩
          rcases hfwd₂ b hb with ⟨c, hbc, hc⟩
          refine ⟨c, ⟨bodyF, env, rfl, ?_⟩, hc⟩
          exact Eval.app (Eval.fst (Eval.var rfl))
            (Eval.app (Eval.fst (Eval.var rfl)) (Eval.var rfl) hab) hbc
        · intro c hc
          rcases hbwd₂ c hc with ⟨b, hcb, hb⟩
          rcases hbwd₁ b hb with ⟨a, hba, ha⟩
          refine ⟨a, ⟨bodyB, env, rfl, ?_⟩, ha⟩
          exact Eval.app (Eval.snd (Eval.var rfl))
            (Eval.app (Eval.snd (Eval.var rfl)) (Eval.var rfl) hcb) hba
    · intro P Q e _
      refine ⟨?_, ?_⟩
      · exact EvalClosedApp.of_clam (Eval.pair (Eval.clam (.var 0) _) (Eval.clam (.var 0) _))
      · rw [semOb_omega]
        refine ⟨valId, valId, rfl, ?_, ?_⟩
        · intro a ha
          exact ⟨a, ⟨.var 0, [], rfl, Eval.var rfl⟩, ha⟩
        · intro a ha
          exact ⟨a, ⟨.var 0, [], rfl, Eval.var rfl⟩, ha⟩
    · intro P Q e _
      refine ⟨?_, ?_⟩
      · exact EvalClosedApp.of_clam (Eval.pair (Eval.clam (.var 0) _) (Eval.clam (.var 0) _))
      · rw [semOb_omega]
        refine ⟨valId, valId, rfl, ?_, ?_⟩
        · intro a ha
          exact ⟨a, ⟨.var 0, [], rfl, Eval.var rfl⟩, ha⟩
        · intro a ha
          exact ⟨a, ⟨.var 0, [], rfl, Eval.var rfl⟩, ha⟩
    · intro P Q vF vG thunkP _ _ hP
      let env := [thunkP, vG, vF]
      let bodyF := Expr.app (.fst (.app (.var 1) .unit)) (.var 0)
      let bodyB := Expr.app (.snd (.app (.var 1) .unit)) (.var 0)
      refine ⟨.pair (.clos bodyF env) (.clos bodyB env), ?_, ?_⟩
      · exact EvalClosedApp3.of_clam_lam_lam (Eval.pair (Eval.lam bodyF env) (Eval.lam bodyB env))
      · rcases hP with ⟨vP, hapP, hsemP⟩
        rw [semOb_omega] at hsemP ⊢
        rcases hsemP with ⟨fwdP, bwdP, rfl, hfwdP, hbwdP⟩
        refine ⟨.clos bodyF env, .clos bodyB env, rfl, ?_, ?_⟩
        · intro a ha
          rcases hfwdP a ha with ⟨b, hab, hb⟩
          refine ⟨b, ⟨bodyF, env, rfl, ?_⟩, hb⟩
          exact Eval.app (Eval.fst (Eval.app (Eval.var (idx := 1) rfl) (Eval.unit _) hapP)) (Eval.var rfl) hab
        · intro b hb
          rcases hbwdP b hb with ⟨a, hba, ha⟩
          refine ⟨a, ⟨bodyB, env, rfl, ?_⟩, ha⟩
          exact Eval.app (Eval.snd (Eval.app (Eval.var (idx := 1) rfl) (Eval.unit _) hapP)) (Eval.var rfl) hba
  | .fib X Y S f g =>
    let ihX := perOps_sound X
    let ihY := perOps_sound Y
    by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨x₁, y₁, es₁⟩ ⟨x₂, y₂, es₂⟩ e h
      rw [semOb_fib] at h
      rcases h with ⟨ea, eb, he, hX, hY, hS₁, hS₂⟩
      subst he
      rcases ihX.sym_sound hX with ⟨ea', hea', hX'⟩
      rcases ihY.sym_sound hY with ⟨eb', heb', hY'⟩
      refine ⟨Val.tuple4 ea' eb' es₂ es₁, ?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.tuple4
            (Eval.app_closed hea' (Eval.fst4 (Eval.var rfl)))
            (Eval.app_closed heb' (Eval.snd4 (Eval.var rfl)))
            (Eval.fth4 (Eval.var rfl))
            (Eval.thd4 (Eval.var rfl)))
      · rw [semOb_fib]
        exact ⟨ea', eb', rfl, hX', hY', hS₂, hS₁⟩
    · intro ⟨x₁, y₁, es₁⟩ ⟨x₂, y₂, es₂⟩ ⟨x₃, y₃, es₃⟩ e₁ e₂ h₁ h₂
      rw [semOb_fib] at h₁ h₂
      rcases h₁ with ⟨ea₁, eb₁, he₁, hX₁, hY₁, hS₁, _⟩
      rcases h₂ with ⟨ea₂, eb₂, he₂, hX₂, hY₂, _, hS₃⟩
      subst he₁ he₂
      rcases ihX.trans_sound hX₁ hX₂ with ⟨ea', hea', hX'⟩
      rcases ihY.trans_sound hY₁ hY₂ with ⟨eb', heb', hY'⟩
      refine ⟨Val.tuple4 ea' eb' es₁ es₃, ?_, ?_⟩
      · exact EvalClosedApp2.of_clam_lam
          (Eval.tuple4
            (Eval.app2_closed hea' (Eval.fst4 (Eval.var rfl)) (Eval.fst4 (Eval.var rfl)))
            (Eval.app2_closed heb' (Eval.snd4 (Eval.var rfl)) (Eval.snd4 (Eval.var rfl)))
            (Eval.thd4 (Eval.var rfl))
            (Eval.fth4 (Eval.var rfl)))
      · rw [semOb_fib]
        exact ⟨ea', eb', rfl, hX', hY', hS₁, hS₃⟩
    · intro ⟨x₁, y₁, es₁⟩ ⟨x₂, y₂, es₂⟩ e h
      rw [semOb_fib] at h
      rcases h with ⟨ea, eb, he, hX, hY, hS₁, _⟩
      subst he
      rcases ihX.dom_sound hX with ⟨hdomX, hselfX⟩
      rcases ihY.dom_sound hY with ⟨hdomY, hselfY⟩
      refine ⟨?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.tuple4
            (Eval.app_closed hdomX (Eval.fst4 (Eval.var rfl)))
            (Eval.app_closed hdomY (Eval.snd4 (Eval.var rfl)))
            (Eval.thd4 (Eval.var rfl))
            (Eval.thd4 (Eval.var rfl)))
      · rw [semOb_fib]
        exact ⟨self X x₁, self Y y₁, rfl, hselfX, hselfY, hS₁, hS₁⟩
    · intro ⟨x₁, y₁, es₁⟩ ⟨x₂, y₂, es₂⟩ e h
      rw [semOb_fib] at h
      rcases h with ⟨ea, eb, he, hX, hY, _, hS₂⟩
      subst he
      rcases ihX.cod_sound hX with ⟨hcodX, hselfX⟩
      rcases ihY.cod_sound hY with ⟨hcodY, hselfY⟩
      refine ⟨?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.tuple4
            (Eval.app_closed hcodX (Eval.fst4 (Eval.var rfl)))
            (Eval.app_closed hcodY (Eval.snd4 (Eval.var rfl)))
            (Eval.fth4 (Eval.var rfl))
            (Eval.fth4 (Eval.var rfl)))
      · rw [semOb_fib]
        exact ⟨self X x₂, self Y y₂, rfl, hselfX, hselfY, hS₂, hS₂⟩
    · intro ⟨x₁, y₁, es₁⟩ ⟨x₂, y₂, es₂⟩ vF vG thunkP hF hG hP
      rw [semOb_fib] at hF hG
      rcases hF with ⟨eaF, ebF, rfl, hXF, hYF, hS₁, _⟩
      rcases hG with ⟨eaG, ebG, rfl, hXG, hYG, _, hS₂⟩
      let env := [thunkP, Val.tuple4 eaG ebG es₂ es₂, Val.tuple4 eaF ebF es₁ es₁]
      let thX : Val := .clos (.fst4 (.app (.var 1) .unit)) env
      let thY : Val := .clos (.snd4 (.app (.var 1) .unit)) env
      have hxP : ∃ vPX, AppEval thX .unit vPX ∧ semOb X x₁ x₂ vPX := by
        rcases hP with ⟨vP, hapP, hsemP⟩
        rw [semOb_fib] at hsemP
        rcases hsemP with ⟨eaP, ebP, rfl, hXP, _, _, _⟩
        exact ⟨eaP, ⟨_, env, rfl, Eval.fst4 (Eval.app (Eval.var (idx := 1) rfl) (Eval.unit _) hapP)⟩, hXP⟩
      have hyP : ∃ vPY, AppEval thY .unit vPY ∧ semOb Y y₁ y₂ vPY := by
        rcases hP with ⟨vP, hapP, hsemP⟩
        rw [semOb_fib] at hsemP
        rcases hsemP with ⟨eaP, ebP, rfl, _, hYP, _, _⟩
        exact ⟨ebP, ⟨_, env, rfl, Eval.snd4 (Eval.app (Eval.var (idx := 1) rfl) (Eval.unit _) hapP)⟩, hYP⟩
      rcases ihX.lazyEq_sound hXF hXG hxP with ⟨ea', hea', hX'⟩
      rcases ihY.lazyEq_sound hYF hYG hyP with ⟨eb', heb', hY'⟩
      refine ⟨Val.tuple4 ea' eb' es₁ es₂, ?_, ?_⟩
      · exact EvalClosedApp3.of_clam_lam_lam
          (Eval.tuple4
            (Eval.app3_closed hea' (Eval.fst4 (Eval.var (idx := 2) rfl)) (Eval.fst4 (Eval.var (idx := 1) rfl))
              (Eval.lam (.fst4 (.app (.var 1) .unit)) env))
            (Eval.app3_closed heb' (Eval.snd4 (Eval.var (idx := 2) rfl)) (Eval.snd4 (Eval.var (idx := 1) rfl))
              (Eval.lam (.snd4 (.app (.var 1) .unit)) env))
            (Eval.thd4 (Eval.var (idx := 2) rfl))
            (Eval.fth4 (Eval.var (idx := 1) rfl)))
      · rw [semOb_fib]
        exact ⟨ea', eb', rfl, hX', hY', hS₁, hS₂⟩
  | .exp Y X =>
    let ihY := perOps_sound Y
    let ihX := perOps_sound X
    by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨h₁, vf₁⟩ ⟨h₂, vf₂⟩ e h
      rw [semOb_exp] at h
      rcases h with ⟨ef, he, hf₁, hf₂, hef⟩
      subst he
      let body := Expr.app (perOps Y).sym (.app (.thd3 (.var 1)) (.app (perOps X).sym (.var 0)))
      let env := [Val.tuple3 vf₁ vf₂ ef]
      refine ⟨Val.tuple3 vf₂ vf₁ (.clos body env), ?_, ?_⟩
      · exact EvalClosedApp.of_clam
          (Eval.tuple3
            (Eval.snd3 (Eval.var rfl))
            (Eval.fst3 (Eval.var rfl))
            (Eval.lam body env))
      · rw [semOb_exp]
        refine ⟨.clos body env, rfl, hf₂, hf₁, ?_⟩
        intro a₁ a₂ ea ha
        rcases ihX.sym_sound ha with ⟨ea', hea', ha'⟩
        rcases hef a₂ a₁ ea' ha' with ⟨eb', heb', hY'⟩
        rcases ihY.sym_sound hY' with ⟨eb, heb, hY⟩
        refine ⟨eb, ⟨body, env, rfl, ?_⟩, hY⟩
        exact Eval.app_closed heb
          (Eval.app (Eval.thd3 (Eval.var rfl))
            (Eval.app_closed hea' (Eval.var rfl))
            heb')
    · intro ⟨h₁, vf₁⟩ ⟨h₂, vf₂⟩ ⟨h₃, vf₃⟩ e₁ e₂ h₁' h₂'
      rw [semOb_exp] at h₁' h₂'
      rcases h₁' with ⟨ef₁, he₁, hf₁, _, hef₁⟩
      rcases h₂' with ⟨ef₂, he₂, _, hf₃, hef₂⟩
      subst he₁ he₂
      let body := Expr.app2 (perOps Y).trans
        (.app (.thd3 (.var 2)) (.app (perOps X).dom (.var 0)))
        (.app (.thd3 (.var 1)) (.var 0))
      let env := [Val.tuple3 vf₂ vf₃ ef₂, Val.tuple3 vf₁ vf₂ ef₁]
      refine ⟨Val.tuple3 vf₁ vf₃ (.clos body env), ?_, ?_⟩
      · exact EvalClosedApp2.of_clam_lam
          (Eval.tuple3
            (Eval.fst3 (Eval.var rfl))
            (Eval.snd3 (Eval.var rfl))
            (Eval.lam body env))
      · rw [semOb_exp]
        refine ⟨.clos body env, rfl, hf₁, hf₃, ?_⟩
        intro a₁ a₂ ea ha
        rcases ihX.dom_sound ha with ⟨hdomX, ha₁⟩
        rcases hef₁ a₁ a₁ (self X a₁) ha₁ with ⟨eb₁, heb₁, hY₁⟩
        rcases hef₂ a₁ a₂ ea ha with ⟨eb₂, heb₂, hY₂⟩
        rcases ihY.trans_sound hY₁ hY₂ with ⟨eb, heb, hY⟩
        refine ⟨eb, ⟨body, env, rfl, ?_⟩, hY⟩
        exact Eval.app2_closed heb
          (Eval.app (Eval.thd3 (Eval.var rfl))
            (Eval.app_closed hdomX (Eval.var rfl))
            heb₁)
          (Eval.app (Eval.thd3 (Eval.var rfl)) (Eval.var rfl) heb₂)
    · intro ⟨h₁, vf₁⟩ ⟨h₂, vf₂⟩ e h
      rw [semOb_exp] at h
      rcases h with ⟨ef, he, hf₁, _, _⟩
      subst he
      refine ⟨?_, by rw [semOb_exp]; exact ⟨vf₁, rfl, hf₁, hf₁, hf₁⟩⟩
      exact EvalClosedApp.of_clam
        (Eval.letE (Eval.fst3 (Eval.var rfl))
          (Eval.tuple3 (Eval.var rfl) (Eval.var rfl) (Eval.var rfl)))
    · intro ⟨h₁, vf₁⟩ ⟨h₂, vf₂⟩ e h
      rw [semOb_exp] at h
      rcases h with ⟨ef, he, _, hf₂, _⟩
      subst he
      refine ⟨?_, by rw [semOb_exp]; exact ⟨vf₂, rfl, hf₂, hf₂, hf₂⟩⟩
      exact EvalClosedApp.of_clam
        (Eval.letE (Eval.snd3 (Eval.var rfl))
          (Eval.tuple3 (Eval.var rfl) (Eval.var rfl) (Eval.var rfl)))
    · intro ⟨h₁, vf₁⟩ ⟨h₂, vf₂⟩ vF vG thunkP hF hG hP
      rw [semOb_exp] at hF hG
      rcases hF with ⟨efF, rfl, hf₁, _, _⟩
      rcases hG with ⟨efG, rfl, _, hf₂, _⟩
      let env := [thunkP, Val.tuple3 vf₂ vf₂ efG, Val.tuple3 vf₁ vf₁ efF]
      let body := Expr.app (.thd3 (.app (.var 1) .unit)) (.var 0)
      refine ⟨Val.tuple3 vf₁ vf₂ (.clos body env), ?_, ?_⟩
      · exact EvalClosedApp3.of_clam_lam_lam
          (Eval.tuple3 (Eval.fst3 (Eval.var (idx := 2) rfl)) (Eval.snd3 (Eval.var (idx := 1) rfl)) (Eval.lam body env))
      · rw [semOb_exp]
        refine ⟨.clos body env, rfl, hf₁, hf₂, ?_⟩
        intro a₁ a₂ ea ha
        rcases hP with ⟨vP, hapP, hsemP⟩
        rw [semOb_exp] at hsemP
        rcases hsemP with ⟨efP, rfl, _, _, hefP⟩
        rcases hefP a₁ a₂ ea ha with ⟨eb, heb, hY⟩
        exact ⟨eb, ⟨body, env, rfl, Eval.app (Eval.thd3 (Eval.app (Eval.var (idx := 1) rfl) (Eval.unit _) hapP)) (Eval.var rfl) heb⟩, hY⟩
termination_by X => sizeOf X

end Protop.Eff
