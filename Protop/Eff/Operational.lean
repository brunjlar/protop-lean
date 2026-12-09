import Protop.VM.CEK
import Protop.VM.Compile

set_option relaxedAutoImplicit false

namespace Protop.Eff

open Protop.VM

theorem lookupEnv_eq_getElem? : ∀ (env : List Val) (idx : Nat),
    Protop.VM.lookupEnv env idx = env[idx]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: vs, n + 1 => lookupEnv_eq_getElem? vs n

inductive StepsN : Nat → State → State → Prop where
  | zero (s : State) : StepsN 0 s s
  | step {n : Nat} {s₁ s₂ s₃ : State} :
      Protop.VM.step s₁ = .cont s₂ → StepsN n s₂ s₃ → StepsN (n + 1) s₁ s₃

def Steps (s₁ s₂ : State) : Prop :=
  ∃ n, StepsN n s₁ s₂

namespace Steps

theorem refl (s : State) : Steps s s :=
  ⟨0, .zero s⟩

theorem single {s₁ s₂ : State} (h : Protop.VM.step s₁ = .cont s₂) : Steps s₁ s₂ :=
  ⟨1, .step h (.zero s₂)⟩

theorem head {s₁ s₂ s₃ : State} (h₁ : Protop.VM.step s₁ = .cont s₂) (h₂ : Steps s₂ s₃) :
    Steps s₁ s₃ :=
  let ⟨n, hn⟩ := h₂
  ⟨n + 1, .step h₁ hn⟩

theorem trans {s₁ s₂ s₃ : State} (h₁ : Steps s₁ s₂) (h₂ : Steps s₂ s₃) : Steps s₁ s₃ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  induction hn₁ with
  | zero _ => exact ⟨n₂, hn₂⟩
  | step hstep _ ih =>
    rcases ih hn₂ with ⟨m, hm⟩
    exact ⟨m + 1, .step hstep hm⟩

end Steps

theorem StepsN.to_runLoop :
    ∀ {n : Nat} {s : State} {v : Val},
      StepsN n s (.apply .done v) →
      ∀ acc : Nat, runLoop (n + 1) acc s = .ok (v, acc + n + 1)
  | 0, _, v, .zero _, acc => by
    simp [runLoop, Protop.VM.step]
  | n + 1, s, v, .step hstep hrest, acc => by
    have ih := StepsN.to_runLoop hrest (acc + 1)
    rw [runLoop, hstep]
    dsimp only
    rw [ih]
    have hEq : acc + 1 + n + 1 = acc + (n + 1) + 1 := by omega
    rw [hEq]

theorem Steps.to_evalFuel {e : Expr} {v : Val}
    (h : Steps (.eval e [] .done) (.apply .done v)) :
    ∃ fuel, evalFuel fuel e = .ok v := by
  rcases h with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  have hr := StepsN.to_runLoop hn 0
  simp [evalFuel, runFuel, hr]

private theorem step_done_iff {s : State} {v : Val} :
    Protop.VM.step s = .done v ↔ s = .apply .done v := by
  cases s with
  | eval e env k =>
    cases e <;> simp [Protop.VM.step]
    split <;> simp
  | apply k w =>
    cases k <;> simp [Protop.VM.step]
    all_goals (repeat (first | split | simp))

theorem runLoop_to_Steps :
    ∀ {fuel acc : Nat} {s : State} {v : Val} {steps : Nat},
      runLoop fuel acc s = .ok (v, steps) → Steps s (.apply .done v)
  | 0, _, _, _, _, h => by
    simp [runLoop] at h
  | fuel + 1, acc, s, v, steps, h => by
    simp only [runLoop] at h
    cases hstep : Protop.VM.step s with
    | cont s' =>
      rw [hstep] at h
      exact Steps.head hstep (runLoop_to_Steps h)
    | done v' =>
      rw [hstep] at h
      injection h with hEq
      have hv : v' = v := (Prod.mk.inj hEq).1
      subst hv
      rw [step_done_iff] at hstep
      subst hstep
      exact Steps.refl _
    | err err =>
      rw [hstep] at h
      simp at h

theorem StepsN.det_done :
    ∀ {n₁ n₂ : Nat} {s : State} {v₁ v₂ : Val},
      StepsN n₁ s (.apply .done v₁) →
      StepsN n₂ s (.apply .done v₂) →
      v₁ = v₂
  | 0, 0, _, _, _, h₁, h₂ => by
    cases h₁
    cases h₂
    rfl
  | 0, _ + 1, _, v₁, _, .zero _, .step hstep _ => by
    simp [Protop.VM.step] at hstep
  | _ + 1, 0, _, _, _, .step hstep _, h₂ => by
    cases h₂
    simp [Protop.VM.step] at hstep
  | _ + 1, _ + 1, _, _, _, .step hstep₁ hrest₁, .step hstep₂ hrest₂ => by
    rw [hstep₁] at hstep₂
    injection hstep₂ with hs
    subst hs
    exact StepsN.det_done hrest₁ hrest₂

theorem Steps.det_done {s : State} {v₁ v₂ : Val}
    (h₁ : Steps s (.apply .done v₁)) (h₂ : Steps s (.apply .done v₂)) :
    v₁ = v₂ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  exact StepsN.det_done hn₁ hn₂

def appendKont (k₁ k₂ : Kont) : Kont :=
  match k₁ with
  | .done => k₂
  | .appArg arg env k => .appArg arg env (appendKont k k₂)
  | .appFn fn k => .appFn fn (appendKont k k₂)
  | .applyToVal arg k => .applyToVal arg (appendKont k k₂)
  | .letBody body env k => .letBody body env (appendKont k k₂)
  | .pairR rhs env k => .pairR rhs env (appendKont k k₂)
  | .pairDone lhs k => .pairDone lhs (appendKont k k₂)
  | .fstK k => .fstK (appendKont k k₂)
  | .sndK k => .sndK (appendKont k k₂)
  | .succK k => .succK (appendKont k k₂)
  | .natRecStep s n env k => .natRecStep s n env (appendKont k k₂)
  | .natRecArg vz n env k => .natRecArg vz n env (appendKont k k₂)
  | .natRecInit vz vstep k => .natRecInit vz vstep (appendKont k k₂)
  | .natRecLoop cur target vstep k => .natRecLoop cur target vstep (appendKont k k₂)
  | .natBinR op b env k => .natBinR op b env (appendKont k k₂)
  | .natBinDone op va k => .natBinDone op va (appendKont k k₂)
  | .natSqrtK k => .natSqrtK (appendKont k k₂)
  | .natBitLenK k => .natBitLenK (appendKont k k₂)
  | .natIfZeroK a b env k => .natIfZeroK a b env (appendKont k k₂)

private def appendState (k₂ : Kont) : State → State
  | .eval e env k => .eval e env (appendKont k k₂)
  | .apply k v => .apply (appendKont k k₂) v

private theorem step_appendKont {s₁ s₂ : State} (k₂ : Kont)
    (h : Protop.VM.step s₁ = .cont s₂) :
    Protop.VM.step (appendState k₂ s₁) = .cont (appendState k₂ s₂) := by
  cases s₁ with
  | eval e env k =>
    cases e <;> simp only [appendState, Protop.VM.step, lookupEnv_eq_getElem?] at h ⊢
    case var idx =>
      cases hget : env[idx]? with
      | none => simp [hget] at h
      | some v =>
        simp [hget] at h
        subst h
        rfl
    all_goals
      injection h with hs
      subst hs
      rfl
  | apply k v =>
    cases k with
    | done => simp [Protop.VM.step] at h
    | appArg arg env k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | appFn fn k' =>
      cases fn with
      | clos body cenv =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | _ => simp [Protop.VM.step] at h
    | applyToVal arg k' =>
      cases v with
      | clos body cenv =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | _ => simp [Protop.VM.step] at h
    | letBody body env k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | pairR rhs env k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | pairDone lhs k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | fstK k' =>
      cases v with
      | pair a b =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | _ => simp [Protop.VM.step] at h
    | sndK k' =>
      cases v with
      | pair a b =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | _ => simp [Protop.VM.step] at h
    | succK k' =>
      cases v with
      | nat n =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | _ => simp [Protop.VM.step] at h
    | natRecStep s n env k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | natRecArg vz n env k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | natRecInit vz vstep k' =>
      cases v with
      | nat target =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | _ => simp [Protop.VM.step] at h
    | natRecLoop cur target vstep k' =>
      by_cases heq : (cur == target) = true
      · simp only [appendState, appendKont, Protop.VM.step, heq, ↓reduceIte] at h ⊢
        injection h with hs
        subst hs
        rfl
      · have heq' : (cur == target) = false := Bool.eq_false_iff.mpr heq
        cases vstep with
        | clos body cenv =>
          simp only [appendState, appendKont, Protop.VM.step, heq', Bool.false_eq_true, ↓reduceIte] at h ⊢
          injection h with hs
          subst hs
          rfl
        | _ => simp [Protop.VM.step, heq'] at h
    | natBinR op b env k' =>
      simp only [appendState, appendKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | natBinDone op va k' =>
      cases va with
      | nat m =>
        cases v with
        | nat n =>
          simp only [appendState, appendKont, Protop.VM.step] at h ⊢
          injection h with hs
          subst hs
          rfl
        | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
    | natSqrtK k' =>
      cases v with
      | nat m =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
    | natBitLenK k' =>
      cases v with
      | nat m =>
        simp only [appendState, appendKont, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
    | natIfZeroK a b env k' =>
      cases v with
      | nat n =>
        cases n with
        | zero =>
          simp only [appendState, appendKont, Protop.VM.step] at h ⊢
          injection h with hs
          subst hs
          rfl
        | succ _ =>
          simp only [appendState, appendKont, Protop.VM.step] at h ⊢
          injection h with hs
          subst hs
          rfl
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h

private theorem StepsN.appendKont :
    ∀ {n : Nat} {s : State} {v : Val} (k₂ : Kont),
      StepsN n s (.apply .done v) →
      StepsN n (appendState k₂ s) (.apply k₂ v)
  | 0, _, _, _, .zero _ => .zero _
  | _ + 1, _, _, k₂, .step hstep hrest =>
    .step (step_appendKont k₂ hstep) (StepsN.appendKont k₂ hrest)

def Eval (e : Expr) (env : List Val) (v : Val) : Prop :=
  ∀ k, Steps (.eval e env k) (.apply k v)

def AppEval (fn arg v : Val) : Prop :=
  ∃ body cenv, fn = .clos body cenv ∧ Eval body (arg :: cenv) v

def EvalClosedApp (e : Expr) (arg v : Val) : Prop :=
  ∃ fn, (∀ env, Eval e env fn) ∧ AppEval fn arg v

def EvalClosedApp2 (e : Expr) (a b v : Val) : Prop :=
  ∃ fn₁ fn₂, (∀ env, Eval e env fn₁) ∧ AppEval fn₁ a fn₂ ∧ AppEval fn₂ b v

def EvalClosedApp3 (e : Expr) (a b c v : Val) : Prop :=
  ∃ fn₁ fn₂, (∀ env, Eval e env fn₁) ∧ AppEval fn₁ a fn₂ ∧
    ∃ fn₃, AppEval fn₂ b fn₃ ∧ AppEval fn₃ c v

def SndAppEval (es arg v : Val) : Prop :=
  ∃ fwd bwd, es = .pair fwd bwd ∧ AppEval bwd arg v

theorem Steps.done_to_Eval {e : Expr} {env : List Val} {v : Val}
    (h : Steps (.eval e env .done) (.apply .done v)) : Eval e env v := by
  intro k
  rcases h with ⟨n, hn⟩
  exact ⟨n, StepsN.appendKont k hn⟩

theorem Eval.det {e : Expr} {env : List Val} {v₁ v₂ : Val}
    (h₁ : Eval e env v₁) (h₂ : Eval e env v₂) : v₁ = v₂ :=
  Steps.det_done (h₁ .done) (h₂ .done)

theorem AppEval.det {fn arg v₁ v₂ : Val}
    (h₁ : AppEval fn arg v₁) (h₂ : AppEval fn arg v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨b₁, e₁, rfl, hev₁⟩
  rcases h₂ with ⟨b₂, e₂, hEq, hev₂⟩
  injection hEq with hb he
  subst hb
  subst he
  exact Eval.det hev₁ hev₂

theorem EvalClosedApp.det {e : Expr} {arg v₁ v₂ : Val}
    (h₁ : EvalClosedApp e arg v₁) (h₂ : EvalClosedApp e arg v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨fn₁, he₁, ha₁⟩
  rcases h₂ with ⟨fn₂, he₂, ha₂⟩
  have hfn : fn₁ = fn₂ := Eval.det (he₁ []) (he₂ [])
  subst hfn
  exact AppEval.det ha₁ ha₂

theorem EvalClosedApp2.det {e : Expr} {a b v₁ v₂ : Val}
    (h₁ : EvalClosedApp2 e a b v₁) (h₂ : EvalClosedApp2 e a b v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨f₁, g₁, hf₁, ha₁, hb₁⟩
  rcases h₂ with ⟨f₂, g₂, hf₂, ha₂, hb₂⟩
  have hf : f₁ = f₂ := Eval.det (hf₁ []) (hf₂ [])
  subst hf
  have hg : g₁ = g₂ := AppEval.det ha₁ ha₂
  subst hg
  exact AppEval.det hb₁ hb₂

theorem SndAppEval.det {es arg v₁ v₂ : Val}
    (h₁ : SndAppEval es arg v₁) (h₂ : SndAppEval es arg v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨_, b₁, rfl, ha₁⟩
  rcases h₂ with ⟨_, b₂, hEq, ha₂⟩
  injection hEq with _ hb
  subst hb
  exact AppEval.det ha₁ ha₂

theorem evalFuel_det {f₁ f₂ : Nat} {e : Expr} {v₁ v₂ : Val}
    (h₁ : evalFuel f₁ e = .ok v₁) (h₂ : evalFuel f₂ e = .ok v₂) : v₁ = v₂ := by
  simp only [evalFuel, runFuel] at h₁ h₂
  cases hr₁ : runLoop f₁ 0 (.eval e [] .done) with
  | error err => simp [hr₁] at h₁
  | ok p₁ =>
    cases hr₂ : runLoop f₂ 0 (.eval e [] .done) with
    | error err => simp [hr₂] at h₂
    | ok p₂ =>
      simp [hr₁] at h₁
      simp [hr₂] at h₂
      subst h₁
      subst h₂
      exact Steps.det_done (runLoop_to_Steps hr₁) (runLoop_to_Steps hr₂)

namespace Eval

theorem var {idx : Nat} {env : List Val} {v : Val} (h : env[idx]? = some v) :
    Eval (.var idx) env v := by
  intro k
  exact Steps.single (by simp [Protop.VM.step, lookupEnv_eq_getElem?, h])

theorem lam (body : Expr) (env : List Val) : Eval (.lam body) env (.clos body env) := by
  intro k
  exact Steps.single rfl

theorem clam (body : Expr) (env : List Val) : Eval (.clam body) env (.clos body []) := by
  intro k
  exact Steps.single rfl

theorem unit (env : List Val) : Eval .unit env .unit := by
  intro k
  exact Steps.single rfl

theorem natLit (n : Nat) (env : List Val) : Eval (.natLit n) env (.nat n) := by
  intro k
  exact Steps.single rfl

theorem succ {x : Expr} {env : List Val} {n : Nat} (hx : Eval x env (.nat n)) :
    Eval (.succ x) env (.nat (n + 1)) := by
  intro k
  exact Steps.head rfl (Steps.trans (hx (.succK k)) (Steps.single rfl))

theorem pair {a b : Expr} {env : List Val} {va vb : Val}
    (ha : Eval a env va) (hb : Eval b env vb) : Eval (.pair a b) env (.pair va vb) := by
  intro k
  exact Steps.head rfl
    (Steps.trans (ha (.pairR b env k))
      (Steps.head rfl
        (Steps.trans (hb (.pairDone va k))
          (Steps.single rfl))))

theorem fst {p : Expr} {env : List Val} {a b : Val} (hp : Eval p env (.pair a b)) :
    Eval (.fst p) env a := by
  intro k
  exact Steps.head rfl (Steps.trans (hp (.fstK k)) (Steps.single rfl))

theorem snd {p : Expr} {env : List Val} {a b : Val} (hp : Eval p env (.pair a b)) :
    Eval (.snd p) env b := by
  intro k
  exact Steps.head rfl (Steps.trans (hp (.sndK k)) (Steps.single rfl))

theorem letE {rhs body : Expr} {env : List Val} {vrhs v : Val}
    (hrhs : Eval rhs env vrhs) (hbody : Eval body (vrhs :: env) v) :
    Eval (.letE rhs body) env v := by
  intro k
  exact Steps.head rfl
    (Steps.trans (hrhs (.letBody body env k))
      (Steps.head rfl (hbody k)))

theorem app {f a : Expr} {env : List Val} {fn va v : Val}
    (hf : Eval f env fn) (ha : Eval a env va) (happ : AppEval fn va v) :
    Eval (.app f a) env v := by
  intro k
  rcases happ with ⟨body, cenv, rfl, hbody⟩
  exact Steps.head rfl
    (Steps.trans (hf (.appArg a env k))
      (Steps.head rfl
        (Steps.trans (ha (.appFn (.clos body cenv) k))
          (Steps.head rfl (hbody k)))))

theorem app2 {f a b : Expr} {env : List Val} {fn₁ fn₂ va vb v : Val}
    (hf : Eval f env fn₁) (ha : Eval a env va) (hb : Eval b env vb)
    (happ₁ : AppEval fn₁ va fn₂) (happ₂ : AppEval fn₂ vb v) :
    Eval (.app2 f a b) env v :=
  Eval.app (Eval.app hf ha happ₁) hb happ₂

theorem tuple3 {a b c : Expr} {env : List Val} {va vb vc : Val}
    (ha : Eval a env va) (hb : Eval b env vb) (hc : Eval c env vc) :
    Eval (.tuple3 a b c) env (Val.tuple3 va vb vc) :=
  Eval.pair ha (Eval.pair hb hc)

theorem tuple4 {a b c d : Expr} {env : List Val} {va vb vc vd : Val}
    (ha : Eval a env va) (hb : Eval b env vb) (hc : Eval c env vc) (hd : Eval d env vd) :
    Eval (.tuple4 a b c d) env (Val.tuple4 va vb vc vd) :=
  Eval.pair ha (Eval.pair hb (Eval.pair hc hd))

theorem fst3 {p : Expr} {env : List Val} {a b c : Val}
    (hp : Eval p env (Val.tuple3 a b c)) : Eval (.fst3 p) env a :=
  Eval.fst hp

theorem snd3 {p : Expr} {env : List Val} {a b c : Val}
    (hp : Eval p env (Val.tuple3 a b c)) : Eval (.snd3 p) env b :=
  Eval.fst (Eval.snd hp)

theorem thd3 {p : Expr} {env : List Val} {a b c : Val}
    (hp : Eval p env (Val.tuple3 a b c)) : Eval (.thd3 p) env c :=
  Eval.snd (Eval.snd hp)

theorem fst4 {p : Expr} {env : List Val} {a b c d : Val}
    (hp : Eval p env (Val.tuple4 a b c d)) : Eval (.fst4 p) env a :=
  Eval.fst hp

theorem snd4 {p : Expr} {env : List Val} {a b c d : Val}
    (hp : Eval p env (Val.tuple4 a b c d)) : Eval (.snd4 p) env b :=
  Eval.fst (Eval.snd hp)

theorem thd4 {p : Expr} {env : List Val} {a b c d : Val}
    (hp : Eval p env (Val.tuple4 a b c d)) : Eval (.thd4 p) env c :=
  Eval.fst (Eval.snd (Eval.snd hp))

theorem fth4 {p : Expr} {env : List Val} {a b c d : Val}
    (hp : Eval p env (Val.tuple4 a b c d)) : Eval (.fth4 p) env d :=
  Eval.snd (Eval.snd (Eval.snd hp))

end Eval

theorem EvalClosedApp.of_clam {body : Expr} {arg v : Val}
    (h : Eval body [arg] v) : EvalClosedApp (.clam body) arg v :=
  ⟨.clos body [], fun env => Eval.clam body env, body, [], rfl, h⟩

theorem EvalClosedApp2.of_clam_lam {body : Expr} {a b v : Val}
    (h : Eval body [b, a] v) : EvalClosedApp2 (.clam (.lam body)) a b v :=
  ⟨.clos (.lam body) [], .clos body [a],
    fun env => Eval.clam (.lam body) env,
    ⟨.lam body, [], rfl, Eval.lam body [a]⟩,
    ⟨body, [a], rfl, h⟩⟩

theorem EvalClosedApp3.of_clam_lam_lam {body : Expr} {a b c v : Val}
    (h : Eval body [c, b, a] v) : EvalClosedApp3 (.clam (.lam (.lam body))) a b c v :=
  ⟨.clos (.lam (.lam body)) [], .clos (.lam body) [a],
    fun env => Eval.clam (.lam (.lam body)) env,
    ⟨.lam (.lam body), [], rfl, Eval.lam (.lam body) [a]⟩,
    .clos body [b, a],
    ⟨.lam body, [a], rfl, Eval.lam body [b, a]⟩,
    ⟨body, [b, a], rfl, h⟩⟩

theorem Eval.app_closed {e x : Expr} {env : List Val} {arg v : Val}
    (he : EvalClosedApp e arg v) (hx : Eval x env arg) : Eval (.app e x) env v := by
  rcases he with ⟨fn, hfn, happ⟩
  exact Eval.app (hfn env) hx happ

theorem Eval.app2_closed {e x y : Expr} {env : List Val} {a b v : Val}
    (he : EvalClosedApp2 e a b v) (hx : Eval x env a) (hy : Eval y env b) :
    Eval (.app2 e x y) env v := by
  rcases he with ⟨fn₁, fn₂, hfn, happ₁, happ₂⟩
  exact Eval.app2 (hfn env) hx hy happ₁ happ₂

theorem Eval.app3_closed {e x y z : Expr} {env : List Val} {a b c v : Val}
    (he : EvalClosedApp3 e a b c v) (hx : Eval x env a) (hy : Eval y env b) (hz : Eval z env c) :
    Eval (.app (.app (.app e x) y) z) env v := by
  rcases he with ⟨fn₁, fn₂, hfn, happ₁, fn₃, happ₂, happ₃⟩
  exact Eval.app (Eval.app (Eval.app (hfn env) hx happ₁) hy happ₂) hz happ₃

theorem SndAppEval.of_pair {vf : Val} {bwd : Expr} {env : List Val} {arg v : Val}
    (hb : Eval bwd (arg :: env) v) :
    SndAppEval (.pair vf (.clos bwd env)) arg v :=
  ⟨vf, .clos bwd env, rfl, bwd, env, rfl, hb⟩

private theorem Steps.natRecLoop_aux (target : Nat) (vstep : Val) (acc : Nat → Val)
    (hstep : ∀ cur, cur < target → ∃ f, AppEval vstep (.nat cur) f ∧ AppEval f (acc cur) (acc (cur + 1))) :
    ∀ (d cur : Nat) (k : Kont), cur + d = target →
      Steps (.apply (.natRecLoop cur target vstep k) (acc cur)) (.apply k (acc target))
  | 0, cur, k, heq => by
    have hct : cur = target := by omega
    subst hct
    exact Steps.single (by simp [Protop.VM.step])
  | d + 1, cur, k, heq => by
    have hlt : cur < target := by omega
    have hne : (cur == target) = false := beq_false_of_ne (by omega)
    rcases hstep cur hlt with ⟨f, ⟨b₁, e₁, rfl, hev₁⟩, ⟨b₂, e₂, hEq, hev₂⟩⟩
    have hfirst : Protop.VM.step (.apply (.natRecLoop cur target (.clos b₁ e₁) k) (acc cur)) =
        .cont (.eval b₁ (.nat cur :: e₁) (.applyToVal (acc cur) (.natRecLoop (cur + 1) target (.clos b₁ e₁) k))) := by
      simp [Protop.VM.step, hne]
    refine Steps.head hfirst ?_
    refine Steps.trans (hev₁ (.applyToVal (acc cur) (.natRecLoop (cur + 1) target (.clos b₁ e₁) k))) ?_
    have hsecond : Protop.VM.step (.apply (.applyToVal (acc cur) (.natRecLoop (cur + 1) target (.clos b₁ e₁) k)) f) =
        .cont (.eval b₂ (acc cur :: e₂) (.natRecLoop (cur + 1) target (.clos b₁ e₁) k)) := by
      subst hEq
      rfl
    refine Steps.head hsecond ?_
    refine Steps.trans (hev₂ (.natRecLoop (cur + 1) target (.clos b₁ e₁) k)) ?_
    exact Steps.natRecLoop_aux target (.clos b₁ e₁) acc hstep d (cur + 1) k (by omega)

theorem Eval.natRec {z s n : Expr} {env : List Val} {vstep : Val} {target : Nat}
    (acc : Nat → Val)
    (hz : Eval z env (acc 0))
    (hs : Eval s env vstep)
    (hn : Eval n env (.nat target))
    (hstep : ∀ cur, cur < target → ∃ f, AppEval vstep (.nat cur) f ∧ AppEval f (acc cur) (acc (cur + 1))) :
    Eval (.natRec z s n) env (acc target) := by
  intro k
  refine Steps.head rfl ?_
  refine Steps.trans (hz (.natRecStep s n env k)) ?_
  refine Steps.head rfl ?_
  refine Steps.trans (hs (.natRecArg (acc 0) n env k)) ?_
  refine Steps.head rfl ?_
  refine Steps.trans (hn (.natRecInit (acc 0) vstep k)) ?_
  refine Steps.head rfl ?_
  exact Steps.natRecLoop_aux target vstep acc hstep target 0 k (Nat.zero_add target)

theorem Eval.natBin (op : NatOp) {a b : Expr} {env : List Val} {m n : Nat}
    (ha : Eval a env (.nat m)) (hb : Eval b env (.nat n)) :
    Eval (.natBin op a b) env (.nat (op.eval m n)) := by
  intro k
  refine Steps.head rfl ?_
  refine Steps.trans (ha (.natBinR op b env k)) ?_
  refine Steps.head rfl ?_
  refine Steps.trans (hb (.natBinDone op (.nat m) k)) ?_
  exact Steps.single rfl

theorem Eval.natSqrt {a : Expr} {env : List Val} {m : Nat}
    (ha : Eval a env (.nat m)) :
    Eval (.natSqrt a) env (.nat (natSqrtVal m)) := by
  intro k
  refine Steps.head rfl ?_
  refine Steps.trans (ha (.natSqrtK k)) ?_
  exact Steps.single rfl

theorem Eval.natBitLen {a : Expr} {env : List Val} {m : Nat}
    (ha : Eval a env (.nat m)) :
    Eval (.natBitLen a) env (.nat (natBitLenVal m)) := by
  intro k
  refine Steps.head rfl ?_
  refine Steps.trans (ha (.natBitLenK k)) ?_
  exact Steps.single rfl

theorem Eval.natIfZeroZ {c a b : Expr} {env : List Val} {v : Val}
    (hc : Eval c env (.nat 0)) (ha : Eval a env v) :
    Eval (.natIfZero c a b) env v := by
  intro k
  refine Steps.head rfl ?_
  refine Steps.trans (hc (.natIfZeroK a b env k)) ?_
  refine Steps.head rfl ?_
  exact ha k

theorem Eval.natIfZeroS {c a b : Expr} {env : List Val} {k0 : Nat} {v : Val}
    (hc : Eval c env (.nat (k0 + 1))) (hb : Eval b env v) :
    Eval (.natIfZero c a b) env v := by
  intro k
  refine Steps.head rfl ?_
  refine Steps.trans (hc (.natIfZeroK a b env k)) ?_
  refine Steps.head rfl ?_
  exact hb k

mutual
  private def stripVal : Val → Val
    | .unit => .unit
    | .nat n => .nat n
    | .pair a b => .pair (stripVal a) (stripVal b)
    | .clos body env => .clos body.stripThunks (stripEnv env)
  private def stripEnv : List Val → List Val
    | [] => []
    | v :: vs => stripVal v :: stripEnv vs
end

private theorem stripEnv_getElem? :
    ∀ (env : List Val) (idx : Nat),
      (stripEnv env)[idx]? = Option.map stripVal env[idx]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: vs, idx + 1 => stripEnv_getElem? vs idx

private def stripKont : Kont → Kont
  | .done => .done
  | .appArg arg env k => .appArg arg.stripThunks (stripEnv env) (stripKont k)
  | .appFn fn k => .appFn (stripVal fn) (stripKont k)
  | .applyToVal arg k => .applyToVal (stripVal arg) (stripKont k)
  | .letBody body env k => .letBody body.stripThunks (stripEnv env) (stripKont k)
  | .pairR rhs env k => .pairR rhs.stripThunks (stripEnv env) (stripKont k)
  | .pairDone lhs k => .pairDone (stripVal lhs) (stripKont k)
  | .fstK k => .fstK (stripKont k)
  | .sndK k => .sndK (stripKont k)
  | .succK k => .succK (stripKont k)
  | .natRecStep s n env k => .natRecStep s.stripThunks n.stripThunks (stripEnv env) (stripKont k)
  | .natRecArg vz n env k => .natRecArg (stripVal vz) n.stripThunks (stripEnv env) (stripKont k)
  | .natRecInit vz vstep k => .natRecInit (stripVal vz) (stripVal vstep) (stripKont k)
  | .natRecLoop cur target vstep k => .natRecLoop cur target (stripVal vstep) (stripKont k)
  | .natBinR op b env k => .natBinR op b.stripThunks (stripEnv env) (stripKont k)
  | .natBinDone op va k => .natBinDone op (stripVal va) (stripKont k)
  | .natSqrtK k => .natSqrtK (stripKont k)
  | .natBitLenK k => .natBitLenK (stripKont k)
  | .natIfZeroK a b env k => .natIfZeroK a.stripThunks b.stripThunks (stripEnv env) (stripKont k)

private def stripState : State → State
  | .eval e env k => .eval e.stripThunks (stripEnv env) (stripKont k)
  | .apply k v => .apply (stripKont k) (stripVal v)

private def peelThunks : Expr → Expr
  | .thunk ⟨f⟩ => peelThunks (f ())
  | e => e

private def isNotThunk : Expr → Prop
  | .thunk _ => False
  | _ => True

private def peelState : State → State
  | .eval e env k => .eval (peelThunks e) env k
  | .apply k v => .apply k v

private def isNotThunkState : State → Prop
  | .eval e _ _ => isNotThunk e
  | .apply _ _ => True

private theorem peelThunks_stripThunks : ∀ (e : Expr),
    (peelThunks e).stripThunks = e.stripThunks
  | .thunk ⟨f⟩ => (peelThunks_stripThunks (f ())).trans (Expr.stripThunks_thunk _).symm
  | .var _ | .lam _ | .clam _ | .app _ _ | .letE _ _ | .unit | .pair _ _
  | .fst _ | .snd _ | .natLit _ | .succ _ | .natRec _ _ _ | .natBin _ _ _
  | .natSqrt _ | .natBitLen _ | .natIfZero _ _ _ => rfl

private theorem peelThunks_isNotThunk : ∀ (e : Expr), isNotThunk (peelThunks e)
  | .thunk ⟨f⟩ => peelThunks_isNotThunk (f ())
  | .var _ | .lam _ | .clam _ | .app _ _ | .letE _ _ | .unit | .pair _ _
  | .fst _ | .snd _ | .natLit _ | .succ _ | .natRec _ _ _ | .natBin _ _ _
  | .natSqrt _ | .natBitLen _ | .natIfZero _ _ _ => trivial

private theorem peelState_stripState (s : State) :
    stripState (peelState s) = stripState s := by
  cases s with
  | eval e env k => simp [peelState, stripState, peelThunks_stripThunks]
  | apply k v => rfl

private theorem peelState_isNotThunk (s : State) : isNotThunkState (peelState s) := by
  cases s with
  | eval e env k => exact peelThunks_isNotThunk e
  | apply k v => trivial

private theorem Steps.peelEval : ∀ (e : Expr) (env : List Val) (k : Kont),
    Steps (.eval e env k) (.eval (peelThunks e) env k)
  | .thunk ⟨f⟩, env, k => Steps.head rfl (Steps.peelEval (f ()) env k)
  | .var _, _, _ | .lam _, _, _ | .clam _, _, _ | .app _ _, _, _ | .letE _ _, _, _
  | .unit, _, _ | .pair _ _, _, _ | .fst _, _, _ | .snd _, _, _ | .natLit _, _, _
  | .succ _, _, _ | .natRec _ _ _, _, _ | .natBin _ _ _, _, _ | .natSqrt _, _, _
  | .natBitLen _, _, _ | .natIfZero _ _ _, _, _ => Steps.refl _

private theorem Steps.peelState (s : State) : Steps s (peelState s) := by
  cases s with
  | eval e env k => exact Steps.peelEval e env k
  | apply k v => exact Steps.refl _

private theorem step_stripState_cont {s₁ s₂ : State}
    (hn : isNotThunkState s₁) (h : Protop.VM.step s₁ = .cont s₂) :
    Protop.VM.step (stripState s₁) = .cont (stripState s₂) := by
  cases s₁ with
  | eval e env k =>
    cases e with
    | thunk _ => exact False.elim hn
    | var idx =>
      simp only [stripState, Expr.stripThunks, Protop.VM.step, lookupEnv_eq_getElem?, stripEnv_getElem?] at h ⊢
      cases hget : env[idx]? with
      | none => simp [hget] at h
      | some v =>
        simp [hget] at h
        subst h
        rfl
    | lam _ | clam _ | app _ _ | letE _ _ | unit | pair _ _
    | fst _ | snd _ | natLit _ | succ _ | natRec _ _ _
    | natBin _ _ _ | natSqrt _ | natBitLen _ | natIfZero _ _ _ =>
      simp only [stripState, Expr.stripThunks, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
  | apply k v =>
    cases k with
    | done => simp [Protop.VM.step] at h
    | appArg _ _ _ | letBody _ _ _ | pairR _ _ _ | pairDone _ _
    | natRecStep _ _ _ _ | natRecArg _ _ _ _ | natBinR _ _ _ _ =>
      simp only [stripState, stripKont, Protop.VM.step] at h ⊢
      injection h with hs
      subst hs
      rfl
    | appFn fn _ =>
      cases fn with
      | clos _ _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | nat _ | pair _ _ => simp [Protop.VM.step] at h
    | applyToVal _ _ =>
      cases v with
      | clos _ _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | nat _ | pair _ _ => simp [Protop.VM.step] at h
    | fstK _ | sndK _ =>
      cases v with
      | pair _ _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | nat _ | clos _ _ => simp [Protop.VM.step] at h
    | succK _ | natSqrtK _ | natBitLenK _ =>
      cases v with
      | nat _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
    | natRecInit _ _ _ =>
      cases v with
      | nat _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
        injection h with hs
        subst hs
        rfl
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
    | natRecLoop cur target vstep k' =>
      by_cases heq : (cur == target) = true
      · simp only [stripState, stripKont, Protop.VM.step, heq, ↓reduceIte] at h ⊢
        injection h with hs
        subst hs
        rfl
      · have heq' : (cur == target) = false := Bool.eq_false_iff.mpr heq
        cases vstep with
        | clos _ _ =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step, heq', Bool.false_eq_true, ↓reduceIte] at h ⊢
          injection h with hs
          subst hs
          rfl
        | unit | nat _ | pair _ _ => simp [Protop.VM.step, heq'] at h
    | natBinDone _ va _ =>
      cases va with
      | nat _ =>
        cases v with
        | nat _ =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
          injection h with hs
          subst hs
          rfl
        | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h
    | natIfZeroK _ _ _ _ =>
      cases v with
      | nat n =>
        cases n with
        | zero =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
          injection h with hs
          subst hs
          rfl
        | succ _ =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step] at h ⊢
          injection h with hs
          subst hs
          rfl
      | unit | pair _ _ | clos _ _ => simp [Protop.VM.step] at h

private theorem step_of_stripState_cont {s₁ t : State}
    (hn : isNotThunkState s₁) (h : Protop.VM.step (stripState s₁) = .cont t) :
    ∃ s₂, Protop.VM.step s₁ = .cont s₂ ∧ stripState s₂ = t := by
  cases s₁ with
  | eval e env k =>
    cases e with
    | thunk _ => exact False.elim hn
    | var idx =>
      simp only [stripState, Expr.stripThunks, Protop.VM.step, lookupEnv_eq_getElem?, stripEnv_getElem?] at h
      cases hget : env[idx]? with
      | none => simp [hget] at h
      | some v =>
        simp [hget] at h
        refine ⟨.apply k v, ?_, ?_⟩
        · simp [Protop.VM.step, lookupEnv_eq_getElem?, hget]
        · exact h
    | lam _ | clam _ | app _ _ | letE _ _ | unit | pair _ _
    | fst _ | snd _ | natLit _ | succ _ | natRec _ _ _
    | natBin _ _ _ | natSqrt _ | natBitLen _ | natIfZero _ _ _ =>
      simp only [stripState, Expr.stripThunks, Protop.VM.step] at h
      injection h with ht
      exact ⟨_, rfl, ht⟩
  | apply k v =>
    cases k with
    | done => simp [stripState, stripKont, Protop.VM.step] at h
    | appArg _ _ _ | letBody _ _ _ | pairR _ _ _ | pairDone _ _
    | natRecStep _ _ _ _ | natRecArg _ _ _ _ | natBinR _ _ _ _ =>
      simp only [stripState, stripKont, Protop.VM.step] at h
      injection h with ht
      exact ⟨_, rfl, ht⟩
    | appFn fn _ =>
      cases fn with
      | clos _ _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
        injection h with ht
        exact ⟨_, rfl, ht⟩
      | unit | nat _ | pair _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
    | applyToVal _ _ =>
      cases v with
      | clos _ _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
        injection h with ht
        exact ⟨_, rfl, ht⟩
      | unit | nat _ | pair _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
    | fstK _ | sndK _ =>
      cases v with
      | pair _ _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
        injection h with ht
        exact ⟨_, rfl, ht⟩
      | unit | nat _ | clos _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
    | succK _ | natSqrtK _ | natBitLenK _ =>
      cases v with
      | nat _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
        injection h with ht
        exact ⟨_, rfl, ht⟩
      | unit | pair _ _ | clos _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
    | natRecInit _ _ _ =>
      cases v with
      | nat _ =>
        simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
        injection h with ht
        exact ⟨_, rfl, ht⟩
      | unit | pair _ _ | clos _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
    | natRecLoop cur target vstep k' =>
      by_cases heq : (cur == target) = true
      · simp only [stripState, stripKont, Protop.VM.step, heq, ↓reduceIte] at h
        injection h with ht
        exact ⟨.apply k' v, by simp [Protop.VM.step, heq], ht⟩
      · have heq' : (cur == target) = false := Bool.eq_false_iff.mpr heq
        cases vstep with
        | clos body cenv =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step, heq', Bool.false_eq_true, ↓reduceIte] at h
          injection h with ht
          exact ⟨.eval body (Val.nat cur :: cenv) (.applyToVal v (.natRecLoop (cur + 1) target (.clos body cenv) k')),
            by simp [Protop.VM.step, heq'], ht⟩
        | unit | nat _ | pair _ _ =>
          simp [stripState, stripKont, stripVal, Protop.VM.step, heq'] at h
    | natBinDone _ va _ =>
      cases va with
      | nat _ =>
        cases v with
        | nat _ =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
          injection h with ht
          exact ⟨_, rfl, ht⟩
        | unit | pair _ _ | clos _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
      | unit | pair _ _ | clos _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h
    | natIfZeroK _ _ _ _ =>
      cases v with
      | nat n =>
        cases n with
        | zero =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
          injection h with ht
          exact ⟨_, rfl, ht⟩
        | succ _ =>
          simp only [stripState, stripKont, stripVal, Protop.VM.step] at h
          injection h with ht
          exact ⟨_, rfl, ht⟩
      | unit | pair _ _ | clos _ _ => simp [stripState, stripKont, stripVal, Protop.VM.step] at h

private theorem StepsN.to_stripState :
    ∀ {n : Nat} {s₁ : State} {v : Val},
      StepsN n s₁ (.apply .done v) →
      Steps (stripState s₁) (.apply .done (stripVal v))
  | 0, _, _, .zero _ => Steps.refl _
  | _ + 1, s₁, _, .step hstep hrest => by
    cases s₁ with
    | eval e env k =>
      cases e with
      | thunk t =>
        simp only [Protop.VM.step] at hstep
        injection hstep with hs
        subst hs
        have hsame : stripState (.eval (.thunk t) env k) = stripState (.eval t.get env k) := by
          simp only [stripState, Expr.stripThunks_thunk]
        rw [hsame]
        exact StepsN.to_stripState hrest
      | var _ | lam _ | clam _ | app _ _ | letE _ _ | unit | pair _ _
      | fst _ | snd _ | natLit _ | succ _ | natRec _ _ _
      | natBin _ _ _ | natSqrt _ | natBitLen _ | natIfZero _ _ _ =>
        exact Steps.head (step_stripState_cont (by trivial) hstep) (StepsN.to_stripState hrest)
    | apply _ _ =>
      exact Steps.head (step_stripState_cont (by trivial) hstep) (StepsN.to_stripState hrest)

theorem Steps.to_stripState {s₁ : State} {v : Val}
    (h : Steps s₁ (.apply .done v)) :
    Steps (stripState s₁) (.apply .done (stripVal v)) :=
  let ⟨_, hn⟩ := h
  StepsN.to_stripState hn

private theorem peelState_done_inv {s : State} {v : Val}
    (h : stripState (peelState s) = .apply .done v) :
    ∃ w, peelState s = .apply .done w ∧ stripVal w = v := by
  cases hs : peelState s with
  | eval _ _ _ => simp [hs, stripState] at h
  | apply k w =>
    cases k with
    | done =>
      simp [hs, stripState, stripKont] at h
      exact ⟨w, rfl, h⟩
    | _ => simp [hs, stripState, stripKont] at h

private theorem StepsN.of_stripState_aux :
    ∀ {n : Nat} {s₁ t : State} {v : Val},
      stripState s₁ = t →
      StepsN n t (.apply .done v) →
      ∃ w, Steps s₁ (.apply .done w) ∧ stripVal w = v
  | 0, s₁, _, _, hEq, .zero _ => by
    have hPeel : stripState (peelState s₁) = .apply .done _ :=
      (peelState_stripState s₁).trans hEq
    rcases peelState_done_inv hPeel with ⟨w, hpw, hw⟩
    refine ⟨w, ?_, hw⟩
    rw [← hpw]
    exact Steps.peelState s₁
  | _ + 1, s₁, _, _, hEq, .step (s₂ := s₂') hstep hrest => by
    have hstep' : Protop.VM.step (stripState (peelState s₁)) = .cont s₂' := by
      rw [peelState_stripState, hEq]
      exact hstep
    rcases step_of_stripState_cont (peelState_isNotThunk s₁) hstep' with ⟨s₂, hs₁₂, hstrip⟩
    rcases StepsN.of_stripState_aux hstrip hrest with ⟨w, hwSteps, hwEq⟩
    exact ⟨w, Steps.trans (Steps.peelState s₁) (Steps.head hs₁₂ hwSteps), hwEq⟩

theorem Steps.of_stripState {s₁ : State} {v : Val}
    (h : Steps (stripState s₁) (.apply .done v)) :
    ∃ w, Steps s₁ (.apply .done w) ∧ stripVal w = v :=
  let ⟨_, hn⟩ := h
  StepsN.of_stripState_aux rfl hn

theorem EvalClosedApp.to_evalNat {pt : Ob.top ⟶ Ob.nat} {n : Nat}
    (h : EvalClosedApp (compileRawMor false pt.raw) .unit (.nat n)) :
    ∃ fuel, evalNat fuel pt = .ok n := by
  have hev : Eval (.app (compileRawMor false pt.raw) .unit) [] (.nat n) :=
    Eval.app_closed h (Eval.unit [])
  have hStrip : Steps (stripState (.eval (.app (compileMor pt) .unit) [] .done)) (.apply .done (.nat n)) := by
    simp only [stripState, Expr.stripThunks, compileMor_eq pt, stripEnv, stripKont]
    exact hev .done
  rcases Steps.of_stripState hStrip with ⟨w, hwSteps, hwEq⟩
  cases w with
  | nat m =>
    simp only [stripVal] at hwEq
    injection hwEq with hm
    subst hm
    rcases Steps.to_evalFuel hwSteps with ⟨fuel, hfuel⟩
    refine ⟨fuel, ?_⟩
    simp only [evalNat, evalNatWithSteps]
    simp only [evalFuel] at hfuel
    cases hr : runFuel fuel (.app (compileMor pt) .unit) with
    | error err => simp [hr] at hfuel
    | ok p =>
      simp [hr] at hfuel
      rcases p with ⟨v, steps⟩
      dsimp at hfuel
      subst hfuel
      rfl
  | unit | pair _ _ | clos _ _ => simp [stripVal] at hwEq

theorem evalNat_to_EvalClosedApp {pt : Ob.top ⟶ Ob.nat} {fuel n : Nat}
    (h : evalNat fuel pt = .ok n) :
    Eval (.app (compileRawMor false pt.raw) .unit) [] (.nat n) := by
  simp only [evalNat, evalNatWithSteps] at h
  cases hr : runFuel fuel (.app (compileMor pt) .unit) with
  | error err => simp [hr] at h
  | ok p =>
    rcases p with ⟨v, steps⟩
    simp [hr] at h
    cases v <;> simp at h
    subst h
    have hStrip := Steps.to_stripState (runLoop_to_Steps hr)
    simp only [stripState, Expr.stripThunks, compileMor_eq pt, stripEnv, stripKont, stripVal] at hStrip
    exact Steps.done_to_Eval hStrip

end Protop.Eff
