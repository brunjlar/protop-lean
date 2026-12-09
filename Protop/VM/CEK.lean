set_option relaxedAutoImplicit false

namespace Protop.VM

inductive NatOp : Type where
  | add    : NatOp
  | mul    : NatOp
  | sub    : NatOp
  | div    : NatOp
  | mod    : NatOp
  | eqBool : NatOp
  deriving Repr, BEq

def NatOp.eval : NatOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .sub, a, b => a - b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .eqBool, a, b => if a == b then 1 else 0

def natSqrtBits (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r =>
    let cand := r + (1 <<< k)
    if cand * cand ≤ n then natSqrtBits n k cand else natSqrtBits n k r

def natSqrtVal (n : Nat) : Nat :=
  natSqrtBits n (n.log2 / 2 + 1) 0

def natBitLenVal (n : Nat) : Nat :=
  if n = 0 then 0 else n.log2 + 1

inductive Expr : Type where
  | var       : Nat → Expr
  | lam       : Expr → Expr
  | clam      : Expr → Expr
  | app       : Expr → Expr → Expr
  | letE      : Expr → Expr → Expr
  | unit      : Expr
  | pair      : Expr → Expr → Expr
  | fst       : Expr → Expr
  | snd       : Expr → Expr
  | natLit    : Nat → Expr
  | succ      : Expr → Expr
  | natRec    : Expr → Expr → Expr → Expr
  | natBin    : NatOp → Expr → Expr → Expr
  | natSqrt   : Expr → Expr
  | natBitLen : Expr → Expr
  | natIfZero : Expr → Expr → Expr → Expr
  | thunk     : Thunk Expr → Expr

namespace Expr

def app2 (f a b : Expr) : Expr :=
  .app (.app f a) b

def tuple3 (a b c : Expr) : Expr :=
  .pair a (.pair b c)

def fst3 (e : Expr) : Expr :=
  .fst e

def snd3 (e : Expr) : Expr :=
  .fst (.snd e)

def thd3 (e : Expr) : Expr :=
  .snd (.snd e)

def tuple4 (a b c d : Expr) : Expr :=
  .pair a (.pair b (.pair c d))

def fst4 (e : Expr) : Expr :=
  .fst e

def snd4 (e : Expr) : Expr :=
  .fst (.snd e)

def thd4 (e : Expr) : Expr :=
  .fst (.snd (.snd e))

def fth4 (e : Expr) : Expr :=
  .snd (.snd (.snd e))

def isClosedAt (depth : Nat) : Expr → Bool
  | .var i => i < depth
  | .lam body => body.isClosedAt (depth + 1)
  | .clam body => body.isClosedAt 1
  | .app f x => f.isClosedAt depth && x.isClosedAt depth
  | .letE rhs body => rhs.isClosedAt depth && body.isClosedAt (depth + 1)
  | .unit => true
  | .pair a b => a.isClosedAt depth && b.isClosedAt depth
  | .fst p => p.isClosedAt depth
  | .snd p => p.isClosedAt depth
  | .natLit _ => true
  | .succ e => e.isClosedAt depth
  | .natRec z s n => z.isClosedAt depth && s.isClosedAt depth && n.isClosedAt depth
  | .natBin _ a b => a.isClosedAt depth && b.isClosedAt depth
  | .natSqrt e => e.isClosedAt depth
  | .natBitLen e => e.isClosedAt depth
  | .natIfZero c a b => c.isClosedAt depth && a.isClosedAt depth && b.isClosedAt depth
  | .thunk ⟨f⟩ => (f ()).isClosedAt depth

def isClosed (e : Expr) : Bool :=
  e.isClosedAt 0

def stripThunks : Expr → Expr
  | .var i => .var i
  | .lam b => .lam b.stripThunks
  | .clam b => .clam b.stripThunks
  | .app f x => .app f.stripThunks x.stripThunks
  | .letE r b => .letE r.stripThunks b.stripThunks
  | .unit => .unit
  | .pair a b => .pair a.stripThunks b.stripThunks
  | .fst p => .fst p.stripThunks
  | .snd p => .snd p.stripThunks
  | .natLit n => .natLit n
  | .succ e => .succ e.stripThunks
  | .natRec z s n => .natRec z.stripThunks s.stripThunks n.stripThunks
  | .natBin op a b => .natBin op a.stripThunks b.stripThunks
  | .natSqrt e => .natSqrt e.stripThunks
  | .natBitLen e => .natBitLen e.stripThunks
  | .natIfZero c a b => .natIfZero c.stripThunks a.stripThunks b.stripThunks
  | .thunk ⟨f⟩ => (f ()).stripThunks

theorem stripThunks_thunk (t : Thunk Expr) :
    (Expr.thunk t).stripThunks = t.get.stripThunks := by
  cases t with
  | mk f => rfl

private theorem bool_and_congr' {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (a₁ && b₁) = (a₂ && b₂) :=
  congr (congrArg Bool.and ha) hb

theorem isClosedAt_stripThunks :
    ∀ (e : Expr) (k : Nat), e.stripThunks.isClosedAt k = e.isClosedAt k
  | .var _, _ => rfl
  | .lam b, k => isClosedAt_stripThunks b (k + 1)
  | .clam b, _ => isClosedAt_stripThunks b 1
  | .app f x, k => bool_and_congr' (isClosedAt_stripThunks f k) (isClosedAt_stripThunks x k)
  | .letE r b, k => bool_and_congr' (isClosedAt_stripThunks r k) (isClosedAt_stripThunks b (k + 1))
  | .unit, _ => rfl
  | .pair a b, k => bool_and_congr' (isClosedAt_stripThunks a k) (isClosedAt_stripThunks b k)
  | .fst p, k => isClosedAt_stripThunks p k
  | .snd p, k => isClosedAt_stripThunks p k
  | .natLit _, _ => rfl
  | .succ e, k => isClosedAt_stripThunks e k
  | .natRec z s n, k =>
    bool_and_congr'
      (bool_and_congr' (isClosedAt_stripThunks z k) (isClosedAt_stripThunks s k))
      (isClosedAt_stripThunks n k)
  | .natBin _ a b, k => bool_and_congr' (isClosedAt_stripThunks a k) (isClosedAt_stripThunks b k)
  | .natSqrt e, k => isClosedAt_stripThunks e k
  | .natBitLen e, k => isClosedAt_stripThunks e k
  | .natIfZero c a b, k =>
    bool_and_congr'
      (bool_and_congr' (isClosedAt_stripThunks c k) (isClosedAt_stripThunks a k))
      (isClosedAt_stripThunks b k)
  | .thunk ⟨f⟩, k => isClosedAt_stripThunks (f ()) k

end Expr

inductive Val : Type where
  | unit : Val
  | nat  : Nat → Val
  | pair : Val → Val → Val
  | clos : Expr → List Val → Val

namespace Val

def tuple3 (a b c : Val) : Val :=
  .pair a (.pair b c)

def tuple4 (a b c d : Val) : Val :=
  .pair a (.pair b (.pair c d))

def asNat? : Val → Option Nat
  | .nat n => some n
  | _ => none

def toString : Val → String
  | .unit => "()"
  | .nat n => ToString.toString n
  | .pair a b => s!"({a.toString}, {b.toString})"
  | .clos _ _ => "<closure>"

end Val

instance : ToString Val where
  toString := Val.toString

inductive Kont : Type where
  | done       : Kont
  | appArg     : Expr → List Val → Kont → Kont
  | appFn      : Val → Kont → Kont
  | applyToVal : Val → Kont → Kont
  | letBody    : Expr → List Val → Kont → Kont
  | pairR      : Expr → List Val → Kont → Kont
  | pairDone   : Val → Kont → Kont
  | fstK       : Kont → Kont
  | sndK       : Kont → Kont
  | succK      : Kont → Kont
  | natRecStep : Expr → Expr → List Val → Kont → Kont
  | natRecArg  : Val → Expr → List Val → Kont → Kont
  | natRecInit : Val → Val → Kont → Kont
  | natRecLoop : Nat → Nat → Val → Kont → Kont
  | natBinR    : NatOp → Expr → List Val → Kont → Kont
  | natBinDone : NatOp → Val → Kont → Kont
  | natSqrtK   : Kont → Kont
  | natBitLenK : Kont → Kont
  | natIfZeroK : Expr → Expr → List Val → Kont → Kont

inductive EvalError : Type where
  | outOfFuel  : EvalError
  | unboundVar : Nat → EvalError
  | typeError  : String → EvalError
  deriving Repr, BEq, DecidableEq

instance : ToString EvalError where
  toString
    | .outOfFuel => "out of fuel"
    | .unboundVar idx => s!"unbound variable {idx}"
    | .typeError msg => s!"type error: {msg}"

inductive State : Type where
  | eval  : Expr → List Val → Kont → State
  | apply : Kont → Val → State

inductive StepResult : Type where
  | cont : State → StepResult
  | done : Val → StepResult
  | err  : EvalError → StepResult

def lookupEnv : List Val → Nat → Option Val
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: vs, n + 1 => lookupEnv vs n

def step : State → StepResult
  | .eval e env k =>
    match e with
    | .var idx =>
      match lookupEnv env idx with
      | some v => .cont (.apply k v)
      | none => .err (.unboundVar idx)
    | .lam body => .cont (.apply k (.clos body env))
    | .clam body => .cont (.apply k (.clos body []))
    | .app f arg => .cont (.eval f env (.appArg arg env k))
    | .letE rhs body => .cont (.eval rhs env (.letBody body env k))
    | .unit => .cont (.apply k .unit)
    | .pair a b => .cont (.eval a env (.pairR b env k))
    | .fst p => .cont (.eval p env (.fstK k))
    | .snd p => .cont (.eval p env (.sndK k))
    | .natLit n => .cont (.apply k (.nat n))
    | .succ x => .cont (.eval x env (.succK k))
    | .natRec z s n => .cont (.eval z env (.natRecStep s n env k))
    | .natBin op a b => .cont (.eval a env (.natBinR op b env k))
    | .natSqrt a => .cont (.eval a env (.natSqrtK k))
    | .natBitLen a => .cont (.eval a env (.natBitLenK k))
    | .natIfZero c a b => .cont (.eval c env (.natIfZeroK a b env k))
    | .thunk t => .cont (.eval t.get env k)
  | .apply k v =>
    match k with
    | .done => .done v
    | .appArg arg env k' => .cont (.eval arg env (.appFn v k'))
    | .appFn fn k' =>
      match fn with
      | .clos body cenv => .cont (.eval body (v :: cenv) k')
      | .unit | .nat _ | .pair _ _ => .err (.typeError "expected closure in application")
    | .applyToVal arg k' =>
      match v with
      | .clos body cenv => .cont (.eval body (arg :: cenv) k')
      | .unit | .nat _ | .pair _ _ => .err (.typeError "expected closure in applyToVal")
    | .letBody body env k' => .cont (.eval body (v :: env) k')
    | .pairR rhs env k' => .cont (.eval rhs env (.pairDone v k'))
    | .pairDone lhs k' => .cont (.apply k' (.pair lhs v))
    | .fstK k' =>
      match v with
      | .pair a _ => .cont (.apply k' a)
      | .unit | .nat _ | .clos _ _ => .err (.typeError "expected pair in fst")
    | .sndK k' =>
      match v with
      | .pair _ b => .cont (.apply k' b)
      | .unit | .nat _ | .clos _ _ => .err (.typeError "expected pair in snd")
    | .succK k' =>
      match v with
      | .nat n => .cont (.apply k' (.nat (n + 1)))
      | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat in succ")
    | .natRecStep s n env k' => .cont (.eval s env (.natRecArg v n env k'))
    | .natRecArg vz n env k' => .cont (.eval n env (.natRecInit vz v k'))
    | .natRecInit vz vstep k' =>
      match v with
      | .nat target => .cont (.apply (.natRecLoop 0 target vstep k') vz)
      | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat target in natRec")
    | .natRecLoop cur target vstep k' =>
      if cur == target then
        .cont (.apply k' v)
      else
        match vstep with
        | .clos body cenv =>
          .cont (.eval body (.nat cur :: cenv) (.applyToVal v (.natRecLoop (cur + 1) target vstep k')))
        | .unit | .nat _ | .pair _ _ => .err (.typeError "expected closure for step in natRec")
    | .natBinR op b env k' => .cont (.eval b env (.natBinDone op v k'))
    | .natBinDone op va k' =>
      match va with
      | .nat m =>
        match v with
        | .nat n => .cont (.apply k' (.nat (op.eval m n)))
        | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat rhs in natBin")
      | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat lhs in natBin")
    | .natSqrtK k' =>
      match v with
      | .nat m => .cont (.apply k' (.nat (natSqrtVal m)))
      | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat in natSqrt")
    | .natBitLenK k' =>
      match v with
      | .nat m => .cont (.apply k' (.nat (natBitLenVal m)))
      | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat in natBitLen")
    | .natIfZeroK a b env k' =>
      match v with
      | .nat 0 => .cont (.eval a env k')
      | .nat (_ + 1) => .cont (.eval b env k')
      | .unit | .pair _ _ | .clos _ _ => .err (.typeError "expected nat in natIfZero")

def runLoop : Nat → Nat → State → Except EvalError (Val × Nat)
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, steps, s =>
    match step s with
    | .cont s' => runLoop fuel (steps + 1) s'
    | .done v => .ok (v, steps + 1)
    | .err e => .error e

def runFuel (fuel : Nat) (e : Expr) : Except EvalError (Val × Nat) :=
  runLoop fuel 0 (.eval e [] .done)

def evalFuel (fuel : Nat) (e : Expr) : Except EvalError Val :=
  match runFuel fuel e with
  | .ok (v, _) => .ok v
  | .error e => .error e

end Protop.VM
