import Protop.Raw
import Protop.VM.CEK

set_option relaxedAutoImplicit false

namespace Protop.VM

-- ============================================================
-- Raw Combinators & Accelerated NatArith Patterns
-- ============================================================

def prodRaw (X Y : RawOb) : RawOb :=
  .fib X Y .top (.bang X) (.bang Y)

def fstRaw (X Y : RawOb) : RawMor :=
  .pi1 X Y .top (.bang X) (.bang Y)

def sndRaw (X Y : RawOb) : RawMor :=
  .pi2 X Y .top (.bang X) (.bang Y)

def pairRaw (Z X Y : RawOb) (u v : RawMor) : RawMor :=
  .fib X Y .top Z (.bang X) (.bang Y) u v
    (.term Z (.comp Z X .top (.bang X) u) (.comp Z Y .top (.bang Y) v))

def uncurryRaw (X Y Z : RawOb) (g : RawMor) : RawMor :=
  .comp (prodRaw Z X) (prodRaw (.exp Y X) X) Y (.eval X Y)
    (pairRaw (prodRaw Z X) (.exp Y X) X
      (.comp (prodRaw Z X) Z (.exp Y X) g (fstRaw Z X))
      (sndRaw Z X))

def numeralRaw : Nat → RawMor
  | 0 => .zero
  | n + 1 => .comp .top .nat .nat .suc (numeralRaw n)

def addCurriedRaw : RawMor :=
  .natRec (.exp .nat .nat)
    (.curry .nat .nat .top (sndRaw .top .nat))
    (.curry .nat .nat (.exp .nat .nat)
      (.comp (prodRaw (.exp .nat .nat) .nat) .nat .nat .suc (.eval .nat .nat)))

def addRaw : RawMor :=
  uncurryRaw .nat .nat .nat addCurriedRaw

def mulCurriedRaw : RawMor :=
  .natRec (.exp .nat .nat)
    (.curry .nat .nat .top
      (.comp (prodRaw .top .nat) .top .nat .zero (fstRaw .top .nat)))
    (.curry .nat .nat (.exp .nat .nat)
      (.comp (prodRaw (.exp .nat .nat) .nat) (prodRaw .nat .nat) .nat addRaw
        (pairRaw (prodRaw (.exp .nat .nat) .nat) .nat .nat
          (.eval .nat .nat) (sndRaw (.exp .nat .nat) .nat))))

def mulRaw : RawMor :=
  uncurryRaw .nat .nat .nat mulCurriedRaw

def stepPredRaw : RawMor :=
  pairRaw (prodRaw .nat .nat) .nat .nat
    (sndRaw .nat .nat)
    (.comp (prodRaw .nat .nat) .nat .nat .suc (sndRaw .nat .nat))

def predPairRaw : RawMor :=
  .natRec (prodRaw .nat .nat) (pairRaw .top .nat .nat .zero .zero) stepPredRaw

def predRawRaw : RawMor :=
  .comp .nat (prodRaw .nat .nat) .nat (fstRaw .nat .nat) predPairRaw

def monusRevCurriedRaw : RawMor :=
  .natRec (.exp .nat .nat)
    (.curry .nat .nat .top (sndRaw .top .nat))
    (.curry .nat .nat (.exp .nat .nat)
      (.comp (prodRaw (.exp .nat .nat) .nat) .nat .nat predRawRaw (.eval .nat .nat)))

def monusRevRaw : RawMor :=
  uncurryRaw .nat .nat .nat monusRevCurriedRaw

def monusRaw : RawMor :=
  .comp (prodRaw .nat .nat) (prodRaw .nat .nat) .nat monusRevRaw
    (pairRaw (prodRaw .nat .nat) .nat .nat (sndRaw .nat .nat) (fstRaw .nat .nat))

def condNatCurriedRaw : RawMor :=
  let pairNat := prodRaw .nat .nat
  .natRec (.exp .nat pairNat)
    (.curry pairNat .nat .top
      (.comp (prodRaw .top pairNat) pairNat .nat (fstRaw .nat .nat) (sndRaw .top pairNat)))
    (.curry pairNat .nat (.exp .nat pairNat)
      (.comp (prodRaw (.exp .nat pairNat) pairNat) pairNat .nat
        (sndRaw .nat .nat) (sndRaw (.exp .nat pairNat) pairNat)))

def condNatRaw : RawMor :=
  uncurryRaw (prodRaw .nat .nat) .nat .nat condNatCurriedRaw

def eqBoolNatRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let swapMonus := .comp nn nn .nat monusRaw
    (pairRaw nn .nat .nat (sndRaw .nat .nat) (fstRaw .nat .nat))
  .comp nn (prodRaw .nat nn) .nat condNatRaw
    (pairRaw nn .nat nn
      (.comp nn nn .nat addRaw (pairRaw nn .nat .nat monusRaw swapMonus))
      (.comp nn .top nn (pairRaw .top .nat .nat (numeralRaw 1) .zero) (.bang nn)))

def divModSuccCurriedRaw : RawMor :=
  let pairNat := prodRaw .nat .nat
  let expPair := .exp pairNat .nat
  let zCurry : RawMor :=
    .curry .nat pairNat .top
      (.comp (prodRaw .top .nat) .top pairNat (pairRaw .top .nat .nat .zero .zero)
        (.bang (prodRaw .top .nat)))
  let Γ := prodRaw expPair .nat
  let q : RawMor := .comp Γ pairNat .nat (fstRaw .nat .nat) (.eval .nat pairNat)
  let r : RawMor := .comp Γ pairNat .nat (sndRaw .nat .nat) (.eval .nat pairNat)
  let d' : RawMor := sndRaw expPair .nat
  let atWrap : RawMor := .comp Γ pairNat .nat monusRaw (pairRaw Γ .nat .nat d' r)
  let nextQ : RawMor :=
    .comp Γ (prodRaw .nat pairNat) .nat condNatRaw
      (pairRaw Γ .nat pairNat atWrap (pairRaw Γ .nat .nat (.comp Γ .nat .nat .suc q) q))
  let nextR : RawMor :=
    .comp Γ (prodRaw .nat pairNat) .nat condNatRaw
      (pairRaw Γ .nat pairNat atWrap
        (pairRaw Γ .nat .nat (.comp Γ .top .nat .zero (.bang Γ)) (.comp Γ .nat .nat .suc r)))
  let sCurry : RawMor := .curry .nat pairNat expPair (pairRaw Γ .nat .nat nextQ nextR)
  .natRec expPair zCurry sCurry

def divModSuccRaw : RawMor :=
  uncurryRaw .nat (prodRaw .nat .nat) .nat divModSuccCurriedRaw

def natDivRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let dm := .comp nn nn nn divModSuccRaw
    (pairRaw nn .nat .nat (fstRaw .nat .nat) (.comp nn .nat .nat predRawRaw (sndRaw .nat .nat)))
  .comp nn (prodRaw .nat nn) .nat condNatRaw
    (pairRaw nn .nat nn (sndRaw .nat .nat)
      (pairRaw nn .nat .nat (.comp nn .top .nat .zero (.bang nn)) (.comp nn nn .nat (fstRaw .nat .nat) dm)))

def natModRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let dm := .comp nn nn nn divModSuccRaw
    (pairRaw nn .nat .nat (fstRaw .nat .nat) (.comp nn .nat .nat predRawRaw (sndRaw .nat .nat)))
  .comp nn (prodRaw .nat nn) .nat condNatRaw
    (pairRaw nn .nat nn (sndRaw .nat .nat)
      (pairRaw nn .nat .nat (fstRaw .nat .nat) (.comp nn nn .nat (sndRaw .nat .nat) dm)))

def stepSqrtRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let k1 := .comp nn .nat .nat .suc (fstRaw .nat .nat)
  let r1 := .comp nn .nat .nat .suc (sndRaw .nat .nat)
  let tooBig := .comp nn nn .nat monusRaw
    (pairRaw nn .nat .nat (.comp nn nn .nat mulRaw (pairRaw nn .nat .nat r1 r1)) k1)
  let nextR := .comp nn (prodRaw .nat nn) .nat condNatRaw
    (pairRaw nn .nat nn tooBig (pairRaw nn .nat .nat r1 (sndRaw .nat .nat)))
  pairRaw nn .nat .nat k1 nextR

def sqrtPairRaw : RawMor :=
  .natRec (prodRaw .nat .nat) (pairRaw .top .nat .nat .zero .zero) stepSqrtRaw

def isqrtRaw : RawMor :=
  .comp .nat (prodRaw .nat .nat) .nat (sndRaw .nat .nat) sqrtPairRaw

def expBoundStepRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let nnp := prodRaw .nat nn
  let k := fstRaw .nat nn
  let i := .comp nnp nn .nat (fstRaw .nat .nat) (sndRaw .nat nn)
  let p := .comp nnp nn .nat (sndRaw .nat .nat) (sndRaw .nat nn)
  let sucI := .comp nnp .nat .nat .suc (.comp nnp .nat .nat .suc i)
  let c := .comp nnp nn .nat monusRaw (pairRaw nnp .nat .nat sucI p)
  let nextK := .comp nnp (prodRaw .nat nn) .nat condNatRaw
    (pairRaw nnp .nat nn c (pairRaw nnp .nat .nat k (.comp nnp .nat .nat .suc k)))
  let nextP := .comp nnp (prodRaw .nat nn) .nat condNatRaw
    (pairRaw nnp .nat nn c (pairRaw nnp .nat .nat p (.comp nnp nn .nat addRaw (pairRaw nnp .nat .nat p p))))
  pairRaw nnp .nat nn nextK (pairRaw nnp .nat .nat (.comp nnp .nat .nat .suc i) nextP)

def expBoundTripRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let nnp := prodRaw .nat nn
  .natRec nnp (pairRaw .top .nat nn .zero (pairRaw .top .nat .nat .zero (numeralRaw 1))) expBoundStepRaw

def expBoundLinRaw : RawMor :=
  let nn := prodRaw .nat .nat
  let nnp := prodRaw .nat nn
  .comp .nat nnp .nat (fstRaw .nat nn) expBoundTripRaw

-- ============================================================
-- Core PER Realizer Operations & Raw Compilation
-- ============================================================

structure PerOps : Type where
  sym    : Expr
  trans  : Expr
  dom    : Expr
  cod    : Expr
  lazyEq : Expr

def perOps : RawOb → PerOps
  | .top =>
    { sym    := .clam .unit
    , trans  := .clam (.lam .unit)
    , dom    := .clam .unit
    , cod    := .clam .unit
    , lazyEq := .clam (.lam (.lam .unit)) }
  | .nat =>
    { sym    := .clam (.var 0)
    , trans  := .clam (.lam (.var 1))
    , dom    := .clam (.var 0)
    , cod    := .clam (.var 0)
    , lazyEq := .clam (.lam (.lam (.var 2))) }
  | .omega =>
    { sym := .clam (.pair (.snd (.var 0)) (.fst (.var 0)))
    , trans :=
        .clam (.lam (.pair
          (.lam (.app (.fst (.var 1)) (.app (.fst (.var 2)) (.var 0))))
          (.lam (.app (.snd (.var 2)) (.app (.snd (.var 1)) (.var 0))))))
    , dom := .clam (.pair (.clam (.var 0)) (.clam (.var 0)))
    , cod := .clam (.pair (.clam (.var 0)) (.clam (.var 0)))
    , lazyEq :=
        .clam (.lam (.lam
          (.pair
            (.lam (.app (.fst (.app (.var 1) .unit)) (.var 0)))
            (.lam (.app (.snd (.app (.var 1) .unit)) (.var 0)))))) }
  | .fib X Y _ _ _ =>
    let opsX := perOps X
    let opsY := perOps Y
    { sym :=
        .clam (.tuple4
          (.app opsX.sym (.fst4 (.var 0)))
          (.app opsY.sym (.snd4 (.var 0)))
          (.fth4 (.var 0))
          (.thd4 (.var 0)))
    , trans :=
        .clam (.lam (.tuple4
          (.app2 opsX.trans (.fst4 (.var 1)) (.fst4 (.var 0)))
          (.app2 opsY.trans (.snd4 (.var 1)) (.snd4 (.var 0)))
          (.thd4 (.var 1))
          (.fth4 (.var 0))))
    , dom :=
        .clam (.tuple4
          (.app opsX.dom (.fst4 (.var 0)))
          (.app opsY.dom (.snd4 (.var 0)))
          (.thd4 (.var 0))
          (.thd4 (.var 0)))
    , cod :=
        .clam (.tuple4
          (.app opsX.cod (.fst4 (.var 0)))
          (.app opsY.cod (.snd4 (.var 0)))
          (.fth4 (.var 0))
          (.fth4 (.var 0)))
    , lazyEq :=
        .clam (.lam (.lam (.tuple4
          (.app (.app (.app opsX.lazyEq (.fst4 (.var 2))) (.fst4 (.var 1)))
            (.lam (.fst4 (.app (.var 1) .unit))))
          (.app (.app (.app opsY.lazyEq (.snd4 (.var 2))) (.snd4 (.var 1)))
            (.lam (.snd4 (.app (.var 1) .unit))))
          (.thd4 (.var 2))
          (.fth4 (.var 1))))) }
  | .exp Y X =>
    let opsX := perOps X
    let opsY := perOps Y
    { sym :=
        .clam (.tuple3
          (.snd3 (.var 0))
          (.fst3 (.var 0))
          (.lam (.app opsY.sym (.app (.thd3 (.var 1)) (.app opsX.sym (.var 0))))))
    , trans :=
        .clam (.lam (.tuple3
          (.fst3 (.var 1))
          (.snd3 (.var 0))
          (.lam (.app2 opsY.trans
            (.app (.thd3 (.var 2)) (.app opsX.dom (.var 0)))
            (.app (.thd3 (.var 1)) (.var 0))))))
    , dom :=
        .clam (.letE (.fst3 (.var 0)) (.tuple3 (.var 0) (.var 0) (.var 0)))
    , cod :=
        .clam (.letE (.snd3 (.var 0)) (.tuple3 (.var 0) (.var 0) (.var 0)))
    , lazyEq :=
        .clam (.lam (.lam
          (.tuple3
            (.fst3 (.var 2))
            (.snd3 (.var 1))
            (.lam (.app (.thd3 (.app (.var 1) .unit)) (.var 0)))))) }

def isDiscrete : RawOb → Bool
  | .top => true
  | .nat => true
  | .fib _ _ _ _ _ | .exp _ _ | .omega => false

def isExtEq : RawProof → Bool
  | .refl _ _ _ => true
  | .sym _ Y _ _ p => isDiscrete Y || isExtEq p
  | .trans _ Y _ _ _ p q => isDiscrete Y || (isExtEq p && isExtEq q)
  | .cong _ _ Z _ _ _ _ p q => isDiscrete Z || (isExtEq p && isExtEq q)
  | .ass _ _ _ _ _ _ _ => true
  | .leftId _ _ _ => true
  | .rightId _ _ _ => true
  | .term _ _ _ => true
  | .pi1Pi2 _ _ S _ _ => isDiscrete S
  | .fib1 _ _ _ _ _ _ _ _ _ => true
  | .fib2 _ _ _ _ _ _ _ _ _ => true
  | .fibUnique _ _ S _ _ _ _ _ p₁ p₂ =>
    match S with
    | .top => isExtEq p₁ && isExtEq p₂
    | .nat | .omega | .fib _ _ _ _ _ | .exp _ _ => false
  | .curryEval _ _ _ _ _ => true
  | .curryUnique _ _ _ _ _ _ _ => false
  | .recZ _ _ _ => true
  | .recS _ _ _ => true
  | .recUnique X _ _ _ _ _ => isDiscrete X
  | .chiComm _ _ _ _ => false
  | .omegaFactor _ Y _ _ => isDiscrete Y
  | .chiUnique _ _ _ _ _ _ _ => false
  | .imIntro _ _ _ => false
  | .imElim _ _ _ _ _ => false
  | .imElimParam _ _ _ _ _ _ => false
  | .diagElim _ X _ _ _ _ => isDiscrete X
  | .imDescParamBeta _ _ _ Z _ _ _ => isDiscrete Z
  | .acNat _ _ _ _ => false

def valIdOmegaPairExpr : Expr :=
  .pair (.clam (.var 0)) (.clam (.var 0))

def valIdOmegaExpr : Expr :=
  .clam valIdOmegaPairExpr

def lazyOmegaOf (cp : Expr) : Expr :=
  .clam
    (.pair
      (.lam (.app (.fst (.app cp (.var 1))) (.var 0)))
      (.lam (.app (.snd (.app cp (.var 1))) (.var 0))))

def wrapFibWitness (S : RawOb) (cp : Expr) : Expr :=
  match S with
  | .top => .clam .unit
  | .omega => lazyOmegaOf cp
  | .nat | .fib _ _ _ _ _ | .exp _ _ => cp

def isRawTop : RawOb → Bool
  | .top => true
  | .fib _ _ _ _ _ | .exp _ _ | .nat | .omega => false

def isRawNat : RawOb → Bool
  | .nat => true
  | .top | .fib _ _ _ _ _ | .exp _ _ | .omega => false

def isRawOmega : RawOb → Bool
  | .omega => true
  | .top | .fib _ _ _ _ _ | .exp _ _ | .nat => false

def isRawId : RawMor → Bool
  | .id _ => true
  | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawBang : RawMor → Bool
  | .bang _ => true
  | .id _ | .comp _ _ _ _ _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawTrue : RawMor → Bool
  | .true => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawPi1 : RawMor → Bool
  | .pi1 _ _ _ _ _ => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawPi2 : RawMor → Bool
  | .pi2 _ _ _ _ _ => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawProd : RawOb → Bool
  | .fib _ _ S f g => isRawTop S && isRawBang f && isRawBang g
  | .top | .exp _ _ | .nat | .omega => false

def isRawDiag : RawMor → Bool
  | .fib _ _ S _ f g u v _ => isRawTop S && isRawBang f && isRawBang g && isRawId u && isRawId v
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawEqOp : RawMor → Bool
  | .chi _ Y d _ => isRawProd Y && isRawDiag d
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawCompEqOp : RawOb → Bool
  | .fib X Y S f g => isRawProd X && isRawTop Y && isRawOmega S && isRawEqOp f && isRawTrue g
  | .top | .exp _ _ | .nat | .omega => false

def isRawFstCompPi1 : RawMor → Bool
  | .comp _ _ _ f g => isRawPi1 f && isRawPi1 g
  | .id _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawSndCompPi1 : RawMor → Bool
  | .comp _ _ _ f g => isRawPi2 f && isRawPi1 g
  | .id _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def compExpr (f g : RawMor) (cf cg : Expr) : Expr :=
  if isRawId f then cg else if isRawId g then cf else .clam (.app cf (.app cg (.var 0)))

def compExprL (f : RawMor) (cf cg : Expr) : Expr :=
  if isRawId f then cg else .clam (.app cf (.app cg (.var 0)))

def compExprR (g : RawMor) (cf cg : Expr) : Expr :=
  if isRawId g then cf else .clam (.app cf (.app cg (.var 0)))

def matchDiagEqProj (X : RawOb) (f h : RawMor) : Bool :=
  isRawCompEqOp X && isRawFstCompPi1 f && isRawSndCompPi1 h

def compileDiagEqProj (diag : Bool) (Y : RawOb) : Expr :=
  match Y with
  | .top => .clam .unit
  | .nat => .clam (.fst4 (.fst4 (.var 0)))
  | .omega | .fib _ _ _ _ _ | .exp _ _ =>
    let opsY := perOps Y
    if diag then
      .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.app2 opsY.trans
          (.app opsY.sym (.fst4 (.snd (.var 0))))
          (.snd4 (.snd (.var 0)))))
    else
      .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.app2 opsY.trans
          (.app opsY.sym (.fst4 (.snd (.var 0))))
          (.app2 opsY.trans
            (.snd4 (.snd (.var 0)))
            (.snd4 (.fst4 (.var 1))))))

def acNatEvalExpr : RawOb → Expr
  | .top => .clam .unit
  | .omega => valIdOmegaExpr
  | .nat | .fib _ _ _ _ _ | .exp _ _ =>
    .clam (.app (.thd3 (.fst4 (.var 0))) (.snd4 (.var 0)))

def matchRawNumeral : RawMor → Option Nat
  | .zero => some 0
  | .comp X Y Z f g =>
    if rawObEq X .top && rawObEq Y .nat && rawObEq Z .nat && rawMorEq f .suc then
      match matchRawNumeral g with
      | some n => some (n + 1)
      | none => none
    else
      none
  | .id _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .suc | .natRec _ _ _ | .true | .chi _ _ _ _
  | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => none

def accelerateNatComp? (X Y : RawOb) (f g : RawMor) : Option Expr :=
  let m := RawMor.comp X Y .nat f g
  if rawMorEq m addRaw then
    some (.clam (.natBin .add (.fst4 (.var 0)) (.snd4 (.var 0))))
  else if rawMorEq m mulRaw then
    some (.clam (.natBin .mul (.fst4 (.var 0)) (.snd4 (.var 0))))
  else if rawMorEq m predRawRaw then
    some (.clam (.natBin .sub (.var 0) (.natLit 1)))
  else if rawMorEq m monusRaw then
    some (.clam (.natBin .sub (.fst4 (.var 0)) (.snd4 (.var 0))))
  else if rawMorEq m condNatRaw then
    some (.clam (.natIfZero (.fst4 (.var 0)) (.fst4 (.snd4 (.var 0))) (.snd4 (.snd4 (.var 0)))))
  else if rawMorEq m eqBoolNatRaw then
    some (.clam (.natBin .eqBool (.fst4 (.var 0)) (.snd4 (.var 0))))
  else if rawMorEq m natDivRaw then
    some (.clam (.natBin .div (.fst4 (.var 0)) (.snd4 (.var 0))))
  else if rawMorEq m natModRaw then
    some (.clam (.natBin .mod (.fst4 (.var 0)) (.snd4 (.var 0))))
  else if rawMorEq m isqrtRaw then
    some (.clam (.natSqrt (.var 0)))
  else if rawMorEq m expBoundLinRaw then
    some (.clam (.natBitLen (.var 0)))
  else if rawObEq X .top && rawObEq Y .nat && rawMorEq f .suc then
    match matchRawNumeral g with
    | some n => some (.clam (.natLit (n + 1)))
    | none => none
  else
    none

mutual
  def compileRawMor (diag : Bool) : RawMor → Expr
    | .id X =>
      match X with
      | .top => .clam .unit
      | .omega => if diag then valIdOmegaExpr else .clam (.var 0)
      | .nat | .fib _ _ _ _ _ | .exp _ _ => .clam (.var 0)
    | .comp X Y Z f g =>
      let d := diag || isDiscrete X
      match Z with
      | .top => .clam .unit
      | .omega =>
        if d then valIdOmegaExpr
        else compExpr f g (compileRawMor (d || isDiscrete Y) f) (compileRawMor d g)
      | .nat =>
        match accelerateNatComp? X Y f g with
        | some fast => fast
        | none =>
          if d then
            compExpr f g (compileRawMor true f) (compileRawMor true g)
          else
            .clam (.app (compExpr f g (compileRawMor true f) (compileRawMor true g))
              (.app (perOps X).dom (.var 0)))
      | .fib _ _ _ _ _ | .exp _ _ =>
        compExpr f g (compileRawMor (d || isDiscrete Y) f) (compileRawMor d g)
    | .bang _ => .clam .unit
    | .pi1 X _ _ _ _ =>
      match X with
      | .top => .clam .unit
      | .omega => if diag then valIdOmegaExpr else .clam (.fst4 (.var 0))
      | .nat | .fib _ _ _ _ _ | .exp _ _ => .clam (.fst4 (.var 0))
    | .pi2 _ Y _ _ _ =>
      match Y with
      | .top => .clam .unit
      | .omega => if diag then valIdOmegaExpr else .clam (.snd4 (.var 0))
      | .nat | .fib _ _ _ _ _ | .exp _ _ => .clam (.snd4 (.var 0))
    | .fib _ _ S Z _ _ u v p =>
      let d := diag || isDiscrete Z
      match S with
      | .top =>
        .clam (.tuple4
          (.app (compileRawMor d u) (.var 0))
          (.app (compileRawMor d v) (.var 0))
          .unit
          .unit)
      | .nat | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        let cw := wrapFibWitness S (compileRawProof true p)
        match Z with
        | .top =>
          .clam (.letE (.app cw .unit)
            (.tuple4
              (.app (compileRawMor true u) (.var 1))
              (.app (compileRawMor true v) (.var 1))
              (.var 0)
              (.var 0)))
        | .nat =>
          .clam (.letE (.app cw (.var 0))
            (.tuple4
              (.app (compileRawMor true u) (.var 1))
              (.app (compileRawMor true v) (.var 1))
              (.var 0)
              (.var 0)))
        | .omega | .fib _ _ _ _ _ | .exp _ _ =>
          if d then
            .clam (.letE (.app cw (.app (perOps Z).dom (.var 0)))
              (.tuple4
                (.app (compileRawMor true u) (.var 1))
                (.app (compileRawMor true v) (.var 1))
                (.var 0)
                (.var 0)))
          else
            .clam (.letE cw
              (.tuple4
                (.app (compileRawMor false u) (.var 1))
                (.app (compileRawMor false v) (.var 1))
                (.app (.var 0) (.app (perOps Z).dom (.var 1)))
                (.app (.var 0) (.app (perOps Z).cod (.var 1)))))
    | .eval _ Y =>
      match Y with
      | .top => .clam .unit
      | .omega => if diag then valIdOmegaExpr else .clam (.app (.thd3 (.fst4 (.var 0))) (.snd4 (.var 0)))
      | .nat | .fib _ _ _ _ _ | .exp _ _ => .clam (.app (.thd3 (.fst4 (.var 0))) (.snd4 (.var 0)))
    | .curry X _ Z f =>
      let mkSelf := .clam (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit)))
      match Z with
      | .top =>
        .clam (.letE (.app mkSelf .unit) (.tuple3 (.var 0) (.var 0) (.var 0)))
      | .nat =>
        .clam (.letE (.app mkSelf (.var 0)) (.tuple3 (.var 0) (.var 0) (.var 0)))
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        if diag then
          .clam (.letE (.app mkSelf (.app (perOps Z).dom (.var 0))) (.tuple3 (.var 0) (.var 0) (.var 0)))
        else
          let mkOff := .clam (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit)))
          .clam (.letE mkSelf
            (.tuple3
              (.app (.var 0) (.app (perOps Z).dom (.var 1)))
              (.app (.var 0) (.app (perOps Z).cod (.var 1)))
              (.app mkOff (.var 1))))
    | .zero => .clam (.natLit 0)
    | .suc => .clam (.succ (.var 0))
    | .natRec X z s =>
      match X with
      | .top => .clam .unit
      | .omega => valIdOmegaExpr
      | .nat | .fib _ _ _ _ _ | .exp _ _ =>
        .clam (.natRec
          (.app (compileRawMor true z) .unit)
          (.lam (.lam (.app (compileRawMor true s) (.var 0))))
          (.var 0))
    | .true => valIdOmegaExpr
    | .chi _ Y _ _ =>
      if diag || isDiscrete Y then valIdOmegaExpr
      else
        let opsY := perOps Y
        .clam (.pair
          (.lam (.pair (.fst (.var 0)) (.app2 opsY.trans (.snd (.var 0)) (.var 1))))
          (.lam (.pair (.fst (.var 0)) (.app2 opsY.trans (.snd (.var 0)) (.app opsY.sym (.var 1))))))
    | .omega X Y _ mono =>
      let opsY := perOps Y
      let full : Unit → Expr := fun () =>
        .clam
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.letE (.app (.snd (.fth4 (.var 1))) .unit)
          (.letE
            (.app2 opsY.trans (.snd (.var 1))
              (.app2 opsY.trans (.fst4 (.var 2)) (.app opsY.sym (.snd (.var 0)))))
            (.app (compileRawProof true mono)
              (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))))))
      match X with
      | .top => .clam .unit
      | .nat => .clam (.fst (.app (.snd (.thd4 (.var 0))) .unit))
      | .omega => if diag then valIdOmegaExpr else full ()
      | .fib _ _ _ _ _ | .exp _ _ => if diag then .clam (.fst (.app (.snd (.thd4 (.var 0))) .unit)) else full ()
    | .im _ B _ =>
      if diag || isDiscrete B then valIdOmegaExpr
      else
        let opsB := perOps B
        .clam (.pair
          (.lam (.pair (.fst (.var 0)) (.app2 opsB.trans (.snd (.var 0)) (.var 1))))
          (.lam (.pair (.fst (.var 0)) (.app2 opsB.trans (.snd (.var 0)) (.app opsB.sym (.var 1))))))
    | .imDescParam P _ B Z _ f hResp =>
      match Z with
      | .top => .clam .unit
      | .nat =>
        if diag || isDiscrete P then
          .clam (.app (compileRawMor true f)
            (.tuple4 (.fst4 (.var 0)) (.fst (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)) .unit .unit))
        else
          .clam (.app (compileRawMor true f)
            (.tuple4 (.app (perOps P).dom (.fst4 (.var 0))) (.fst (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)) .unit .unit))
      | .omega =>
        if diag then valIdOmegaExpr
        else
          let ob := perOps B
          let hCall : Expr :=
            .letE (.app (.snd (.thd4 (.snd4 (.var 1)))) .unit)
            (.letE (.app (.snd (.fth4 (.snd4 (.var 2)))) .unit)
            (.letE (.app2 ob.trans (.snd (.var 1))
                      (.app2 ob.trans (.fst4 (.snd4 (.var 3))) (.app ob.sym (.snd (.var 0)))))
              (.app (compileRawProof false hResp)
                (.tuple4 (.fst4 (.var 4))
                  (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))
                  .unit .unit))))
          .clam (.pair (.lam (.app (.fst hCall) (.var 0))) (.lam (.app (.snd hCall) (.var 0))))
      | .fib _ _ _ _ _ | .exp _ _ =>
        if diag then
          .clam (.app (compileRawMor true f)
            (.tuple4 (.fst4 (.var 0)) (.fst (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)) .unit .unit))
        else
          let oz := perOps Z
          let op := perOps P
          let ob := perOps B
          .clam
            (.letE (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)
            (.letE (.app (.snd (.fth4 (.snd4 (.var 1)))) .unit)
              (.app (.app (.app oz.lazyEq
                (.app (compileRawMor true f) (.tuple4 (.app op.dom (.fst4 (.var 2))) (.fst (.var 1)) .unit .unit)))
                (.app (compileRawMor true f) (.tuple4 (.app op.cod (.fst4 (.var 2))) (.fst (.var 0)) .unit .unit)))
                (.lam
                  (.letE (.app2 ob.trans (.snd (.var 2))
                            (.app2 ob.trans (.fst4 (.snd4 (.var 3))) (.app ob.sym (.snd (.var 1)))))
                    (.app (compileRawProof false hResp)
                      (.tuple4 (.fst4 (.var 4))
                        (.tuple4 (.fst (.var 3)) (.fst (.var 2)) (.var 0) (.var 0))
                        .unit .unit)))))))

  def compileRawProof (diag : Bool) : RawProof → Expr
    | .refl _ _ f => compileRawMor diag f
    | .sym X Y f g p =>
      let d := diag || isDiscrete X
      match Y with
      | .top => .clam .unit
      | .nat => compileRawMor d g
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        if isExtEq p then
          match Y with
          | .omega => if d then valIdOmegaExpr else compileRawMor d g
          | .top | .nat | .fib _ _ _ _ _ | .exp _ _ => compileRawMor d g
        else
          match Y with
          | .omega =>
            if d then
              .clam (.pair
                (.lam (.app (.snd (.app (compileRawProof true p) (.var 1))) (.var 0)))
                (.lam (.app (.fst (.app (compileRawProof true p) (.var 1))) (.var 0))))
            else
              .clam (.pair
                (.lam (.app (.snd (.app (compileRawProof false p) (.app (perOps X).sym (.var 1)))) (.var 0)))
                (.lam (.app (.fst (.app (compileRawProof false p) (.app (perOps X).sym (.var 1)))) (.var 0))))
          | .top | .nat | .fib _ _ _ _ _ | .exp _ _ =>
            let oy := perOps Y
            if d then
              .clam (.app (.app (.app oy.lazyEq
                (.app (compileRawMor true g) (.var 0)))
                (.app (compileRawMor true f) (.var 0)))
                (.lam (.app oy.sym (.app (compileRawProof true p) (.var 1)))))
            else
              let ox := perOps X
              .clam (.app (.app (.app oy.lazyEq
                (.app (compileRawMor true g) (.app ox.dom (.var 0))))
                (.app (compileRawMor true f) (.app ox.cod (.var 0))))
                (.lam (.app oy.sym (.app (compileRawProof false p) (.app ox.sym (.var 1))))))
    | .trans X Y f _ h p q =>
      let d := diag || isDiscrete X
      if matchDiagEqProj X f h then
        compileDiagEqProj d Y
      else
        match Y with
        | .top => .clam .unit
        | .nat => compileRawMor d f
        | .omega | .fib _ _ _ _ _ | .exp _ _ =>
          let ep := isExtEq p
          let eq := isExtEq q
          if ep && eq then
            match Y with
            | .omega => if d then valIdOmegaExpr else compileRawMor d f
            | .top | .nat | .fib _ _ _ _ _ | .exp _ _ => compileRawMor d f
          else if ep then
            compileRawProof d q
          else if eq then
            compileRawProof d p
          else
            match Y with
            | .omega =>
              if d then
                .clam (.pair
                  (.lam (.app (.fst (.app (compileRawProof true q) (.var 1)))
                    (.app (.fst (.app (compileRawProof true p) (.var 1))) (.var 0))))
                  (.lam (.app (.snd (.app (compileRawProof true p) (.var 1)))
                    (.app (.snd (.app (compileRawProof true q) (.var 1))) (.var 0)))))
              else
                .clam (.pair
                  (.lam (.app (.fst (.app (compileRawProof false q) (.var 1)))
                    (.app (.fst (.app (compileRawProof true p) (.app (perOps X).dom (.var 1)))) (.var 0))))
                  (.lam (.app (.snd (.app (compileRawProof true p) (.app (perOps X).dom (.var 1))))
                    (.app (.snd (.app (compileRawProof false q) (.var 1))) (.var 0)))))
            | .top | .nat | .fib _ _ _ _ _ | .exp _ _ =>
              let oy := perOps Y
              if d then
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
                    (.app (compileRawProof false q) (.var 1)))))
    | .cong X Y Z f₁ _ g₁ _ p q =>
      let d := diag || isDiscrete X
      match Z with
      | .top => .clam .unit
      | .nat => compExpr f₁ g₁ (compileRawMor (d || isDiscrete Y) f₁) (compileRawMor d g₁)
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        let ep := isExtEq p
        let eq := isExtEq q
        if ep && eq then
          match Z with
          | .omega =>
            if d then valIdOmegaExpr
            else compExpr f₁ g₁ (compileRawMor (d || isDiscrete Y) f₁) (compileRawMor d g₁)
          | .top | .nat | .fib _ _ _ _ _ | .exp _ _ =>
            compExpr f₁ g₁ (compileRawMor (d || isDiscrete Y) f₁) (compileRawMor d g₁)
        else if ep then
          compExprL f₁ (compileRawMor (isDiscrete Y) f₁) (compileRawProof d q)
        else if eq then
          compExprR g₁ (compileRawProof (d || isDiscrete Y) p) (compileRawMor d g₁)
        else
          .clam (.app (compileRawProof (isDiscrete Y) p) (.app (compileRawProof d q) (.var 0)))
    | .ass X Y Z U f g h =>
      let d := diag || isDiscrete X
      match U with
      | .top => .clam .unit
      | .omega =>
        if d then valIdOmegaExpr
        else compExprL f (compileRawMor (d || isDiscrete Z) f)
          (compExpr g h (compileRawMor (d || isDiscrete Y) g) (compileRawMor d h))
      | .nat | .fib _ _ _ _ _ | .exp _ _ =>
        compExprL f (compileRawMor (d || isDiscrete Z) f)
          (compExpr g h (compileRawMor (d || isDiscrete Y) g) (compileRawMor d h))
    | .leftId _ _ f => compileRawMor diag f
    | .rightId _ _ f => compileRawMor diag f
    | .term _ _ _ => .clam .unit
    | .pi1Pi2 _ _ S _ g =>
      match S with
      | .top => .clam .unit
      | .nat => .clam (.thd4 (.var 0))
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        if diag then .clam (.thd4 (.var 0))
        else .clam (.app2 (perOps S).trans (.thd4 (.var 0)) (.app (compileRawMor false g) (.snd4 (.var 0))))
    | .fib1 _ _ _ _ _ _ u _ _ => compileRawMor diag u
    | .fib2 _ _ _ _ _ _ _ v _ => compileRawMor diag v
    | .fibUnique _ _ S Z _ _ a b p₁ p₂ =>
      let d := diag || isDiscrete Z
      match S with
      | .top =>
        if isExtEq p₁ && isExtEq p₂ then
          compileRawMor d a
        else
          .clam (.tuple4
            (.app (compileRawProof d p₁) (.var 0))
            (.app (compileRawProof d p₂) (.var 0))
            .unit
            .unit)
      | .nat | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        .clam (.tuple4
          (.app (compileRawProof d p₁) (.var 0))
          (.app (compileRawProof d p₂) (.var 0))
          (.thd4 (.app (compileRawMor d a) (.var 0)))
          (.fth4 (.app (compileRawMor d b) (.var 0))))
    | .curryEval _ _ _ f _ => compileRawMor diag f
    | .curryUnique X _ Z f g _ p =>
      let d := diag || isDiscrete Z
      let mkSelf := .clam (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit)))
      if isExtEq p then
        match Z with
        | .top =>
          .clam (.letE (.app mkSelf .unit)
            (.tuple3 (.fst3 (.app (compileRawMor true g) (.var 1))) (.var 0) (.var 0)))
        | .nat =>
          .clam (.letE (.app mkSelf (.var 0))
            (.tuple3 (.fst3 (.app (compileRawMor true g) (.var 1))) (.var 0) (.var 0)))
        | .omega | .fib _ _ _ _ _ | .exp _ _ =>
          if d then
            .clam (.letE (.app mkSelf (.app (perOps Z).cod (.var 0)))
              (.tuple3 (.fst3 (.app (compileRawMor true g) (.var 1))) (.var 0) (.var 0)))
          else
            let mkOff := .clam (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit)))
            .clam (.tuple3
              (.fst3 (.app (compileRawMor false g) (.var 0)))
              (.app mkSelf (.app (perOps Z).cod (.var 0)))
              (.app mkOff (.var 0)))
      else
        let dP := d && isDiscrete X
        match Z with
        | .top =>
          .clam (.tuple3
            (.fst3 (.app (compileRawMor true g) (.var 0)))
            (.app mkSelf .unit)
            (.lam (.app (compileRawProof dP p) (.tuple4 (.var 1) (.var 0) .unit .unit))))
        | .nat =>
          .clam (.tuple3
            (.fst3 (.app (compileRawMor true g) (.var 0)))
            (.app mkSelf (.var 0))
            (.lam (.app (compileRawProof dP p) (.tuple4 (.var 1) (.var 0) .unit .unit))))
        | .omega | .fib _ _ _ _ _ | .exp _ _ =>
          .clam (.tuple3
            (.fst3 (.app (compileRawMor d g) (.var 0)))
            (.app mkSelf (.app (perOps Z).cod (.var 0)))
            (.lam (.app (compileRawProof dP p) (.tuple4 (.var 1) (.var 0) .unit .unit))))
    | .recZ _ z _ => compileRawMor true z
    | .recS X z s =>
      match X with
      | .top => .clam .unit
      | .omega => valIdOmegaExpr
      | .nat | .fib _ _ _ _ _ | .exp _ _ =>
        .clam (.letE (compileRawMor true s)
          (.app (.var 0)
            (.natRec
              (.app (compileRawMor true z) .unit)
              (.lam (.lam (.app (.var 2) (.var 0))))
              (.var 1))))
    | .recUnique X _ s f pz ps =>
      match X with
      | .top => .clam .unit
      | .nat => compileRawMor true f
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        .clam (.natRec
          (.app (compileRawProof true pz) .unit)
          (.lam (.lam
            (.app2 (perOps X).trans
              (.app (compileRawProof true ps) (.var 1))
              (.app (compileRawMor false s) (.var 0)))))
          (.var 0))
    | .chiComm X _ f _ =>
      .clam (.letE (.app (perOps X).dom (.var 0))
        (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true f) (.var 1))))))
    | .omegaFactor _ Y _ _ =>
      match Y with
      | .top => .clam .unit
      | .nat => .clam (.fst4 (.var 0))
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        if diag then
          .clam (.snd (.app (.snd (.thd4 (.var 0))) .unit))
        else
          .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
            (.app2 (perOps Y).trans (.snd (.var 0)) (.fst4 (.var 1))))
    | .chiUnique Y f g u v p₁ p₂ =>
      let d := diag || isDiscrete Y
      let opsY := perOps Y
      let fwdBody :=
        if isExtEq p₁ then
          if d then
            .letE (.pair (.lam .unit) (.lam (.var 1)))
            (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
            (.letE (.app (compileRawMor true u) (.var 0))
              (.app (.snd (.thd4 (.var 0))) .unit)))
          else
            .letE (.pair (.lam .unit) (.lam (.var 1)))
            (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
            (.letE (.app (compileRawMor true u) (.var 0))
            (.letE (.app (.snd (.thd4 (.var 0))) .unit)
              (.app (.fst (.app (compileRawMor false g) (.var 5))) (.var 0)))))
        else
          .letE (.pair (.lam .unit) (.lam (.var 1)))
          (.letE (.tuple4 (.app opsY.dom (.var 2)) .unit (.var 0) (.var 0))
          (.letE (.app (compileRawMor true u) (.var 0))
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.letE (.app (compileRawProof true p₁) (.var 2))
          (.letE (.app2 opsY.trans (.var 0) (.var 6))
            (.app (.fst (.app (compileRawMor false g) (.var 0))) (.var 2)))))))
      let bwdBody :=
        if isExtEq p₂ then
          if d then
            .letE (.pair (.lam .unit) (.lam (.var 1)))
            (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
            (.letE (.app (compileRawMor true v) (.var 0))
              (.app (.snd (.thd4 (.var 0))) .unit)))
          else
            .letE (.pair (.lam .unit) (.lam (.var 1)))
            (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
            (.letE (.app (compileRawMor true v) (.var 0))
            (.letE (.app (.snd (.thd4 (.var 0))) .unit)
              (.app (.fst (.app (compileRawMor false f) (.app opsY.sym (.var 5)))) (.var 0)))))
        else
          .letE (.pair (.lam .unit) (.lam (.var 1)))
          (.letE (.tuple4 (.app opsY.cod (.var 2)) .unit (.var 0) (.var 0))
          (.letE (.app (compileRawMor true v) (.var 0))
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.letE (.app (compileRawProof true p₂) (.var 2))
          (.letE (.app2 opsY.trans (.var 0) (.app opsY.sym (.var 6)))
            (.app (.fst (.app (compileRawMor false f) (.var 0))) (.var 2)))))))
      .clam (.pair (.lam fwdBody) (.lam bwdBody))
    | .imIntro E _ p =>
      if diag || isDiscrete E then
        .clam (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true p) (.var 1)))))
      else
        .clam (.pair (.lam .unit)
          (.lam (.letE (.app (perOps E).dom (.var 1)) (.pair (.var 0) (.app (compileRawMor true p) (.var 0))))))
    | .imElim _ _ _ ψ h =>
      let bBwd := .app (.fst (.app (compileRawMor false ψ) (.snd (.var 1))))
        (.app (.snd (.app (compileRawProof true h) (.fst (.var 1)))) (.var 0))
      .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.pair (.lam .unit) (.lam bBwd)))
    | .imElimParam P E _ p ρ h =>
      let esIntro := wrapFibWitness .omega
        (.clam (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (compileRawMor true p) (.var 1))))))
      let ezDom := .tuple4 (.var 3) (.var 1) .unit .unit
      let ezTr := .tuple4 (.var 3)
        (.tuple4 (.snd (.var 2)) .unit (.var 0) (.thd4 (.snd4 (.var 5)))) .unit (.thd4 (.var 5))
      let bBwd :=
        .letE (.app (perOps P).dom (.fst4 (.var 1)))
        (.letE (.app (.snd (.thd4 (.snd4 (.var 2)))) .unit)
        (.letE (.app (perOps E).dom (.fst (.var 0)))
        (.letE (.app esIntro (.var 0))
          (.app (.fst (.app (compileRawMor false ρ) ezTr))
            (.app (.snd (.app (compileRawProof true h) ezDom)) (.var 4))))))
      .clam (.pair (.lam .unit) (.lam bBwd))
    | .imDescParamBeta P E B Z p f hResp =>
      match Z with
      | .top => .clam .unit
      | .nat => compileRawMor diag f
      | .omega =>
        if diag then
          let hBetaT : Expr :=
            .letE (.app (perOps E).dom (.snd4 (.var 1)))
            (.letE (.app (compileRawMor true p) (.var 0))
              (.app (compileRawProof true hResp)
                (.tuple4 (.fst4 (.var 3))
                  (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
                  .unit .unit)))
          .clam (.pair (.lam (.app (.fst hBetaT) (.var 0))) (.lam (.app (.snd hBetaT) (.var 0))))
        else
          let ob := perOps B
          let oe := perOps E
          let hBetaF : Expr :=
            .letE (.app oe.dom (.snd4 (.var 1)))
            (.letE (.app2 ob.trans (.app (compileRawMor true p) (.var 0)) (.app (compileRawMor false p) (.snd4 (.var 2))))
              (.app (compileRawProof false hResp)
                (.tuple4 (.fst4 (.var 3))
                  (.tuple4 (.var 1) (.app oe.cod (.snd4 (.var 3))) (.var 0) (.var 0))
                  .unit .unit)))
          .clam (.pair (.lam (.app (.fst hBetaF) (.var 0))) (.lam (.app (.snd hBetaF) (.var 0))))
      | .fib _ _ _ _ _ | .exp _ _ =>
        let oz := perOps Z
        let oe := perOps E
        if diag then
          let hBetaT : Expr :=
            .letE (.app oe.dom (.snd4 (.var 1)))
            (.letE (.app (compileRawMor true p) (.var 0))
              (.app (compileRawProof true hResp)
                (.tuple4 (.fst4 (.var 3))
                  (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
                  .unit .unit)))
          .clam (.app (.app (.app oz.lazyEq
            (.app (compileRawMor true f) (.tuple4 (.fst4 (.var 0)) (.app oe.dom (.snd4 (.var 0))) .unit .unit)))
            (.app (compileRawMor true f) (.var 0)))
            (.lam hBetaT))
        else
          let op := perOps P
          let ob := perOps B
          let hBetaF : Expr :=
            .letE (.app oe.dom (.snd4 (.var 1)))
            (.letE (.app2 ob.trans (.app (compileRawMor true p) (.var 0)) (.app (compileRawMor false p) (.snd4 (.var 2))))
              (.app (compileRawProof false hResp)
                (.tuple4 (.fst4 (.var 3))
                  (.tuple4 (.var 1) (.app oe.cod (.snd4 (.var 3))) (.var 0) (.var 0))
                  .unit .unit)))
          .clam (.app (.app (.app oz.lazyEq
            (.app (compileRawMor true f) (.tuple4 (.app op.dom (.fst4 (.var 0))) (.app oe.dom (.snd4 (.var 0))) .unit .unit)))
            (.app (compileRawMor true f) (.tuple4 (.app op.cod (.fst4 (.var 0))) (.app oe.cod (.snd4 (.var 0))) .unit .unit)))
            (.lam hBetaF))
    | .diagElim Γ X _ t u h =>
      let d := diag || isDiscrete Γ
      match X with
      | .top => .clam .unit
      | .nat => compileRawMor d t
      | .omega | .fib _ _ _ _ _ | .exp _ _ =>
        let opsX := perOps X
        let opsG := perOps Γ
        if d then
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
                      (.app (compileRawMor false u) (.var 3)))))))
    | .acNat E Γ p hSurj =>
      let compBodyLhs := compExpr p (.eval .nat E) (compileRawMor true p) (acNatEvalExpr E)
      let mkSelfLhs := .clam (.lam (.app compBodyLhs (.tuple4 (.var 1) (.var 0) .unit .unit)))
      let mkSelfRhs := .clam (.lam (.app (.clam (.var 0)) (.tuple4 (.var 1) (.var 0) .unit .unit)))
      let ch := compileRawProof true hSurj
      let vfS := Expr.lam (.fst (.app (.snd (.app ch
        (.tuple4 (.var 2) (.var 0) .unit .unit))) .unit))
      let efSec := Expr.lam (.snd (.app (.snd (.app ch
        (.tuple4 (.var 4) (.var 0) .unit .unit))) .unit))
      let esSec := Expr.tuple3 (.app mkSelfLhs (.var 0)) (.app mkSelfRhs (.var 3)) efSec
      let bwdBody := Expr.letE vfS
        (.letE (.tuple3 (.var 0) (.var 0) (.var 0))
          (.letE esSec (.pair (.tuple4 (.var 1) (.var 4) (.var 0) (.var 0)) (.var 4))))
      .clam (.letE (.app (perOps Γ).dom (.var 0)) (.pair (.lam .unit) (.lam bwdBody)))
end

def mkCurrySelf (X : RawOb) (f : RawMor) : Expr :=
  .clam (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit)))

def mkCurryOffDiag (f : RawMor) : Expr :=
  .clam (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit)))

-- ============================================================
-- O(1) Object Kind, PER Ops, Morphism/Nat Shape & Lazy Steps
-- ============================================================

private theorem bool_and_left'' : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right'' : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

inductive ObKind : Type where
  | top   : ObKind
  | nat   : ObKind
  | omega : ObKind
  | fib   : ObKind
  | exp   : ObKind
  deriving Repr

def obKind : RawOb → ObKind
  | .top => .top
  | .nat => .nat
  | .omega => .omega
  | .fib _ _ _ _ _ => .fib
  | .exp _ _ => .exp

def ObKind.isTop : ObKind → Bool
  | .top => true
  | .nat | .omega | .fib | .exp => false

def ObKind.isNat : ObKind → Bool
  | .nat => true
  | .top | .omega | .fib | .exp => false

def ObKind.isOmega : ObKind → Bool
  | .omega => true
  | .top | .nat | .fib | .exp => false

def ObKind.isDiscrete : ObKind → Bool
  | .top | .nat => true
  | .omega | .fib | .exp => false

theorem obKind_isTop (X : RawOb) : (obKind X).isTop = isRawTop X := by
  cases X <;> rfl

theorem obKind_isNat (X : RawOb) : (obKind X).isNat = isRawNat X := by
  cases X <;> rfl

theorem obKind_isOmega (X : RawOb) : (obKind X).isOmega = isRawOmega X := by
  cases X <;> rfl

theorem obKind_isDiscrete (X : RawOb) : (obKind X).isDiscrete = isDiscrete X := by
  cases X <;> rfl

def perOpsTop : PerOps := perOps .top
def perOpsNat : PerOps := perOps .nat
def perOpsOmega : PerOps := perOps .omega

def perOpsFibStep (opsX opsY : Thunk PerOps) : PerOps :=
  let ox := opsX.get
  let oy := opsY.get
  { sym :=
      .clam (.tuple4
        (.app ox.sym (.fst4 (.var 0)))
        (.app oy.sym (.snd4 (.var 0)))
        (.fth4 (.var 0))
        (.thd4 (.var 0)))
    trans :=
      .clam (.lam (.tuple4
        (.app2 ox.trans (.fst4 (.var 1)) (.fst4 (.var 0)))
        (.app2 oy.trans (.snd4 (.var 1)) (.snd4 (.var 0)))
        (.thd4 (.var 1))
        (.fth4 (.var 0))))
    dom :=
      .clam (.tuple4
        (.app ox.dom (.fst4 (.var 0)))
        (.app oy.dom (.snd4 (.var 0)))
        (.thd4 (.var 0))
        (.thd4 (.var 0)))
    cod :=
      .clam (.tuple4
        (.app ox.cod (.fst4 (.var 0)))
        (.app oy.cod (.snd4 (.var 0)))
        (.fth4 (.var 0))
        (.fth4 (.var 0)))
    lazyEq :=
      .clam (.lam (.lam (.tuple4
        (.app (.app (.app ox.lazyEq (.fst4 (.var 2))) (.fst4 (.var 1)))
          (.lam (.fst4 (.app (.var 1) .unit))))
        (.app (.app (.app oy.lazyEq (.snd4 (.var 2))) (.snd4 (.var 1)))
          (.lam (.snd4 (.app (.var 1) .unit))))
        (.thd4 (.var 2))
        (.fth4 (.var 1))))) }

theorem perOpsFibStep_eq {X Y S : RawOb} {f g : RawMor} {opsX opsY : Thunk PerOps}
    (hX : opsX.get = perOps X) (hY : opsY.get = perOps Y) :
    perOpsFibStep opsX opsY = perOps (.fib X Y S f g) := by
  dsimp only [perOpsFibStep, perOps]
  rw [hX, hY]

def perOpsExpStep (opsY opsX : Thunk PerOps) : PerOps :=
  let ox := opsX.get
  let oy := opsY.get
  { sym :=
      .clam (.tuple3
        (.snd3 (.var 0))
        (.fst3 (.var 0))
        (.lam (.app oy.sym (.app (.thd3 (.var 1)) (.app ox.sym (.var 0))))))
    trans :=
      .clam (.lam (.tuple3
        (.fst3 (.var 1))
        (.snd3 (.var 0))
        (.lam (.app2 oy.trans
          (.app (.thd3 (.var 2)) (.app ox.dom (.var 0)))
          (.app (.thd3 (.var 1)) (.var 0))))))
    dom :=
      .clam (.letE (.fst3 (.var 0)) (.tuple3 (.var 0) (.var 0) (.var 0)))
    cod :=
      .clam (.letE (.snd3 (.var 0)) (.tuple3 (.var 0) (.var 0) (.var 0)))
    lazyEq :=
      .clam (.lam (.lam
        (.tuple3
          (.fst3 (.var 2))
          (.snd3 (.var 1))
          (.lam (.app (.thd3 (.app (.var 1) .unit)) (.var 0)))))) }

theorem perOpsExpStep_eq {Y X : RawOb} {opsY opsX : Thunk PerOps}
    (hY : opsY.get = perOps Y) (hX : opsX.get = perOps X) :
    perOpsExpStep opsY opsX = perOps (.exp Y X) := by
  dsimp only [perOpsExpStep, perOps]
  rw [hX, hY]

inductive MorShape : Type where
  | id         : MorShape
  | bang       : MorShape
  | true       : MorShape
  | pi1        : MorShape
  | pi2        : MorShape
  | fstCompPi1 : MorShape
  | sndCompPi1 : MorShape
  | eval       : MorShape
  | zero       : MorShape
  | suc        : MorShape
  | natRec     : MorShape
  | numeral    : MorShape
  | diag       : MorShape
  | eqOp       : MorShape
  | swap       : MorShape
  | other      : MorShape
  deriving Repr

def MorShape.isId : MorShape → Bool
  | .id => Bool.true
  | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isBang : MorShape → Bool
  | .bang => Bool.true
  | .id | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isTrue : MorShape → Bool
  | .true => Bool.true
  | .id | .bang | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isPi1 : MorShape → Bool
  | .pi1 => Bool.true
  | .id | .bang | .true | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isPi2 : MorShape → Bool
  | .pi2 => Bool.true
  | .id | .bang | .true | .pi1 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isFstCompPi1 : MorShape → Bool
  | .fstCompPi1 => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isSndCompPi1 : MorShape → Bool
  | .sndCompPi1 => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isEval : MorShape → Bool
  | .eval => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isZero : MorShape → Bool
  | .zero => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .suc | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isSuc : MorShape → Bool
  | .suc => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .natRec | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isNatRec : MorShape → Bool
  | .natRec => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .numeral | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isNumeral : MorShape → Bool
  | .numeral => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .diag | .eqOp | .swap | .other => Bool.false

def MorShape.isDiag : MorShape → Bool
  | .diag => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .eqOp | .swap | .other => Bool.false

def MorShape.isEqOp : MorShape → Bool
  | .eqOp => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .swap | .other => Bool.false

def MorShape.isSwap : MorShape → Bool
  | .swap => Bool.true
  | .id | .bang | .true | .pi1 | .pi2 | .fstCompPi1 | .sndCompPi1 | .eval
  | .zero | .suc | .natRec | .numeral | .diag | .eqOp | .other => Bool.false

def isRawEval : RawMor → Bool
  | .eval _ _ => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawZero : RawMor → Bool
  | .zero => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .suc | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawSuc : RawMor → Bool
  | .suc => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .natRec _ _ _ | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawNatRec : RawMor → Bool
  | .natRec _ _ _ => true
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .true | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawSwap : RawMor → Bool
  | .fib _ _ S _ f g u v _ =>
    isRawTop S && isRawBang f && isRawBang g && isRawPi2 u && isRawPi1 v
  | .id _ | .comp _ _ _ _ _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .zero | .suc | .natRec _ _ _ | .true
  | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

def isRawNumeral : RawMor → Bool
  | .zero => true
  | .comp X Y Z f g =>
    isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f && isRawNumeral g
  | .id _ | .bang _ | .pi1 _ _ _ _ _ | .pi2 _ _ _ _ _ | .fib _ _ _ _ _ _ _ _ _
  | .eval _ _ | .curry _ _ _ _ | .suc | .natRec _ _ _ | .true
  | .chi _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => false

private theorem isRawTop_eq_rawObEq (X : RawOb) : isRawTop X = rawObEq X .top := by
  cases X <;> rfl

private theorem isRawNat_eq_rawObEq (X : RawOb) : isRawNat X = rawObEq X .nat := by
  cases X <;> rfl

private theorem isRawSuc_eq_rawMorEq (f : RawMor) : isRawSuc f = rawMorEq f .suc := by
  cases f <;> rfl

theorem matchRawNumeral_eq_none_of_not_isRawNumeral :
    ∀ (m : RawMor), isRawNumeral m = false → matchRawNumeral m = none
  | .zero, h => Bool.noConfusion h
  | .comp X Y Z f g, h => by
    dsimp only [matchRawNumeral]
    rw [← isRawTop_eq_rawObEq X, ← isRawNat_eq_rawObEq Y, ← isRawNat_eq_rawObEq Z,
      ← isRawSuc_eq_rawMorEq f]
    cases hX : isRawTop X <;> cases hY : isRawNat Y <;>
      cases hZ : isRawNat Z <;> cases hf : isRawSuc f
    all_goals try rfl
    dsimp only [isRawNumeral] at h
    rw [hX, hY, hZ, hf] at h
    have hg : isRawNumeral g = false := h
    rw [matchRawNumeral_eq_none_of_not_isRawNumeral g hg]
    rfl
  | .id _, _ | .bang _, _ | .pi1 _ _ _ _ _, _ | .pi2 _ _ _ _ _, _ | .fib _ _ _ _ _ _ _ _ _, _
  | .eval _ _, _ | .curry _ _ _ _, _ | .suc, _ | .natRec _ _ _, _ | .true, _
  | .chi _ _ _ _, _ | .omega _ _ _ _, _ | .im _ _ _, _ | .imDescParam _ _ _ _ _ _ _, _ => rfl

def morShape : RawMor → MorShape
  | .id _ => .id
  | .bang _ => .bang
  | .true => .true
  | .pi1 _ _ _ _ _ => .pi1
  | .pi2 _ _ _ _ _ => .pi2
  | .eval _ _ => .eval
  | .zero => .zero
  | .suc => .suc
  | .natRec _ _ _ => .natRec
  | .fib _ _ S _ f g u v _ =>
    if isRawTop S && isRawBang f && isRawBang g then
      if isRawId u && isRawId v then .diag
      else if isRawPi2 u && isRawPi1 v then .swap
      else .other
    else .other
  | .chi _ Y d _ =>
    if isRawProd Y && isRawDiag d then .eqOp else .other
  | .comp X Y Z f g =>
    if isRawPi1 f && isRawPi1 g then .fstCompPi1
    else if isRawPi2 f && isRawPi1 g then .sndCompPi1
    else if isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f && isRawNumeral g then .numeral
    else .other
  | .curry _ _ _ _ | .omega _ _ _ _ | .im _ _ _ | .imDescParam _ _ _ _ _ _ _ => .other

private theorem morShape_comp_cases {X Y Z : RawOb} {f g : RawMor} {P : MorShape → Bool}
    (hFst : P .fstCompPi1 = false) (hSnd : P .sndCompPi1 = false)
    (hNum : P .numeral = false) (hOth : P .other = false) :
    P (morShape (.comp X Y Z f g)) = false := by
  dsimp only [morShape]
  cases (isRawPi1 f && isRawPi1 g)
  · cases (isRawPi2 f && isRawPi1 g)
    · cases (isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f && isRawNumeral g)
      · exact hOth
      · exact hNum
    · exact hSnd
  · exact hFst

private theorem morShape_fib_cases {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    {P : MorShape → Bool}
    (hDiag : P .diag = false) (hSwap : P .swap = false) (hOth : P .other = false) :
    P (morShape (.fib X Y S Z f g u v p)) = false := by
  dsimp only [morShape]
  cases (isRawTop S && isRawBang f && isRawBang g)
  · exact hOth
  · cases (isRawId u && isRawId v)
    · cases (isRawPi2 u && isRawPi1 v)
      · exact hOth
      · exact hSwap
    · exact hDiag

private theorem morShape_chi_cases {X Y : RawOb} {d : RawMor} {m : RawProof}
    {P : MorShape → Bool}
    (hEq : P .eqOp = false) (hOth : P .other = false) :
    P (morShape (.chi X Y d m)) = false := by
  dsimp only [morShape]
  cases (isRawProd Y && isRawDiag d)
  · exact hOth
  · exact hEq

theorem morShape_isId (m : RawMor) : (morShape m).isId = isRawId m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isBang (m : RawMor) : (morShape m).isBang = isRawBang m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isTrue (m : RawMor) : (morShape m).isTrue = isRawTrue m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isPi1 (m : RawMor) : (morShape m).isPi1 = isRawPi1 m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isPi2 (m : RawMor) : (morShape m).isPi2 = isRawPi2 m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isEval (m : RawMor) : (morShape m).isEval = isRawEval m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isZero (m : RawMor) : (morShape m).isZero = isRawZero m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isSuc (m : RawMor) : (morShape m).isSuc = isRawSuc m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isNatRec (m : RawMor) : (morShape m).isNatRec = isRawNatRec m := by
  cases m with
  | comp _ _ _ f g => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isFstCompPi1 (m : RawMor) : (morShape m).isFstCompPi1 = isRawFstCompPi1 m := by
  cases m with
  | comp X Y Z f g =>
    dsimp only [morShape, isRawFstCompPi1]
    cases (isRawPi1 f && isRawPi1 g)
    · cases (isRawPi2 f && isRawPi1 g)
      · cases (isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f && isRawNumeral g) <;> rfl
      · rfl
    · rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

private theorem not_isRawPi2_of_isRawPi1 {f : RawMor} (hf : isRawPi1 f = true) :
    isRawPi2 f = false := by
  cases f with
  | pi1 _ _ _ _ _ => rfl
  | id _ | comp _ _ _ _ _ | bang _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | «true»
  | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => exact Bool.noConfusion hf

private theorem not_isRawSuc_of_isRawPi1 {f : RawMor} (hf : isRawPi1 f = true) :
    isRawSuc f = false := by
  cases f with
  | pi1 _ _ _ _ _ => rfl
  | id _ | comp _ _ _ _ _ | bang _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | «true»
  | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => exact Bool.noConfusion hf

private theorem not_isRawSuc_of_isRawPi2 {f : RawMor} (hf : isRawPi2 f = true) :
    isRawSuc f = false := by
  cases f with
  | pi2 _ _ _ _ _ => rfl
  | id _ | comp _ _ _ _ _ | bang _ | pi1 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | «true»
  | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => exact Bool.noConfusion hf

private theorem not_isRawPi2_of_isRawId {u : RawMor} (hu : isRawId u = true) :
    isRawPi2 u = false := by
  cases u with
  | id _ => rfl
  | comp _ _ _ _ _ | bang _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | «true»
  | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => exact Bool.noConfusion hu

theorem morShape_isSndCompPi1 (m : RawMor) : (morShape m).isSndCompPi1 = isRawSndCompPi1 m := by
  cases m with
  | comp X Y Z f g =>
    dsimp only [morShape, isRawSndCompPi1]
    cases h1 : (isRawPi1 f && isRawPi1 g)
    · cases (isRawPi2 f && isRawPi1 g)
      · cases (isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f && isRawNumeral g) <;> rfl
      · rfl
    · have hfn2 : isRawPi2 f = false := not_isRawPi2_of_isRawPi1 (bool_and_left'' h1)
      rw [hfn2]
      rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isDiag (m : RawMor) : (morShape m).isDiag = isRawDiag m := by
  cases m with
  | fib _ _ S _ f g u v _ =>
    dsimp only [morShape, isRawDiag]
    cases (isRawTop S && isRawBang f && isRawBang g)
    · rfl
    · cases isRawId u <;> cases isRawId v
      · cases (isRawPi2 u && isRawPi1 v) <;> rfl
      · cases (isRawPi2 u && isRawPi1 v) <;> rfl
      · cases (isRawPi2 u && isRawPi1 v) <;> rfl
      · rfl
  | comp _ _ _ _ _ => exact morShape_comp_cases rfl rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isEqOp (m : RawMor) : (morShape m).isEqOp = isRawEqOp m := by
  cases m with
  | chi _ Y d _ =>
    dsimp only [morShape, isRawEqOp]
    cases (isRawProd Y && isRawDiag d) <;> rfl
  | comp _ _ _ _ _ => exact morShape_comp_cases rfl rfl rfl rfl
  | fib _ _ _ _ _ _ _ _ _ => exact morShape_fib_cases rfl rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isSwap (m : RawMor) : (morShape m).isSwap = isRawSwap m := by
  cases m with
  | fib _ _ S _ f g u v _ =>
    dsimp only [morShape, isRawSwap]
    cases hB : (isRawTop S && isRawBang f && isRawBang g)
    · rfl
    · cases hId : (isRawId u && isRawId v)
      · cases isRawPi2 u <;> cases isRawPi1 v <;> rfl
      · have hu2 : isRawPi2 u = false := not_isRawPi2_of_isRawId (bool_and_left'' hId)
        rw [hu2]
        rfl
  | comp _ _ _ _ _ => exact morShape_comp_cases rfl rfl rfl rfl
  | chi _ _ _ _ => exact morShape_chi_cases rfl rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

theorem morShape_isNumeral (m : RawMor) :
    ((morShape m).isZero || (morShape m).isNumeral) = isRawNumeral m := by
  cases m with
  | comp X Y Z f g =>
    dsimp only [morShape, isRawNumeral]
    cases h1 : (isRawPi1 f && isRawPi1 g)
    · cases h2 : (isRawPi2 f && isRawPi1 g)
      · cases (isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f && isRawNumeral g) <;> rfl
      · have hfs : isRawSuc f = false := not_isRawSuc_of_isRawPi2 (bool_and_left'' h2)
        cases isRawTop X
        · rfl
        · cases isRawNat Y
          · rfl
          · cases isRawNat Z
            · rfl
            · rw [hfs]; rfl
    · have hfs : isRawSuc f = false := not_isRawSuc_of_isRawPi1 (bool_and_left'' h1)
      cases isRawTop X
      · rfl
      · cases isRawNat Y
        · rfl
        · cases isRawNat Z
          · rfl
          · rw [hfs]; rfl
  | fib _ _ _ _ _ _ _ _ _ =>
    dsimp only [isRawNumeral]
    rw [morShape_fib_cases (P := MorShape.isZero) rfl rfl rfl,
        morShape_fib_cases (P := MorShape.isNumeral) rfl rfl rfl]
    rfl
  | chi _ _ _ _ =>
    dsimp only [isRawNumeral]
    rw [morShape_chi_cases (P := MorShape.isZero) rfl rfl,
        morShape_chi_cases (P := MorShape.isNumeral) rfl rfl]
    rfl
  | id _ | bang _ | true | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | eval _ _ | curry _ _ _ _
  | zero | suc | natRec _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

def compMorShape (kX kY kZ : ObKind) (sf sg : Thunk MorShape) : MorShape :=
  let s1 := sf.get
  if s1.isPi1 then
    if sg.get.isPi1 then .fstCompPi1 else .other
  else if s1.isPi2 then
    if sg.get.isPi1 then .sndCompPi1 else .other
  else if kX.isTop && kY.isNat && kZ.isNat && s1.isSuc then
    let s2 := sg.get
    if s2.isZero || s2.isNumeral then .numeral else .other
  else .other

theorem compMorShape_eq (X Y Z : RawOb) (f g : RawMor)
    {sf sg : Thunk MorShape} (hsf : sf.get = morShape f) (hsg : sg.get = morShape g) :
    compMorShape (obKind X) (obKind Y) (obKind Z) sf sg = morShape (.comp X Y Z f g) := by
  dsimp only [compMorShape, morShape]
  rw [hsf, hsg, morShape_isPi1 f, morShape_isPi2 f, morShape_isPi1 g,
      obKind_isTop X, obKind_isNat Y, obKind_isNat Z, morShape_isSuc f, morShape_isNumeral g]
  cases hf1 : isRawPi1 f
  · cases hf2 : isRawPi2 f
    · cases hg1 : isRawPi1 g
      · cases (isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f) <;> cases isRawNumeral g <;> rfl
      · cases (isRawTop X && isRawNat Y && isRawNat Z && isRawSuc f) <;> cases isRawNumeral g <;> rfl
    · cases hg1 : isRawPi1 g
      · have hfs : isRawSuc f = false := not_isRawSuc_of_isRawPi2 hf2
        rw [hfs]
        cases (isRawTop X && isRawNat Y && isRawNat Z) <;> cases isRawNumeral g <;> rfl
      · rfl
  · have hf2 : isRawPi2 f = false := not_isRawPi2_of_isRawPi1 hf1
    have hfs : isRawSuc f = false := not_isRawSuc_of_isRawPi1 hf1
    rw [hf2, hfs]
    cases hg1 : isRawPi1 g
    · cases (isRawTop X && isRawNat Y && isRawNat Z) <;> cases isRawNumeral g <;> rfl
    · rfl

def fibMorShape (kS : ObKind) (fShape gShape uShape vShape : Thunk MorShape) : MorShape :=
  if kS.isTop && fShape.get.isBang && gShape.get.isBang then
    if uShape.get.isId && vShape.get.isId then .diag
    else if uShape.get.isPi2 && vShape.get.isPi1 then .swap
    else .other
  else .other

theorem fibMorShape_eq (X Y S Z : RawOb) (f g u v : RawMor) (p : RawProof)
    {fShape gShape uShape vShape : Thunk MorShape}
    (hfS : fShape.get = morShape f) (hgS : gShape.get = morShape g)
    (huS : uShape.get = morShape u) (hvS : vShape.get = morShape v) :
    fibMorShape (obKind S) fShape gShape uShape vShape =
      morShape (.fib X Y S Z f g u v p) := by
  dsimp only [fibMorShape, morShape]
  rw [obKind_isTop S, hfS, hgS, huS, hvS,
      morShape_isBang f, morShape_isBang g,
      morShape_isId u, morShape_isId v,
      morShape_isPi2 u, morShape_isPi1 v]

def chiMorShape (yIsProd : Thunk Bool) (fShape : Thunk MorShape) : MorShape :=
  if yIsProd.get && fShape.get.isDiag then .eqOp else .other

theorem chiMorShape_eq (X Y : RawOb) (f : RawMor) (m : RawProof)
    {yIsProd : Thunk Bool} {fShape : Thunk MorShape}
    (hy : yIsProd.get = isRawProd Y) (hfS : fShape.get = morShape f) :
    chiMorShape yIsProd fShape = morShape (.chi X Y f m) := by
  dsimp only [chiMorShape, morShape]
  rw [hy, hfS, morShape_isDiag f]

def isProdFibStep (kS : ObKind) (fShape gShape : Thunk MorShape) : Bool :=
  kS.isTop && fShape.get.isBang && gShape.get.isBang

theorem isProdFibStep_eq (X Y S : RawOb) (f g : RawMor)
    {kS : ObKind} {fShape gShape : Thunk MorShape}
    (hkS : kS = obKind S) (hfS : fShape.get = morShape f) (hgS : gShape.get = morShape g) :
    isProdFibStep kS fShape gShape = isRawProd (.fib X Y S f g) := by
  dsimp only [isProdFibStep, isRawProd]
  rw [hkS, hfS, hgS, obKind_isTop S, morShape_isBang f, morShape_isBang g]

def isCompEqOpFibStep (xIsProd : Thunk Bool) (kY kS : ObKind)
    (fShape gShape : Thunk MorShape) : Bool :=
  kY.isTop && kS.isOmega && fShape.get.isEqOp && gShape.get.isTrue && xIsProd.get

theorem isCompEqOpFibStep_eq (X Y S : RawOb) (f g : RawMor)
    {xIsProd : Thunk Bool} {kY kS : ObKind} {fShape gShape : Thunk MorShape}
    (hx : xIsProd.get = isRawProd X) (hkY : kY = obKind Y) (hkS : kS = obKind S)
    (hfS : fShape.get = morShape f) (hgS : gShape.get = morShape g) :
    isCompEqOpFibStep xIsProd kY kS fShape gShape = isRawCompEqOp (.fib X Y S f g) := by
  dsimp only [isCompEqOpFibStep, isRawCompEqOp]
  rw [hx, hkY, hkS, hfS, hgS, obKind_isTop Y, obKind_isOmega S, morShape_isEqOp f, morShape_isTrue g]
  cases isRawProd X <;> cases isRawTop Y <;> cases isRawOmega S <;>
    cases isRawEqOp f <;> cases isRawTrue g <;> rfl

-- ============================================================
-- Lazy Expr Composition & Nat Acceleration Shapes
-- ============================================================

private theorem perOps_stripThunks :
    ∀ (X : RawOb),
      (perOps X).sym.stripThunks = (perOps X).sym ∧
      (perOps X).trans.stripThunks = (perOps X).trans ∧
      (perOps X).dom.stripThunks = (perOps X).dom ∧
      (perOps X).cod.stripThunks = (perOps X).cod ∧
      (perOps X).lazyEq.stripThunks = (perOps X).lazyEq
  | .top => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .nat => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .omega => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .fib X Y _ _ _ =>
    let hx := perOps_stripThunks X
    let hy := perOps_stripThunks Y
    ⟨by dsimp only [perOps, Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4, Expr.fth4]
        rw [hx.1, hy.1],
     by dsimp only [perOps, Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4, Expr.fth4]
        rw [hx.2.1, hy.2.1],
     by dsimp only [perOps, Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4]
        rw [hx.2.2.1, hy.2.2.1],
     by dsimp only [perOps, Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.fth4]
        rw [hx.2.2.2.1, hy.2.2.2.1],
     by dsimp only [perOps, Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4, Expr.fth4]
        rw [hx.2.2.2.2, hy.2.2.2.2]⟩
  | .exp Y X =>
    let hy := perOps_stripThunks Y
    let hx := perOps_stripThunks X
    ⟨by dsimp only [perOps, Expr.stripThunks, Expr.tuple3, Expr.fst3, Expr.snd3, Expr.thd3]
        rw [hy.1, hx.1],
     by dsimp only [perOps, Expr.stripThunks, Expr.app2, Expr.tuple3, Expr.fst3, Expr.snd3, Expr.thd3]
        rw [hy.2.1, hx.2.2.1],
     rfl,
     rfl,
     rfl⟩

theorem perOps_sym_stripThunks (X : RawOb) : (perOps X).sym.stripThunks = (perOps X).sym :=
  (perOps_stripThunks X).1

theorem perOps_trans_stripThunks (X : RawOb) : (perOps X).trans.stripThunks = (perOps X).trans :=
  (perOps_stripThunks X).2.1

theorem perOps_dom_stripThunks (X : RawOb) : (perOps X).dom.stripThunks = (perOps X).dom :=
  (perOps_stripThunks X).2.2.1

theorem perOps_cod_stripThunks (X : RawOb) : (perOps X).cod.stripThunks = (perOps X).cod :=
  (perOps_stripThunks X).2.2.2.1

theorem perOps_lazyEq_stripThunks (X : RawOb) : (perOps X).lazyEq.stripThunks = (perOps X).lazyEq :=
  (perOps_stripThunks X).2.2.2.2

private theorem if_bool_true {α : Type _} (t e : α) : (if true = true then t else e) = t := rfl
private theorem if_bool_false {α : Type _} (t e : α) : (if false = true then t else e) = e := rfl

private theorem b_and_ff : (false && false) = false := rfl
private theorem b_and_ft : (false && true) = false := rfl
private theorem b_and_tf : (true && false) = false := rfl
private theorem b_and_tt : (true && true) = true := rfl

private theorem stripThunks_ite (c : Bool) (t e : Expr) :
    (if c then t else e).stripThunks = if c then t.stripThunks else e.stripThunks := by
  cases c <;> rfl

private theorem thunk_fn_eq {α : Type _} (t : Thunk α) : t.fn () = t.get := by
  cases t; rfl

private theorem ite_some_stripThunks {c : Bool} {e : Expr} {rest : Option Expr} {fast : Expr}
    (he : e.stripThunks = e) (hr : rest = some fast → fast.stripThunks = fast)
    (h : (if c = true then some e else rest) = some fast) : fast.stripThunks = fast := by
  cases c with
  | false => rw [if_bool_false] at h; exact hr h
  | true => rw [if_bool_true] at h; cases h; exact he

theorem accelerateNatComp?_stripThunks (X Y : RawOb) (f g : RawMor) {fast : Expr}
    (h : accelerateNatComp? X Y f g = some fast) : fast.stripThunks = fast := by
  dsimp only [accelerateNatComp?] at h
  exact ite_some_stripThunks rfl (fun h =>
    ite_some_stripThunks rfl (fun h =>
      ite_some_stripThunks rfl (fun h =>
        ite_some_stripThunks rfl (fun h =>
          ite_some_stripThunks rfl (fun h =>
            ite_some_stripThunks rfl (fun h =>
              ite_some_stripThunks rfl (fun h =>
                ite_some_stripThunks rfl (fun h =>
                  ite_some_stripThunks rfl (fun h =>
                    ite_some_stripThunks rfl (fun h => by
                      cases hc : (rawObEq X .top && rawObEq Y .nat && rawMorEq f .suc)
                      · rw [hc, if_bool_false] at h; cases h
                      · rw [hc, if_bool_true] at h
                        cases hm : matchRawNumeral g with
                        | none => rw [hm] at h; cases h
                        | some n => rw [hm] at h; cases h; rfl) h) h) h) h) h) h) h) h) h) h

def compExprShape (sf sg : Thunk MorShape) (cf cg : Thunk Expr) : Expr :=
  if sf.get.isId then .thunk cg
  else if sg.get.isId then .thunk cf
  else .clam (.app (.thunk cf) (.app (.thunk cg) (.var 0)))

def compExprLShape (sf : Thunk MorShape) (cf cg : Thunk Expr) : Expr :=
  if sf.get.isId then .thunk cg
  else .clam (.app (.thunk cf) (.app (.thunk cg) (.var 0)))

def compExprRShape (sg : Thunk MorShape) (cf cg : Thunk Expr) : Expr :=
  if sg.get.isId then .thunk cf
  else .clam (.app (.thunk cf) (.app (.thunk cg) (.var 0)))

def matchDiagEqProjShape (xIsCompEqOp : Thunk Bool) (sf sh : Thunk MorShape) : Bool :=
  xIsCompEqOp.get && sf.get.isFstCompPi1 && sh.get.isSndCompPi1

theorem compExprShape_eq {f g : RawMor} {sf sg : Thunk MorShape}
    {cf cg : Thunk Expr} {cfV cgV : Expr}
    (hsf : sf.get = morShape f) (hsg : sg.get = morShape g)
    (hcf : cf.get.stripThunks = cfV) (hcg : cg.get.stripThunks = cgV) :
    (compExprShape sf sg cf cg).stripThunks = compExpr f g cfV cgV := by
  dsimp only [compExprShape, compExpr]
  rw [hsf, hsg, morShape_isId f, morShape_isId g]
  cases isRawId f
  · rw [if_bool_false, if_bool_false]
    cases isRawId g
    · rw [if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks]
      rw [thunk_fn_eq, thunk_fn_eq, hcf, hcg]
    · rw [if_bool_true, if_bool_true, Expr.stripThunks_thunk, hcf]
  · rw [if_bool_true, if_bool_true, Expr.stripThunks_thunk, hcg]

theorem compExprLShape_eq {f : RawMor} {sf : Thunk MorShape}
    {cf cg : Thunk Expr} {cfV cgV : Expr}
    (hsf : sf.get = morShape f) (hcf : cf.get.stripThunks = cfV) (hcg : cg.get.stripThunks = cgV) :
    (compExprLShape sf cf cg).stripThunks = compExprL f cfV cgV := by
  dsimp only [compExprLShape, compExprL]
  rw [hsf, morShape_isId f]
  cases isRawId f
  · rw [if_bool_false, if_bool_false]
    dsimp only [Expr.stripThunks]
    rw [thunk_fn_eq, thunk_fn_eq, hcf, hcg]
  · rw [if_bool_true, if_bool_true, Expr.stripThunks_thunk, hcg]

theorem compExprRShape_eq {g : RawMor} {sg : Thunk MorShape}
    {cf cg : Thunk Expr} {cfV cgV : Expr}
    (hsg : sg.get = morShape g) (hcf : cf.get.stripThunks = cfV) (hcg : cg.get.stripThunks = cgV) :
    (compExprRShape sg cf cg).stripThunks = compExprR g cfV cgV := by
  dsimp only [compExprRShape, compExprR]
  rw [hsg, morShape_isId g]
  cases isRawId g
  · rw [if_bool_false, if_bool_false]
    dsimp only [Expr.stripThunks]
    rw [thunk_fn_eq, thunk_fn_eq, hcf, hcg]
  · rw [if_bool_true, if_bool_true, Expr.stripThunks_thunk, hcf]

theorem matchDiagEqProjShape_eq (X : RawOb) {f h : RawMor}
    {xIsCompEqOp : Thunk Bool} {sf sh : Thunk MorShape}
    (hx : xIsCompEqOp.get = isRawCompEqOp X)
    (hsf : sf.get = morShape f) (hsh : sh.get = morShape h) :
    matchDiagEqProjShape xIsCompEqOp sf sh = matchDiagEqProj X f h := by
  dsimp only [matchDiagEqProjShape, matchDiagEqProj]
  rw [hx, hsf, hsh, morShape_isFstCompPi1 f, morShape_isSndCompPi1 h]

def natProdNatRaw : RawOb := prodRaw .nat .nat
def natProdNatProdRaw : RawOb := prodRaw .nat natProdNatRaw
def natExpNatRaw : RawOb := .exp .nat .nat
def natExpNatProdRaw : RawOb := .exp .nat natProdNatRaw
def natExpNatProdNatRaw : RawOb := prodRaw (.exp .nat .nat) .nat
def natExpNatProdProdRaw : RawOb := prodRaw (.exp .nat natProdNatRaw) natProdNatRaw

inductive NatObShape : Type where
  | top               : NatObShape
  | nat               : NatObShape
  | natProdNat        : NatObShape
  | natProdNatProd    : NatObShape
  | natExpNat         : NatObShape
  | natExpNatProd     : NatObShape
  | natExpNatProdNat  : NatObShape
  | natExpNatProdProd : NatObShape
  | other             : NatObShape
  deriving Repr

def natObShape : RawOb → NatObShape
  | .top => .top
  | .nat => .nat
  | .omega => .other
  | .exp Y X =>
    match natObShape Y with
    | .nat =>
      match natObShape X with
      | .nat => .natExpNat
      | .natProdNat => .natExpNatProd
      | .top | .natProdNatProd | .natExpNat | .natExpNatProd
      | .natExpNatProdNat | .natExpNatProdProd | .other => .other
    | .top | .natProdNat | .natProdNatProd | .natExpNat | .natExpNatProd
    | .natExpNatProdNat | .natExpNatProdProd | .other => .other
  | .fib X Y S f g =>
    if !isRawTop S then .other
    else
      match natObShape X with
      | .nat =>
        match natObShape Y with
        | .nat =>
          if rawMorEq f (.bang .nat) && rawMorEq g (.bang .nat) then .natProdNat else .other
        | .natProdNat =>
          if rawMorEq f (.bang .nat) && rawMorEq g (.bang natProdNatRaw) then .natProdNatProd else .other
        | .top | .natProdNatProd | .natExpNat | .natExpNatProd
        | .natExpNatProdNat | .natExpNatProdProd | .other => .other
      | .natExpNat =>
        match natObShape Y with
        | .nat =>
          if rawMorEq f (.bang natExpNatRaw) && rawMorEq g (.bang .nat) then .natExpNatProdNat else .other
        | .top | .natProdNat | .natProdNatProd | .natExpNat
        | .natExpNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => .other
      | .natExpNatProd =>
        match natObShape Y with
        | .natProdNat =>
          if rawMorEq f (.bang natExpNatProdRaw) && rawMorEq g (.bang natProdNatRaw) then
            .natExpNatProdProd
          else .other
        | .top | .nat | .natProdNatProd | .natExpNat
        | .natExpNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => .other
      | .top | .natProdNat | .natProdNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => .other

def expNatObShapeStep (nsY nsX : Thunk NatObShape) : NatObShape :=
  match nsY.get with
  | .nat =>
    match nsX.get with
    | .nat => .natExpNat
    | .natProdNat => .natExpNatProd
    | .top | .natProdNatProd | .natExpNat | .natExpNatProd
    | .natExpNatProdNat | .natExpNatProdProd | .other => .other
  | .top | .natProdNat | .natProdNatProd | .natExpNat | .natExpNatProd
  | .natExpNatProdNat | .natExpNatProdProd | .other => .other

theorem expNatObShapeStep_eq {Y X : RawOb} {nsY nsX : Thunk NatObShape}
    (hY : nsY.get = natObShape Y) (hX : nsX.get = natObShape X) :
    expNatObShapeStep nsY nsX = natObShape (.exp Y X) := by
  dsimp only [expNatObShapeStep, natObShape]
  rw [hY, hX]

private theorem rawMorEq_bang_of_isRawBang_false (f : RawMor) (A : RawOb)
    (hf : isRawBang f = false) : rawMorEq f (.bang A) = false := by
  cases f with
  | bang _ => exact Bool.noConfusion hf
  | id _ | comp _ _ _ _ _ | pi1 _ _ _ _ _ | pi2 _ _ _ _ _ | fib _ _ _ _ _ _ _ _ _
  | eval _ _ | curry _ _ _ _ | zero | suc | natRec _ _ _ | «true»
  | chi _ _ _ _ | omega _ _ _ _ | im _ _ _ | imDescParam _ _ _ _ _ _ _ => rfl

def fibNatObShapeStep (kS : ObKind) (nsX nsY : Thunk NatObShape)
    (fShape gShape : Thunk MorShape) (fRaw gRaw : Thunk RawMor) : NatObShape :=
  if !kS.isTop then .other
  else
    match nsX.get with
    | .nat =>
      match nsY.get with
      | .nat =>
        if fShape.get.isBang && gShape.get.isBang then
          if rawMorEq fRaw.get (.bang .nat) && rawMorEq gRaw.get (.bang .nat) then
            .natProdNat
          else .other
        else .other
      | .natProdNat =>
        if fShape.get.isBang && gShape.get.isBang then
          if rawMorEq fRaw.get (.bang .nat) && rawMorEq gRaw.get (.bang natProdNatRaw) then
            .natProdNatProd
          else .other
        else .other
      | .top | .natProdNatProd | .natExpNat | .natExpNatProd
      | .natExpNatProdNat | .natExpNatProdProd | .other => .other
    | .natExpNat =>
      match nsY.get with
      | .nat =>
        if fShape.get.isBang && gShape.get.isBang then
          if rawMorEq fRaw.get (.bang natExpNatRaw) && rawMorEq gRaw.get (.bang .nat) then
            .natExpNatProdNat
          else .other
        else .other
      | .top | .natProdNat | .natProdNatProd | .natExpNat
      | .natExpNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => .other
    | .natExpNatProd =>
      match nsY.get with
      | .natProdNat =>
        if fShape.get.isBang && gShape.get.isBang then
          if rawMorEq fRaw.get (.bang natExpNatProdRaw) && rawMorEq gRaw.get (.bang natProdNatRaw) then
            .natExpNatProdProd
          else .other
        else .other
      | .top | .nat | .natProdNatProd | .natExpNat
      | .natExpNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => .other
    | .top | .natProdNat | .natProdNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => .other

private theorem bang_pair_eq_of_shape {f g : RawMor} (A B : RawOb)
    (hfS : (morShape f).isBang = false ∨ (morShape g).isBang = false) :
    (rawMorEq f (.bang A) && rawMorEq g (.bang B)) = false := by
  rw [morShape_isBang f, morShape_isBang g] at hfS
  cases hfS with
  | inl hf =>
    rw [rawMorEq_bang_of_isRawBang_false f A hf]
    rfl
  | inr hg =>
    rw [rawMorEq_bang_of_isRawBang_false g B hg]
    cases rawMorEq f (.bang A) <;> rfl

theorem fibNatObShapeStep_eq (S : RawOb) (f g : RawMor) {X Y : RawOb}
    {kS : ObKind} {nsX nsY : Thunk NatObShape}
    {fShape gShape : Thunk MorShape} {fRaw gRaw : Thunk RawMor}
    (hkS : kS = obKind S) (hX : nsX.get = natObShape X) (hY : nsY.get = natObShape Y)
    (hfS : fShape.get = morShape f) (hgS : gShape.get = morShape g)
    (hfRaw : fRaw.get = f) (hgRaw : gRaw.get = g) :
    fibNatObShapeStep kS nsX nsY fShape gShape fRaw gRaw = natObShape (.fib X Y S f g) := by
  dsimp only [fibNatObShapeStep, natObShape]
  rw [hkS, obKind_isTop S, hX, hY, hfS, hgS, hfRaw, hgRaw]
  cases isRawTop S
  · rfl
  · cases natObShape X
    all_goals try rfl
    · cases natObShape Y
      all_goals try rfl
      · cases hfb : (morShape f).isBang
        · rw [bang_pair_eq_of_shape .nat .nat (Or.inl hfb)]; rfl
        · cases hgb : (morShape g).isBang
          · rw [bang_pair_eq_of_shape .nat .nat (Or.inr hgb)]; rfl
          · rfl
      · cases hfb : (morShape f).isBang
        · rw [bang_pair_eq_of_shape .nat natProdNatRaw (Or.inl hfb)]; rfl
        · cases hgb : (morShape g).isBang
          · rw [bang_pair_eq_of_shape .nat natProdNatRaw (Or.inr hgb)]; rfl
          · rfl
    · cases natObShape Y
      all_goals try rfl
      · cases hfb : (morShape f).isBang
        · rw [bang_pair_eq_of_shape natExpNatRaw .nat (Or.inl hfb)]; rfl
        · cases hgb : (morShape g).isBang
          · rw [bang_pair_eq_of_shape natExpNatRaw .nat (Or.inr hgb)]; rfl
          · rfl
    · cases natObShape Y
      all_goals try rfl
      · cases hfb : (morShape f).isBang
        · rw [bang_pair_eq_of_shape natExpNatProdRaw natProdNatRaw (Or.inl hfb)]; rfl
        · cases hgb : (morShape g).isBang
          · rw [bang_pair_eq_of_shape natExpNatProdRaw natProdNatRaw (Or.inr hgb)]; rfl
          · rfl

private theorem isRawTop_eq_true_elim : ∀ {S : RawOb}, isRawTop S = true → S = .top
  | .top, _ => rfl
  | .nat, h | .omega, h | .fib _ _ _ _ _, h | .exp _ _, h => Bool.noConfusion h

private theorem natObShape_spec :
    ∀ (X : RawOb),
      (natObShape X = .top → X = .top) ∧
      (natObShape X = .nat → X = .nat) ∧
      (natObShape X = .natProdNat → X = natProdNatRaw) ∧
      (natObShape X = .natProdNatProd → X = natProdNatProdRaw) ∧
      (natObShape X = .natExpNat → X = natExpNatRaw) ∧
      (natObShape X = .natExpNatProd → X = natExpNatProdRaw) ∧
      (natObShape X = .natExpNatProdNat → X = natExpNatProdNatRaw) ∧
      (natObShape X = .natExpNatProdProd → X = natExpNatProdProdRaw)
  | .top =>
    ⟨fun _ => rfl, fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h⟩
  | .nat =>
    ⟨fun h => NatObShape.noConfusion h, fun _ => rfl, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h⟩
  | .omega =>
    ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
     fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
  | .exp Y X => by
    have ihY := natObShape_spec Y
    have ihX := natObShape_spec X
    dsimp only [natObShape]
    cases hsY : natObShape Y
    all_goals try exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
      fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
      fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
      fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
    have hY := ihY.2.1 hsY
    cases hsX : natObShape X
    all_goals try exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
      fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
      fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
      fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
    · have hX := ihX.2.1 hsX
      refine ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h, ?_,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h⟩
      intro _
      rw [hY, hX]
      rfl
    · have hX := ihX.2.2.1 hsX
      refine ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, ?_,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
      intro _
      rw [hY, hX]
      rfl
  | .fib X Y S f g => by
    have ihX := natObShape_spec X
    have ihY := natObShape_spec Y
    dsimp only [natObShape]
    cases hTop : isRawTop S
    · exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
    · have hS := isRawTop_eq_true_elim hTop
      cases hsX : natObShape X
      all_goals try exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
        fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
      · have hX := ihX.2.1 hsX
        cases hsY : natObShape Y
        all_goals try exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
        · have hY := ihY.2.1 hsY
          cases hfg : rawMorEq f (.bang .nat) && rawMorEq g (.bang .nat)
          · exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
          · have hf := rawMorEq_eq (bool_and_left'' hfg)
            have hg := rawMorEq_eq (bool_and_right'' hfg)
            refine ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h, ?_,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h⟩
            intro _
            rw [hX, hY, hS, hf, hg]
            rfl
        · have hY := ihY.2.2.1 hsY
          cases hfg : rawMorEq f (.bang .nat) && rawMorEq g (.bang natProdNatRaw)
          · exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
          · have hf := rawMorEq_eq (bool_and_left'' hfg)
            have hg := rawMorEq_eq (bool_and_right'' hfg)
            refine ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, ?_, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
              fun h => NatObShape.noConfusion h⟩
            intro _
            rw [hX, hY, hS, hf, hg]
            rfl
      · have hX := ihX.2.2.2.2.1 hsX
        cases hsY : natObShape Y
        all_goals try exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
        have hY := ihY.2.1 hsY
        cases hfg : rawMorEq f (.bang natExpNatRaw) && rawMorEq g (.bang .nat)
        · exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
        · have hf := rawMorEq_eq (bool_and_left'' hfg)
          have hg := rawMorEq_eq (bool_and_right'' hfg)
          refine ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h, ?_,
            fun h => NatObShape.noConfusion h⟩
          intro _
          rw [hX, hY, hS, hf, hg]
          rfl
      · have hX := ihX.2.2.2.2.2.1 hsX
        cases hsY : natObShape Y
        all_goals try exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
          fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
        have hY := ihY.2.2.1 hsY
        cases hfg : rawMorEq f (.bang natExpNatProdRaw) && rawMorEq g (.bang natProdNatRaw)
        · exact ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h⟩
        · have hf := rawMorEq_eq (bool_and_left'' hfg)
          have hg := rawMorEq_eq (bool_and_right'' hfg)
          refine ⟨fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, fun h => NatObShape.noConfusion h,
            fun h => NatObShape.noConfusion h, ?_⟩
          intro _
          rw [hX, hY, hS, hf, hg]
          rfl

theorem natObShape_eq_top {X : RawOb} (h : natObShape X = .top) : X = .top :=
  (natObShape_spec X).1 h

theorem natObShape_eq_nat {X : RawOb} (h : natObShape X = .nat) : X = .nat :=
  (natObShape_spec X).2.1 h

theorem natObShape_eq_natProdNat {X : RawOb} (h : natObShape X = .natProdNat) : X = natProdNatRaw :=
  (natObShape_spec X).2.2.1 h

theorem natObShape_eq_natProdNatProd {X : RawOb} (h : natObShape X = .natProdNatProd) :
    X = natProdNatProdRaw :=
  (natObShape_spec X).2.2.2.1 h

theorem natObShape_eq_natExpNat {X : RawOb} (h : natObShape X = .natExpNat) : X = natExpNatRaw :=
  (natObShape_spec X).2.2.2.2.1 h

theorem natObShape_eq_natExpNatProd {X : RawOb} (h : natObShape X = .natExpNatProd) :
    X = natExpNatProdRaw :=
  (natObShape_spec X).2.2.2.2.2.1 h

theorem natObShape_eq_natExpNatProdNat {X : RawOb} (h : natObShape X = .natExpNatProdNat) :
    X = natExpNatProdNatRaw :=
  (natObShape_spec X).2.2.2.2.2.2.1 h

theorem natObShape_eq_natExpNatProdProd {X : RawOb} (h : natObShape X = .natExpNatProdProd) :
    X = natExpNatProdProdRaw :=
  (natObShape_spec X).2.2.2.2.2.2.2 h

def accelerateNatCompThunk? (nsX nsY : Thunk NatObShape)
    (fShape gShape : Thunk MorShape) (fRaw gRaw : Thunk RawMor) : Option Expr :=
  match nsX.get with
  | .top =>
    match nsY.get with
    | .nat =>
      if fShape.get.isSuc then
        let gs := gShape.get
        if gs.isZero || gs.isNumeral then
          match matchRawNumeral gRaw.get with
          | some n => some (.clam (.natLit (n + 1)))
          | none => none
        else none
      else none
    | .top | .natProdNat | .natProdNatProd | .natExpNat | .natExpNatProd
    | .natExpNatProdNat | .natExpNatProdProd | .other => none
  | .nat =>
    match nsY.get with
    | .natProdNat =>
      let fs := fShape.get
      if (fs.isPi1 || fs.isPi2) && gShape.get.isNatRec then
        let m := RawMor.comp .nat natProdNatRaw .nat fRaw.get gRaw.get
        if fs.isPi1 then
          if rawMorEq m predRawRaw then
            some (.clam (.natBin .sub (.var 0) (.natLit 1)))
          else none
        else
          if rawMorEq m isqrtRaw then
            some (.clam (.natSqrt (.var 0)))
          else none
      else none
    | .natProdNatProd =>
      if fShape.get.isPi1 && gShape.get.isNatRec then
        let m := RawMor.comp .nat natProdNatProdRaw .nat fRaw.get gRaw.get
        if rawMorEq m expBoundLinRaw then
          some (.clam (.natBitLen (.var 0)))
        else none
      else none
    | .top | .nat | .natExpNat | .natExpNatProd
    | .natExpNatProdNat | .natExpNatProdProd | .other => none
  | .natProdNat =>
    match nsY.get with
    | .natExpNatProdNat =>
      if fShape.get.isEval then
        let m := RawMor.comp natProdNatRaw natExpNatProdNatRaw .nat fRaw.get gRaw.get
        if rawMorEq m addRaw then
          some (.clam (.natBin .add (.fst4 (.var 0)) (.snd4 (.var 0))))
        else if rawMorEq m mulRaw then
          some (.clam (.natBin .mul (.fst4 (.var 0)) (.snd4 (.var 0))))
        else none
      else none
    | .natProdNat =>
      if gShape.get.isSwap then
        let m := RawMor.comp natProdNatRaw natProdNatRaw .nat fRaw.get gRaw.get
        if rawMorEq m monusRaw then
          some (.clam (.natBin .sub (.fst4 (.var 0)) (.snd4 (.var 0))))
        else none
      else none
    | .natProdNatProd =>
      let f := fRaw.get
      if rawMorEq f condNatRaw then
        let g := gRaw.get
        let m := RawMor.comp natProdNatRaw natProdNatProdRaw .nat f g
        if rawMorEq m eqBoolNatRaw then
          some (.clam (.natBin .eqBool (.fst4 (.var 0)) (.snd4 (.var 0))))
        else if rawMorEq m natDivRaw then
          some (.clam (.natBin .div (.fst4 (.var 0)) (.snd4 (.var 0))))
        else if rawMorEq m natModRaw then
          some (.clam (.natBin .mod (.fst4 (.var 0)) (.snd4 (.var 0))))
        else none
      else none
    | .top | .nat | .natExpNat | .natExpNatProd | .natExpNatProdProd | .other => none
  | .natProdNatProd =>
    match nsY.get with
    | .natExpNatProdProd =>
      if fShape.get.isEval then
        let m := RawMor.comp natProdNatProdRaw natExpNatProdProdRaw .nat fRaw.get gRaw.get
        if rawMorEq m condNatRaw then
          some (.clam (.natIfZero (.fst4 (.var 0)) (.fst4 (.snd4 (.var 0))) (.snd4 (.snd4 (.var 0)))))
        else none
      else none
    | .top | .nat | .natProdNat | .natProdNatProd | .natExpNat | .natExpNatProd
    | .natExpNatProdNat | .other => none
  | .natExpNat | .natExpNatProd | .natExpNatProdNat | .natExpNatProdProd | .other => none

private theorem isRawNumeral_true_of_matchRawNumeral_some :
    ∀ {g : RawMor} {n : Nat}, matchRawNumeral g = some n → isRawNumeral g = true
  | g, n, h => by
    cases hNum : isRawNumeral g
    · rw [matchRawNumeral_eq_none_of_not_isRawNumeral g hNum] at h
      cases h
    · rfl

private theorem accelerateNatComp?_eq_none_of_guards {X Y : RawOb} {f g : RawMor}
    (hAdd : ¬(natObShape X = .natProdNat ∧ natObShape Y = .natExpNatProdNat ∧ isRawEval f = true))
    (hMul : ¬(natObShape X = .natProdNat ∧ natObShape Y = .natExpNatProdNat ∧ isRawEval f = true))
    (hPred : ¬(natObShape X = .nat ∧ natObShape Y = .natProdNat ∧ isRawPi1 f = true ∧ isRawNatRec g = true))
    (hMonus : ¬(natObShape X = .natProdNat ∧ natObShape Y = .natProdNat ∧ isRawSwap g = true))
    (hCond : ¬(natObShape X = .natProdNatProd ∧ natObShape Y = .natExpNatProdProd ∧ isRawEval f = true))
    (hEqBool : ¬(natObShape X = .natProdNat ∧ natObShape Y = .natProdNatProd ∧ rawMorEq f condNatRaw = true))
    (hDiv : ¬(natObShape X = .natProdNat ∧ natObShape Y = .natProdNatProd ∧ rawMorEq f condNatRaw = true))
    (hMod : ¬(natObShape X = .natProdNat ∧ natObShape Y = .natProdNatProd ∧ rawMorEq f condNatRaw = true))
    (hSqrt : ¬(natObShape X = .nat ∧ natObShape Y = .natProdNat ∧ isRawPi2 f = true ∧ isRawNatRec g = true))
    (hBitLen : ¬(natObShape X = .nat ∧ natObShape Y = .natProdNatProd ∧ isRawPi1 f = true ∧ isRawNatRec g = true))
    (hSuc : ¬(natObShape X = .top ∧ natObShape Y = .nat ∧ isRawSuc f = true ∧ isRawNumeral g = true)) :
    accelerateNatComp? X Y f g = none := by
  dsimp only [accelerateNatComp?]
  cases h1 : rawMorEq (RawMor.comp X Y .nat f g) addRaw
  · cases h2 : rawMorEq (RawMor.comp X Y .nat f g) mulRaw
    · cases h3 : rawMorEq (RawMor.comp X Y .nat f g) predRawRaw
      · cases h4 : rawMorEq (RawMor.comp X Y .nat f g) monusRaw
        · cases h5 : rawMorEq (RawMor.comp X Y .nat f g) condNatRaw
          · cases h6 : rawMorEq (RawMor.comp X Y .nat f g) eqBoolNatRaw
            · cases h7 : rawMorEq (RawMor.comp X Y .nat f g) natDivRaw
              · cases h8 : rawMorEq (RawMor.comp X Y .nat f g) natModRaw
                · cases h9 : rawMorEq (RawMor.comp X Y .nat f g) isqrtRaw
                  · cases hBL : rawMorEq (RawMor.comp X Y .nat f g) expBoundLinRaw
                    · cases h10 : (rawObEq X .top && rawObEq Y .nat && rawMorEq f .suc)
                      · rfl
                      · have hX := rawObEq_eq (bool_and_left'' (bool_and_left'' h10))
                        have hY := rawObEq_eq (bool_and_right'' (bool_and_left'' h10))
                        have hf := rawMorEq_eq (bool_and_right'' h10)
                        cases hNum : matchRawNumeral g
                        · rfl
                        · exact False.elim (hSuc ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl,
                            isRawNumeral_true_of_matchRawNumeral_some hNum⟩)
                    · have hm := rawMorEq_eq hBL
                      injection hm with hX hY hZ hf hg
                      exact False.elim (hBitLen ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl, by rw [hg]; rfl⟩)
                  · have hm := rawMorEq_eq h9
                    injection hm with hX hY hZ hf hg
                    exact False.elim (hSqrt ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl, by rw [hg]; rfl⟩)
                · have hm := rawMorEq_eq h8
                  injection hm with hX hY hZ hf hg
                  exact False.elim (hMod ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl⟩)
              · have hm := rawMorEq_eq h7
                injection hm with hX hY hZ hf hg
                exact False.elim (hDiv ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl⟩)
            · have hm := rawMorEq_eq h6
              injection hm with hX hY hZ hf hg
              exact False.elim (hEqBool ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl⟩)
          · have hm := rawMorEq_eq h5
            injection hm with hX hY hZ hf hg
            exact False.elim (hCond ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl⟩)
        · have hm := rawMorEq_eq h4
          injection hm with hX hY hZ hf hg
          exact False.elim (hMonus ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hg]; rfl⟩)
      · have hm := rawMorEq_eq h3
        injection hm with hX hY hZ hf hg
        exact False.elim (hPred ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl, by rw [hg]; rfl⟩)
    · have hm := rawMorEq_eq h2
      injection hm with hX hY hZ hf hg
      exact False.elim (hMul ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl⟩)
  · have hm := rawMorEq_eq h1
    injection hm with hX hY hZ hf hg
    exact False.elim (hAdd ⟨by rw [hX]; rfl, by rw [hY]; rfl, by rw [hf]; rfl⟩)

private theorem isqrt_eq_false_of_isRawPi1 {f g : RawMor} (hf : isRawPi1 f = true) :
    rawMorEq (.comp .nat natProdNatRaw .nat f g) isqrtRaw = false := by
  cases h : rawMorEq (.comp .nat natProdNatRaw .nat f g) isqrtRaw
  · rfl
  · have hm := rawMorEq_eq h
    injection hm with _ _ _ hfg _
    rw [hfg] at hf
    exact Bool.noConfusion hf

private theorem pred_eq_false_of_isRawPi2 {f g : RawMor} (hf : isRawPi2 f = true) :
    rawMorEq (.comp .nat natProdNatRaw .nat f g) predRawRaw = false := by
  cases h : rawMorEq (.comp .nat natProdNatRaw .nat f g) predRawRaw
  · rfl
  · have hm := rawMorEq_eq h
    injection hm with _ _ _ hfg _
    rw [hfg] at hf
    exact Bool.noConfusion hf

private theorem eqBool_eq_false_of_cond_false {f g : RawMor} (hf : rawMorEq f condNatRaw = false) :
    rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) eqBoolNatRaw = false := by
  cases h : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) eqBoolNatRaw
  · rfl
  · have hm := rawMorEq_eq h
    injection hm with _ _ _ hfg _
    rw [hfg] at hf
    exact Bool.noConfusion hf

private theorem natDiv_eq_false_of_cond_false {f g : RawMor} (hf : rawMorEq f condNatRaw = false) :
    rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) natDivRaw = false := by
  cases h : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) natDivRaw
  · rfl
  · have hm := rawMorEq_eq h
    injection hm with _ _ _ hfg _
    rw [hfg] at hf
    exact Bool.noConfusion hf

private theorem natMod_eq_false_of_cond_false {f g : RawMor} (hf : rawMorEq f condNatRaw = false) :
    rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) natModRaw = false := by
  cases h : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) natModRaw
  · rfl
  · have hm := rawMorEq_eq h
    injection hm with _ _ _ hfg _
    rw [hfg] at hf
    exact Bool.noConfusion hf

theorem accelerateNatCompThunk?_eq (X Y : RawOb) {f g : RawMor}
    {nsX nsY : Thunk NatObShape} {fShape gShape : Thunk MorShape} {fRaw gRaw : Thunk RawMor}
    (hnsX : nsX.get = natObShape X) (hnsY : nsY.get = natObShape Y)
    (hfS : fShape.get = morShape f) (hgS : gShape.get = morShape g)
    (hfRaw : fRaw.get = f) (hgRaw : gRaw.get = g) :
    accelerateNatCompThunk? nsX nsY fShape gShape fRaw gRaw = accelerateNatComp? X Y f g := by
  dsimp only [accelerateNatCompThunk?]
  rw [hnsX, hnsY, hfS, hgS, hfRaw, hgRaw,
      morShape_isSuc f, morShape_isNumeral g,
      morShape_isPi1 f, morShape_isPi2 f, morShape_isNatRec g,
      morShape_isEval f, morShape_isSwap g]
  cases hSX : natObShape X
  · cases hSY : natObShape Y
    all_goals try exact (accelerateNatComp?_eq_none_of_guards
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)).symm
    have hX := natObShape_eq_top hSX
    have hY := natObShape_eq_nat hSY
    subst hX hY
    dsimp only [accelerateNatComp?]
    have e1 : rawMorEq (.comp .top .nat .nat f g) addRaw = false := rfl
    have e2 : rawMorEq (.comp .top .nat .nat f g) mulRaw = false := rfl
    have e3 : rawMorEq (.comp .top .nat .nat f g) predRawRaw = false := rfl
    have e4 : rawMorEq (.comp .top .nat .nat f g) monusRaw = false := rfl
    have e5 : rawMorEq (.comp .top .nat .nat f g) condNatRaw = false := rfl
    have e6 : rawMorEq (.comp .top .nat .nat f g) eqBoolNatRaw = false := rfl
    have e7 : rawMorEq (.comp .top .nat .nat f g) natDivRaw = false := rfl
    have e8 : rawMorEq (.comp .top .nat .nat f g) natModRaw = false := rfl
    have e9 : rawMorEq (.comp .top .nat .nat f g) isqrtRaw = false := rfl
    have e10 : rawMorEq (.comp .top .nat .nat f g) expBoundLinRaw = false := rfl
    have eTop : rawObEq .top .top = true := rfl
    have eNat : rawObEq .nat .nat = true := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, eTop, eNat, ← isRawSuc_eq_rawMorEq f]
    cases hfSuc : isRawSuc f
    · rfl
    · cases hgNum : isRawNumeral g
      · rw [matchRawNumeral_eq_none_of_not_isRawNumeral g hgNum]
        rfl
      · rfl
  · cases hSY : natObShape Y
    all_goals try exact (accelerateNatComp?_eq_none_of_guards
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
    · have hX := natObShape_eq_nat hSX
      have hY := natObShape_eq_natProdNat hSY
      cases hRec : isRawNatRec g
      · cases isRawPi1 f <;> cases isRawPi2 f <;> exact (accelerateNatComp?_eq_none_of_guards
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hRec] at h; exact Bool.noConfusion h.2.2.2)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hRec] at h; exact Bool.noConfusion h.2.2.2)
          (by intro h; rw [hRec] at h; exact Bool.noConfusion h.2.2.2)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
      · cases hpi1 : isRawPi1 f
        · cases hpi2 : isRawPi2 f
          · exact (accelerateNatComp?_eq_none_of_guards
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hpi1] at h; exact Bool.noConfusion h.2.2.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
              (by intro h; rw [hpi2] at h; exact Bool.noConfusion h.2.2.1)
              (by intro h; rw [hpi1] at h; exact Bool.noConfusion h.2.2.1)
              (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
          · subst hX hY
            dsimp only [accelerateNatComp?]
            have e1 : rawMorEq (.comp .nat natProdNatRaw .nat f g) addRaw = false := rfl
            have e2 : rawMorEq (.comp .nat natProdNatRaw .nat f g) mulRaw = false := rfl
            have e4 : rawMorEq (.comp .nat natProdNatRaw .nat f g) monusRaw = false := rfl
            have e5 : rawMorEq (.comp .nat natProdNatRaw .nat f g) condNatRaw = false := rfl
            have e6 : rawMorEq (.comp .nat natProdNatRaw .nat f g) eqBoolNatRaw = false := rfl
            have e7 : rawMorEq (.comp .nat natProdNatRaw .nat f g) natDivRaw = false := rfl
            have e8 : rawMorEq (.comp .nat natProdNatRaw .nat f g) natModRaw = false := rfl
            have e10 : rawMorEq (.comp .nat natProdNatRaw .nat f g) expBoundLinRaw = false := rfl
            have eTop : rawObEq .nat .top = false := rfl
            rw [e1, e2, pred_eq_false_of_isRawPi2 hpi2, e4, e5, e6, e7, e8, e10, eTop]
            cases rawMorEq (.comp .nat natProdNatRaw .nat f g) isqrtRaw <;> rfl
        · subst hX hY
          dsimp only [accelerateNatComp?]
          have e1 : rawMorEq (.comp .nat natProdNatRaw .nat f g) addRaw = false := rfl
          have e2 : rawMorEq (.comp .nat natProdNatRaw .nat f g) mulRaw = false := rfl
          have e4 : rawMorEq (.comp .nat natProdNatRaw .nat f g) monusRaw = false := rfl
          have e5 : rawMorEq (.comp .nat natProdNatRaw .nat f g) condNatRaw = false := rfl
          have e6 : rawMorEq (.comp .nat natProdNatRaw .nat f g) eqBoolNatRaw = false := rfl
          have e7 : rawMorEq (.comp .nat natProdNatRaw .nat f g) natDivRaw = false := rfl
          have e8 : rawMorEq (.comp .nat natProdNatRaw .nat f g) natModRaw = false := rfl
          have e10 : rawMorEq (.comp .nat natProdNatRaw .nat f g) expBoundLinRaw = false := rfl
          have eTop : rawObEq .nat .top = false := rfl
          rw [e1, e2, e4, e5, e6, e7, e8, isqrt_eq_false_of_isRawPi1 hpi1, e10, eTop]
          cases rawMorEq (.comp .nat natProdNatRaw .nat f g) predRawRaw <;> rfl
    · have hX := natObShape_eq_nat hSX
      have hY := natObShape_eq_natProdNatProd hSY
      cases hRec : isRawNatRec g
      · cases isRawPi1 f <;> exact (accelerateNatComp?_eq_none_of_guards
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hRec] at h; exact Bool.noConfusion h.2.2.2)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hRec] at h; exact Bool.noConfusion h.2.2.2)
          (by intro h; rw [hRec] at h; exact Bool.noConfusion h.2.2.2)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
      · cases hpi1 : isRawPi1 f
        · exact (accelerateNatComp?_eq_none_of_guards
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hpi1] at h; exact Bool.noConfusion h.2.2.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
            (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
            (by intro h; rw [hpi1] at h; exact Bool.noConfusion h.2.2.1)
            (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
        · subst hX hY
          dsimp only [accelerateNatComp?]
          have e1 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) addRaw = false := rfl
          have e2 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) mulRaw = false := rfl
          have e3 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) predRawRaw = false := rfl
          have e4 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) monusRaw = false := rfl
          have e5 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) condNatRaw = false := rfl
          have e6 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) eqBoolNatRaw = false := rfl
          have e7 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) natDivRaw = false := rfl
          have e8 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) natModRaw = false := rfl
          have e9 : rawMorEq (.comp .nat natProdNatProdRaw .nat f g) isqrtRaw = false := rfl
          have eTop : rawObEq .nat .top = false := rfl
          rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, eTop]
          cases rawMorEq (.comp .nat natProdNatProdRaw .nat f g) expBoundLinRaw <;> rfl
  · cases hSY : natObShape Y
    all_goals try exact (accelerateNatComp?_eq_none_of_guards
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
    · cases hSw : isRawSwap g
      · exact (accelerateNatComp?_eq_none_of_guards
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSw] at h; exact Bool.noConfusion h.2.2)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
      · have hX := natObShape_eq_natProdNat hSX
        have hY := natObShape_eq_natProdNat hSY
        subst hX hY
        dsimp only [accelerateNatComp?]
        have e1 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) addRaw = false := rfl
        have e2 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) mulRaw = false := rfl
        have e3 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) predRawRaw = false := rfl
        have e5 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) condNatRaw = false := rfl
        have e6 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) eqBoolNatRaw = false := rfl
        have e7 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) natDivRaw = false := rfl
        have e8 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) natModRaw = false := rfl
        have e9 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) isqrtRaw = false := rfl
        have e10 : rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) expBoundLinRaw = false := rfl
        have eTop : rawObEq natProdNatRaw .top = false := rfl
        rw [e1, e2, e3, e5, e6, e7, e8, e9, e10, eTop]
        cases rawMorEq (.comp natProdNatRaw natProdNatRaw .nat f g) monusRaw <;> rfl
    · have hX := natObShape_eq_natProdNat hSX
      have hY := natObShape_eq_natProdNatProd hSY
      subst hX hY
      dsimp only [accelerateNatComp?]
      have e1 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) addRaw = false := rfl
      have e2 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) mulRaw = false := rfl
      have e3 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) predRawRaw = false := rfl
      have e4 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) monusRaw = false := rfl
      have e5 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) condNatRaw = false := rfl
      have e9 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) isqrtRaw = false := rfl
      have e10 : rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) expBoundLinRaw = false := rfl
      have eTop : rawObEq natProdNatRaw .top = false := rfl
      rw [e1, e2, e3, e4, e5, e9, e10, eTop]
      cases hfC : rawMorEq f condNatRaw
      · rw [eqBool_eq_false_of_cond_false hfC,
            natDiv_eq_false_of_cond_false hfC,
            natMod_eq_false_of_cond_false hfC]
        rfl
      · cases rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) eqBoolNatRaw
        · cases rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) natDivRaw
          · cases rawMorEq (.comp natProdNatRaw natProdNatProdRaw .nat f g) natModRaw <;> rfl
          · rfl
        · rfl
    · cases hEv : isRawEval f
      · exact (accelerateNatComp?_eq_none_of_guards
          (by intro h; rw [hEv] at h; exact Bool.noConfusion h.2.2)
          (by intro h; rw [hEv] at h; exact Bool.noConfusion h.2.2)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
          (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
      · have hX := natObShape_eq_natProdNat hSX
        have hY := natObShape_eq_natExpNatProdNat hSY
        subst hX hY
        dsimp only [accelerateNatComp?]
        have e3 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) predRawRaw = false := rfl
        have e4 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) monusRaw = false := rfl
        have e5 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) condNatRaw = false := rfl
        have e6 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) eqBoolNatRaw = false := rfl
        have e7 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) natDivRaw = false := rfl
        have e8 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) natModRaw = false := rfl
        have e9 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) isqrtRaw = false := rfl
        have e10 : rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) expBoundLinRaw = false := rfl
        have eTop : rawObEq natProdNatRaw .top = false := rfl
        rw [e3, e4, e5, e6, e7, e8, e9, e10, eTop]
        cases rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) addRaw
        · cases rawMorEq (.comp natProdNatRaw natExpNatProdNatRaw .nat f g) mulRaw <;> rfl
        · rfl
  · cases hSY : natObShape Y
    all_goals try exact (accelerateNatComp?_eq_none_of_guards
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSY] at h; exact NatObShape.noConfusion h.2.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
      (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
    cases hEv : isRawEval f
    · exact (accelerateNatComp?_eq_none_of_guards
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hEv] at h; exact Bool.noConfusion h.2.2)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
        (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm
    · have hX := natObShape_eq_natProdNatProd hSX
      have hY := natObShape_eq_natExpNatProdProd hSY
      subst hX hY
      dsimp only [accelerateNatComp?]
      have e1 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) addRaw = false := rfl
      have e2 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) mulRaw = false := rfl
      have e3 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) predRawRaw = false := rfl
      have e4 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) monusRaw = false := rfl
      have e6 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) eqBoolNatRaw = false := rfl
      have e7 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) natDivRaw = false := rfl
      have e8 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) natModRaw = false := rfl
      have e9 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) isqrtRaw = false := rfl
      have e10 : rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) expBoundLinRaw = false := rfl
      have eTop : rawObEq natProdNatProdRaw .top = false := rfl
      rw [e1, e2, e3, e4, e6, e7, e8, e9, e10, eTop]
      cases rawMorEq (.comp natProdNatProdRaw natExpNatProdProdRaw .nat f g) condNatRaw <;> rfl
  all_goals exact (accelerateNatComp?_eq_none_of_guards
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)
    (by intro h; rw [hSX] at h; exact NatObShape.noConfusion h.1)).symm

-- ============================================================
-- Per-Constructor Lazy ObKind / PerOps / Shape Mor Steps
-- ============================================================

private theorem if_compileMor (b : Bool) (t1 t2 : Thunk Expr) {m : RawMor}
    (h1 : t1.get.stripThunks = compileRawMor true m)
    (h2 : t2.get.stripThunks = compileRawMor false m) :
    (if b then t1 else t2).get.stripThunks = compileRawMor b m := by
  cases b
  · exact h2
  · exact h1

private theorem if_compileProof (b : Bool) (t1 t2 : Thunk Expr) {p : RawProof}
    (h1 : t1.get.stripThunks = compileRawProof true p)
    (h2 : t2.get.stripThunks = compileRawProof false p) :
    (if b then t1 else t2).get.stripThunks = compileRawProof b p := by
  cases b
  · exact h2
  · exact h1

def wrapFibWitnessKind (kS : ObKind) (pExprT : Thunk Expr) : Expr :=
  match kS with
  | .top => .clam .unit
  | .omega => lazyOmegaOf (.thunk pExprT)
  | .nat | .fib | .exp => .thunk pExprT

theorem wrapFibWitnessKind_eq (S : RawOb) {pExprT : Thunk Expr} {pV : Expr}
    (hp : pExprT.get.stripThunks = pV) :
    (wrapFibWitnessKind (obKind S) pExprT).stripThunks = wrapFibWitness S pV := by
  cases S with
  | top => rfl
  | omega =>
    dsimp only [wrapFibWitnessKind, wrapFibWitness, lazyOmegaOf, obKind, Expr.stripThunks]
    rw [thunk_fn_eq, hp]
  | nat | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [wrapFibWitnessKind, wrapFibWitness, obKind]
    rw [Expr.stripThunks_thunk, hp]

def compileDiagEqProjKind (diag : Bool) (kY : ObKind) (opsY : Thunk PerOps) : Expr :=
  match kY with
  | .top => .clam .unit
  | .nat => .clam (.fst4 (.fst4 (.var 0)))
  | .omega | .fib | .exp =>
    let oy := opsY.get
    if diag then
      .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.app2 oy.trans
          (.app oy.sym (.fst4 (.snd (.var 0))))
          (.snd4 (.snd (.var 0)))))
    else
      .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.app2 oy.trans
          (.app oy.sym (.fst4 (.snd (.var 0))))
          (.app2 oy.trans
            (.snd4 (.snd (.var 0)))
            (.snd4 (.fst4 (.var 1))))))

theorem compileDiagEqProjKind_eq (diag : Bool) (Y : RawOb) {opsY : Thunk PerOps}
    (hOpsY : opsY.get = perOps Y) :
    (compileDiagEqProjKind diag (obKind Y) opsY).stripThunks = compileDiagEqProj diag Y := by
  cases Y with
  | top | nat => rfl
  | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileDiagEqProjKind, compileDiagEqProj, obKind]
    rw [hOpsY]
    cases diag
    · rw [if_bool_false]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.fst4, Expr.snd4, Expr.thd4]
      rw [perOps_trans_stripThunks, perOps_sym_stripThunks]
    · rw [if_bool_true]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.fst4, Expr.snd4, Expr.thd4]
      rw [perOps_trans_stripThunks, perOps_sym_stripThunks]


def acNatEvalExprKind : ObKind → Expr
  | .top => .clam .unit
  | .omega => valIdOmegaExpr
  | .nat | .fib | .exp => .clam (.app (.thd3 (.fst4 (.var 0))) (.snd4 (.var 0)))

theorem acNatEvalExprKind_eq (E : RawOb) :
    (acNatEvalExprKind (obKind E)).stripThunks = acNatEvalExpr E := by
  cases E <;> rfl

def compileMorIdStep (diag : Bool) (kX : ObKind) : Expr :=
  match kX with
  | .top => .clam .unit
  | .omega => if diag then valIdOmegaExpr else .clam (.var 0)
  | .nat | .fib | .exp => .clam (.var 0)

theorem compileMorIdStep_eq (diag : Bool) (X : RawOb) :
    (compileMorIdStep diag (obKind X)).stripThunks = compileRawMor diag (.id X) := by
  cases X with
  | top | nat | fib _ _ _ _ _ | exp _ _ => rfl
  | omega => cases diag <;> rfl

def compileMorCompStep (diag : Bool) (kX kY kZ : ObKind)
    (nsX nsY : Thunk NatObShape) (opsX : Thunk PerOps)
    (fRaw gRaw : Thunk RawMor) (fShape gShape : Thunk MorShape)
    (fExprT fExprF gExprT gExprF : Thunk Expr) : Expr :=
  let d := diag || kX.isDiscrete
  match kZ with
  | .top => .clam .unit
  | .omega =>
    if d then valIdOmegaExpr
    else compExprShape fShape gShape
      (if d || kY.isDiscrete then fExprT else fExprF)
      (if d then gExprT else gExprF)
  | .nat =>
    match accelerateNatCompThunk? nsX nsY fShape gShape fRaw gRaw with
    | some fast => fast
    | none =>
      if d then
        compExprShape fShape gShape fExprT gExprT
      else
        .clam (.app (compExprShape fShape gShape fExprT gExprT)
          (.app opsX.get.dom (.var 0)))
  | .fib | .exp =>
    compExprShape fShape gShape
      (if d || kY.isDiscrete then fExprT else fExprF)
      (if d then gExprT else gExprF)

private theorem obKind_top : obKind .top = .top := rfl
private theorem obKind_nat : obKind .nat = .nat := rfl
private theorem obKind_omega : obKind .omega = .omega := rfl
private theorem obKind_fib (X Y S : RawOb) (f g : RawMor) : obKind (.fib X Y S f g) = .fib := rfl
private theorem obKind_exp (Y X : RawOb) : obKind (.exp Y X) = .exp := rfl
private theorem b_or_ff : (false || false) = false := rfl
private theorem b_or_tf : (true || false) = true := rfl

theorem compileMorCompStep_eq (diag : Bool) (X Y Z : RawOb) {f g : RawMor}
    {nsX nsY : Thunk NatObShape} {opsX : Thunk PerOps}
    {fRaw gRaw : Thunk RawMor} {fShape gShape : Thunk MorShape}
    {fExprT fExprF gExprT gExprF : Thunk Expr}
    (hnsX : nsX.get = natObShape X) (hnsY : nsY.get = natObShape Y)
    (hOpsX : opsX.get = perOps X)
    (hfRaw : fRaw.get = f) (hgRaw : gRaw.get = g)
    (hfShape : fShape.get = morShape f) (hgShape : gShape.get = morShape g)
    (hfT : fExprT.get.stripThunks = compileRawMor true f) (hfF : fExprF.get.stripThunks = compileRawMor false f)
    (hgT : gExprT.get.stripThunks = compileRawMor true g) (hgF : gExprF.get.stripThunks = compileRawMor false g) :
    (compileMorCompStep diag (obKind X) (obKind Y) (obKind Z) nsX nsY opsX fRaw gRaw fShape gShape
        fExprT fExprF gExprT gExprF).stripThunks =
      compileRawMor diag (.comp X Y Z f g) := by
  have hF : (if (diag || isDiscrete X) || isDiscrete Y then fExprT else fExprF).get.stripThunks =
      compileRawMor ((diag || isDiscrete X) || isDiscrete Y) f := if_compileMor _ fExprT fExprF hfT hfF
  have hG : (if diag || isDiscrete X then gExprT else gExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete X) g := if_compileMor _ gExprT gExprF hgT hgF
  have hCmp : (compExprShape fShape gShape
      (if (diag || isDiscrete X) || isDiscrete Y then fExprT else fExprF)
      (if diag || isDiscrete X then gExprT else gExprF)).stripThunks =
      compExpr f g (compileRawMor ((diag || isDiscrete X) || isDiscrete Y) f)
        (compileRawMor (diag || isDiscrete X) g) :=
    compExprShape_eq hfShape hgShape hF hG
  dsimp only [compileMorCompStep, compileRawMor]
  rw [obKind_isDiscrete X, obKind_isDiscrete Y]
  cases Z with
  | top => rfl
  | omega =>
    rw [obKind_omega]; dsimp only
    cases hdx : (diag || isDiscrete X)
    · rw [hdx, if_bool_false] at hCmp
      rw [if_bool_false, if_bool_false, if_bool_false]
      exact hCmp
    · rw [if_bool_true, if_bool_true]; rfl
  | nat =>
    rw [obKind_nat]; dsimp only
    rw [accelerateNatCompThunk?_eq X Y hnsX hnsY hfShape hgShape hfRaw hgRaw]
    cases hAcc : accelerateNatComp? X Y f g with
    | none =>
      have hCmpT : (compExprShape fShape gShape fExprT gExprT).stripThunks =
          compExpr f g (compileRawMor true f) (compileRawMor true g) :=
        compExprShape_eq hfShape hgShape hfT hgT
      cases (diag || isDiscrete X)
      · rw [if_bool_false, if_bool_false]
        dsimp only [Expr.stripThunks]
        rw [hCmpT, hOpsX, perOps_dom_stripThunks]
      · rw [if_bool_true, if_bool_true]
        exact hCmpT
    | some fast => exact accelerateNatComp?_stripThunks X Y f g hAcc
  | fib _ _ _ _ _ => rw [obKind_fib]; dsimp only; exact hCmp
  | exp _ _ => rw [obKind_exp]; dsimp only; exact hCmp

def compileMorPi1Step (diag : Bool) (kX : ObKind) : Expr :=
  match kX with
  | .top => .clam .unit
  | .omega => if diag then valIdOmegaExpr else .clam (.fst4 (.var 0))
  | .nat | .fib | .exp => .clam (.fst4 (.var 0))

theorem compileMorPi1Step_eq (diag : Bool) (X Y S : RawOb) (f g : RawMor) :
    (compileMorPi1Step diag (obKind X)).stripThunks = compileRawMor diag (.pi1 X Y S f g) := by
  cases X with
  | top | nat | fib _ _ _ _ _ | exp _ _ => rfl
  | omega => cases diag <;> rfl

def compileMorPi2Step (diag : Bool) (kY : ObKind) : Expr :=
  match kY with
  | .top => .clam .unit
  | .omega => if diag then valIdOmegaExpr else .clam (.snd4 (.var 0))
  | .nat | .fib | .exp => .clam (.snd4 (.var 0))

theorem compileMorPi2Step_eq (diag : Bool) (X Y S : RawOb) (f g : RawMor) :
    (compileMorPi2Step diag (obKind Y)).stripThunks = compileRawMor diag (.pi2 X Y S f g) := by
  cases Y with
  | top | nat | fib _ _ _ _ _ | exp _ _ => rfl
  | omega => cases diag <;> rfl

def compileMorFibStep (diag : Bool) (kS kZ : ObKind) (opsZ : Thunk PerOps)
    (uExprT uExprF vExprT vExprF pExprT : Thunk Expr) : Expr :=
  let d := diag || kZ.isDiscrete
  match kS with
  | .top =>
    .clam (.tuple4
      (.app (.thunk (if d then uExprT else uExprF)) (.var 0))
      (.app (.thunk (if d then vExprT else vExprF)) (.var 0))
      .unit
      .unit)
  | .nat | .omega | .fib | .exp =>
    let cw := wrapFibWitnessKind kS pExprT
    match kZ with
    | .top =>
      .clam (.letE (.app cw .unit)
        (.tuple4
          (.app (.thunk uExprT) (.var 1))
          (.app (.thunk vExprT) (.var 1))
          (.var 0)
          (.var 0)))
    | .nat =>
      .clam (.letE (.app cw (.var 0))
        (.tuple4
          (.app (.thunk uExprT) (.var 1))
          (.app (.thunk vExprT) (.var 1))
          (.var 0)
          (.var 0)))
    | .omega | .fib | .exp =>
      let oz := opsZ.get
      if d then
        .clam (.letE (.app cw (.app oz.dom (.var 0)))
          (.tuple4
            (.app (.thunk uExprT) (.var 1))
            (.app (.thunk vExprT) (.var 1))
            (.var 0)
            (.var 0)))
      else
        .clam (.letE cw
          (.tuple4
            (.app (.thunk uExprF) (.var 1))
            (.app (.thunk vExprF) (.var 1))
            (.app (.var 0) (.app oz.dom (.var 1)))
            (.app (.var 0) (.app oz.cod (.var 1)))))

theorem compileMorFibStep_eq (diag : Bool) (X Y S Z : RawOb) (f g u v : RawMor) (p : RawProof)
    {opsZ : Thunk PerOps} {uExprT uExprF vExprT vExprF pExprT : Thunk Expr}
    (hOpsZ : opsZ.get = perOps Z)
    (huT : uExprT.get.stripThunks = compileRawMor true u) (huF : uExprF.get.stripThunks = compileRawMor false u)
    (hvT : vExprT.get.stripThunks = compileRawMor true v) (hvF : vExprF.get.stripThunks = compileRawMor false v)
    (hpT : pExprT.get.stripThunks = compileRawProof true p) :
    (compileMorFibStep diag (obKind S) (obKind Z) opsZ uExprT uExprF vExprT vExprF pExprT).stripThunks =
      compileRawMor diag (.fib X Y S Z f g u v p) := by
  have hu : (if diag || isDiscrete Z then uExprT else uExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete Z) u := if_compileMor _ uExprT uExprF huT huF
  have hv : (if diag || isDiscrete Z then vExprT else vExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete Z) v := if_compileMor _ vExprT vExprF hvT hvF
  dsimp only [compileMorFibStep, compileRawMor]
  rw [obKind_isDiscrete Z]
  cases S with
  | top =>
    rw [obKind_top]
    dsimp only [Expr.stripThunks, Expr.tuple4]
    rw [thunk_fn_eq, thunk_fn_eq, hu, hv]
  | omega =>
    cases Z with
    | top | nat =>
      dsimp only [obKind, Expr.stripThunks, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, huT, hvT]
      dsimp only [wrapFibWitnessKind, wrapFibWitness, obKind, lazyOmegaOf, Expr.stripThunks]
      rw [thunk_fn_eq, hpT]
    | omega | fib _ _ _ _ _ | exp _ _ =>
      dsimp only [obKind]
      rw [hOpsZ]
      cases diag || isDiscrete _
      · rw [if_bool_false, if_bool_false]
        dsimp only [Expr.stripThunks, Expr.tuple4]
        rw [thunk_fn_eq, thunk_fn_eq, huF, hvF, perOps_dom_stripThunks, perOps_cod_stripThunks]
        dsimp only [wrapFibWitnessKind, wrapFibWitness, lazyOmegaOf, Expr.stripThunks]
        rw [thunk_fn_eq, hpT]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks, Expr.tuple4]
        rw [thunk_fn_eq, thunk_fn_eq, huT, hvT, perOps_dom_stripThunks]
        dsimp only [wrapFibWitnessKind, wrapFibWitness, lazyOmegaOf, Expr.stripThunks]
        rw [thunk_fn_eq, hpT]
  | nat | fib _ _ _ _ _ | exp _ _ =>
    cases Z with
    | top | nat =>
      dsimp only [obKind, Expr.stripThunks, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, huT, hvT]
      dsimp only [wrapFibWitnessKind, wrapFibWitness, obKind]
      rw [Expr.stripThunks_thunk, hpT]
    | omega | fib _ _ _ _ _ | exp _ _ =>
      dsimp only [obKind]
      rw [hOpsZ]
      cases diag || isDiscrete _
      · rw [if_bool_false, if_bool_false]
        dsimp only [Expr.stripThunks, Expr.tuple4]
        rw [thunk_fn_eq, thunk_fn_eq, huF, hvF, perOps_dom_stripThunks, perOps_cod_stripThunks]
        dsimp only [wrapFibWitnessKind, wrapFibWitness]
        rw [Expr.stripThunks_thunk, hpT]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks, Expr.tuple4]
        rw [thunk_fn_eq, thunk_fn_eq, huT, hvT, perOps_dom_stripThunks]
        dsimp only [wrapFibWitnessKind, wrapFibWitness]
        rw [Expr.stripThunks_thunk, hpT]

def compileMorEvalStep (diag : Bool) (kY : ObKind) : Expr :=
  match kY with
  | .top => .clam .unit
  | .omega => if diag then valIdOmegaExpr else .clam (.app (.thd3 (.fst4 (.var 0))) (.snd4 (.var 0)))
  | .nat | .fib | .exp => .clam (.app (.thd3 (.fst4 (.var 0))) (.snd4 (.var 0)))

theorem compileMorEvalStep_eq (diag : Bool) (X Y : RawOb) :
    (compileMorEvalStep diag (obKind Y)).stripThunks = compileRawMor diag (.eval X Y) := by
  cases Y with
  | top | nat | fib _ _ _ _ _ | exp _ _ => rfl
  | omega => cases diag <;> rfl

def compileMorCurryStep (diag : Bool) (kX kZ : ObKind) (opsZ : Thunk PerOps)
    (fExprT fExprF : Thunk Expr) : Expr :=
  let fSelf := if kX.isDiscrete then fExprT else fExprF
  let mkSelf := .clam (.lam (.app (.thunk fSelf) (.tuple4 (.var 1) (.var 0) .unit .unit)))
  match kZ with
  | .top =>
    .clam (.letE (.app mkSelf .unit) (.tuple3 (.var 0) (.var 0) (.var 0)))
  | .nat =>
    .clam (.letE (.app mkSelf (.var 0)) (.tuple3 (.var 0) (.var 0) (.var 0)))
  | .omega | .fib | .exp =>
    let oz := opsZ.get
    if diag then
      .clam (.letE (.app mkSelf (.app oz.dom (.var 0))) (.tuple3 (.var 0) (.var 0) (.var 0)))
    else
      let mkOff := .clam (.lam (.app (.thunk fExprF) (.tuple4 (.var 1) (.var 0) .unit .unit)))
      .clam (.letE mkSelf
        (.tuple3
          (.app (.var 0) (.app oz.dom (.var 1)))
          (.app (.var 0) (.app oz.cod (.var 1)))
          (.app mkOff (.var 1))))

theorem compileMorCurryStep_eq (diag : Bool) (X Y Z : RawOb) (f : RawMor)
    {opsZ : Thunk PerOps} {fExprT fExprF : Thunk Expr}
    (hOpsZ : opsZ.get = perOps Z)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hfF : fExprF.get.stripThunks = compileRawMor false f) :
    (compileMorCurryStep diag (obKind X) (obKind Z) opsZ fExprT fExprF).stripThunks =
      compileRawMor diag (.curry X Y Z f) := by
  have hfS : (if isDiscrete X then fExprT else fExprF).get.stripThunks =
      compileRawMor (isDiscrete X) f := if_compileMor _ fExprT fExprF hfT hfF
  dsimp only [compileMorCurryStep, compileRawMor]
  rw [obKind_isDiscrete X]
  cases Z with
  | top | nat =>
    dsimp only [obKind, Expr.stripThunks, Expr.tuple3, Expr.tuple4]
    rw [thunk_fn_eq, hfS]
  | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [obKind]
    rw [hOpsZ]
    cases diag
    · rw [if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.tuple3, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, hfS, hfF,
          perOps_dom_stripThunks, perOps_cod_stripThunks]
    · rw [if_bool_true, if_bool_true]
      dsimp only [Expr.stripThunks, Expr.tuple3, Expr.tuple4]
      rw [thunk_fn_eq, hfS, perOps_dom_stripThunks]

def compileMorNatRecStep (kX : ObKind) (zExprT sExprT : Thunk Expr) : Expr :=
  match kX with
  | .top => .clam .unit
  | .omega => valIdOmegaExpr
  | .nat | .fib | .exp =>
    .clam (.natRec
      (.app (.thunk zExprT) .unit)
      (.lam (.lam (.app (.thunk sExprT) (.var 0))))
      (.var 0))

theorem compileMorNatRecStep_eq (diag : Bool) (X : RawOb) (z s : RawMor)
    {zExprT sExprT : Thunk Expr}
    (hzT : zExprT.get.stripThunks = compileRawMor true z)
    (hsT : sExprT.get.stripThunks = compileRawMor true s) :
    (compileMorNatRecStep (obKind X) zExprT sExprT).stripThunks = compileRawMor diag (.natRec X z s) := by
  cases X with
  | top | omega => rfl
  | nat | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileMorNatRecStep, compileRawMor, obKind, Expr.stripThunks]
    rw [thunk_fn_eq, thunk_fn_eq, hzT, hsT]

def compileMorChiStep (diag : Bool) (kY : ObKind) (opsY : Thunk PerOps) : Expr :=
  if diag || kY.isDiscrete then valIdOmegaExpr
  else
    let oy := opsY.get
    .clam (.pair
      (.lam (.pair (.fst (.var 0)) (.app2 oy.trans (.snd (.var 0)) (.var 1))))
      (.lam (.pair (.fst (.var 0)) (.app2 oy.trans (.snd (.var 0)) (.app oy.sym (.var 1))))))

theorem compileMorChiStep_eq (diag : Bool) (X Y : RawOb) (f : RawMor) (mono : RawProof)
    {opsY : Thunk PerOps} (hOpsY : opsY.get = perOps Y) :
    (compileMorChiStep diag (obKind Y) opsY).stripThunks = compileRawMor diag (.chi X Y f mono) := by
  dsimp only [compileMorChiStep, compileRawMor]
  rw [obKind_isDiscrete Y]
  cases diag || isDiscrete Y
  · rw [if_bool_false, if_bool_false, hOpsY]
    dsimp only [Expr.stripThunks, Expr.app2]
    rw [perOps_trans_stripThunks, perOps_sym_stripThunks]
  · rw [if_bool_true, if_bool_true]; rfl

def compileMorOmegaStep (diag : Bool) (kX : ObKind) (opsY : Thunk PerOps)
    (monoExprT : Thunk Expr) : Expr :=
  let full : Unit → Expr := fun () =>
    let oy := opsY.get
    .clam
      (.letE (.app (.snd (.thd4 (.var 0))) .unit)
      (.letE (.app (.snd (.fth4 (.var 1))) .unit)
      (.letE
        (.app2 oy.trans (.snd (.var 1))
          (.app2 oy.trans (.fst4 (.var 2)) (.app oy.sym (.snd (.var 0)))))
        (.app (.thunk monoExprT)
          (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))))))
  match kX with
  | .top => .clam .unit
  | .nat => .clam (.fst (.app (.snd (.thd4 (.var 0))) .unit))
  | .omega => if diag then valIdOmegaExpr else full ()
  | .fib | .exp => if diag then .clam (.fst (.app (.snd (.thd4 (.var 0))) .unit)) else full ()

theorem compileMorOmegaStep_eq (diag : Bool) (X Y : RawOb) (f : RawMor) (mono : RawProof)
    {opsY : Thunk PerOps} {monoExprT : Thunk Expr}
    (hOpsY : opsY.get = perOps Y) (hmT : monoExprT.get.stripThunks = compileRawProof true mono) :
    (compileMorOmegaStep diag (obKind X) opsY monoExprT).stripThunks = compileRawMor diag (.omega X Y f mono) := by
  cases X with
  | top | nat => rfl
  | omega =>
    dsimp only [compileMorOmegaStep, compileRawMor, obKind]
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsY]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.thd4, Expr.fth4]
      rw [thunk_fn_eq, hmT, perOps_trans_stripThunks, perOps_sym_stripThunks]
    · rw [if_bool_true, if_bool_true]; rfl
  | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileMorOmegaStep, compileRawMor, obKind]
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsY]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.thd4, Expr.fth4]
      rw [thunk_fn_eq, hmT, perOps_trans_stripThunks, perOps_sym_stripThunks]
    · rw [if_bool_true, if_bool_true]; rfl

def compileMorImStep (diag : Bool) (kB : ObKind) (opsB : Thunk PerOps) : Expr :=
  if diag || kB.isDiscrete then valIdOmegaExpr
  else
    let ob := opsB.get
    .clam (.pair
      (.lam (.pair (.fst (.var 0)) (.app2 ob.trans (.snd (.var 0)) (.var 1))))
      (.lam (.pair (.fst (.var 0)) (.app2 ob.trans (.snd (.var 0)) (.app ob.sym (.var 1))))))

theorem compileMorImStep_eq (diag : Bool) (E B : RawOb) (p : RawMor)
    {opsB : Thunk PerOps} (hOpsB : opsB.get = perOps B) :
    (compileMorImStep diag (obKind B) opsB).stripThunks = compileRawMor diag (.im E B p) := by
  dsimp only [compileMorImStep, compileRawMor]
  rw [obKind_isDiscrete B]
  cases diag || isDiscrete B
  · rw [if_bool_false, if_bool_false, hOpsB]
    dsimp only [Expr.stripThunks, Expr.app2]
    rw [perOps_trans_stripThunks, perOps_sym_stripThunks]
  · rw [if_bool_true, if_bool_true]; rfl

def compileMorImDescParamStep (diag : Bool) (kP kZ : ObKind)
    (opsP opsB opsZ : Thunk PerOps) (fExprT hRespExprF : Thunk Expr) : Expr :=
  match kZ with
  | .top => .clam .unit
  | .nat =>
    if diag || kP.isDiscrete then
      .clam (.app (.thunk fExprT)
        (.tuple4 (.fst4 (.var 0)) (.fst (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)) .unit .unit))
    else
      .clam (.app (.thunk fExprT)
        (.tuple4 (.app opsP.get.dom (.fst4 (.var 0))) (.fst (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)) .unit .unit))
  | .omega =>
    if diag then valIdOmegaExpr
    else
      let ob := opsB.get
      let hCall : Expr :=
        .letE (.app (.snd (.thd4 (.snd4 (.var 1)))) .unit)
        (.letE (.app (.snd (.fth4 (.snd4 (.var 2)))) .unit)
        (.letE (.app2 ob.trans (.snd (.var 1))
                  (.app2 ob.trans (.fst4 (.snd4 (.var 3))) (.app ob.sym (.snd (.var 0)))))
          (.app (.thunk hRespExprF)
            (.tuple4 (.fst4 (.var 4))
              (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))
              .unit .unit))))
      .clam (.pair (.lam (.app (.fst hCall) (.var 0))) (.lam (.app (.snd hCall) (.var 0))))
  | .fib | .exp =>
    if diag then
      .clam (.app (.thunk fExprT)
        (.tuple4 (.fst4 (.var 0)) (.fst (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)) .unit .unit))
    else
      let oz := opsZ.get
      let op := opsP.get
      let ob := opsB.get
      .clam
        (.letE (.app (.snd (.thd4 (.snd4 (.var 0)))) .unit)
        (.letE (.app (.snd (.fth4 (.snd4 (.var 1)))) .unit)
          (.app (.app (.app oz.lazyEq
            (.app (.thunk fExprT) (.tuple4 (.app op.dom (.fst4 (.var 2))) (.fst (.var 1)) .unit .unit)))
            (.app (.thunk fExprT) (.tuple4 (.app op.cod (.fst4 (.var 2))) (.fst (.var 0)) .unit .unit)))
            (.lam
              (.letE (.app2 ob.trans (.snd (.var 2))
                        (.app2 ob.trans (.fst4 (.snd4 (.var 3))) (.app ob.sym (.snd (.var 1)))))
                (.app (.thunk hRespExprF)
                  (.tuple4 (.fst4 (.var 4))
                    (.tuple4 (.fst (.var 3)) (.fst (.var 2)) (.var 0) (.var 0))
                    .unit .unit)))))))

theorem compileMorImDescParamStep_eq (diag : Bool) (P E B Z : RawOb) (p f : RawMor) (hResp : RawProof)
    {opsP opsB opsZ : Thunk PerOps} {fExprT hRespExprF : Thunk Expr}
    (hOpsP : opsP.get = perOps P) (hOpsB : opsB.get = perOps B) (hOpsZ : opsZ.get = perOps Z)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hhF : hRespExprF.get.stripThunks = compileRawProof false hResp) :
    (compileMorImDescParamStep diag (obKind P) (obKind Z) opsP opsB opsZ fExprT hRespExprF).stripThunks =
      compileRawMor diag (.imDescParam P E B Z p f hResp) := by
  dsimp only [compileMorImDescParamStep, compileRawMor]
  rw [obKind_isDiscrete P]
  cases Z with
  | top => rfl
  | nat =>
    rw [obKind_nat]
    dsimp only
    cases diag || isDiscrete P
    · rw [if_bool_false, if_bool_false, hOpsP]
      dsimp only [Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4]
      rw [thunk_fn_eq, hfT, perOps_dom_stripThunks]
    · rw [if_bool_true, if_bool_true]
      dsimp only [Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4]
      rw [thunk_fn_eq, hfT]
  | omega =>
    rw [obKind_omega]
    dsimp only
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsB]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4, Expr.fth4]
      rw [perOps_trans_stripThunks, perOps_sym_stripThunks, thunk_fn_eq, hhF]
    · rw [if_bool_true, if_bool_true]; rfl
  | fib _ _ _ _ _ | exp _ _ =>
    first | rw [obKind_fib] | rw [obKind_exp]
    dsimp only
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsZ, hOpsP, hOpsB]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4, Expr.fth4]
      rw [perOps_lazyEq_stripThunks, perOps_dom_stripThunks, perOps_cod_stripThunks,
        perOps_trans_stripThunks, perOps_sym_stripThunks, thunk_fn_eq, hfT, thunk_fn_eq, hhF]
    · rw [if_bool_true, if_bool_true]
      dsimp only [Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4]
      rw [thunk_fn_eq, hfT]

-- ============================================================
-- Per-Constructor Lazy ExtEq & Proof Steps
-- ============================================================

def isExtEqSymStep (kY : ObKind) (pExtEq : Thunk Bool) : Bool :=
  kY.isDiscrete || pExtEq.get

theorem isExtEqSymStep_eq (X Y : RawOb) (f g : RawMor) (p : RawProof)
    {pExtEq : Thunk Bool} (hp : pExtEq.get = isExtEq p) :
    isExtEqSymStep (obKind Y) pExtEq = isExtEq (.sym X Y f g p) := by
  dsimp only [isExtEqSymStep, isExtEq]
  rw [obKind_isDiscrete Y, hp]

def isExtEqTransStep (kY : ObKind) (pExtEq qExtEq : Thunk Bool) : Bool :=
  kY.isDiscrete || (pExtEq.get && qExtEq.get)

theorem isExtEqTransStep_eq (X Y : RawOb) (f g h : RawMor) (p q : RawProof)
    {pExtEq qExtEq : Thunk Bool} (hp : pExtEq.get = isExtEq p) (hq : qExtEq.get = isExtEq q) :
    isExtEqTransStep (obKind Y) pExtEq qExtEq = isExtEq (.trans X Y f g h p q) := by
  dsimp only [isExtEqTransStep, isExtEq]
  rw [obKind_isDiscrete Y, hp, hq]

def isExtEqCongStep (kZ : ObKind) (pExtEq qExtEq : Thunk Bool) : Bool :=
  kZ.isDiscrete || (pExtEq.get && qExtEq.get)

theorem isExtEqCongStep_eq (X Y Z : RawOb) (f₁ f₂ g₁ g₂ : RawMor) (p q : RawProof)
    {pExtEq qExtEq : Thunk Bool} (hp : pExtEq.get = isExtEq p) (hq : qExtEq.get = isExtEq q) :
    isExtEqCongStep (obKind Z) pExtEq qExtEq = isExtEq (.cong X Y Z f₁ f₂ g₁ g₂ p q) := by
  dsimp only [isExtEqCongStep, isExtEq]
  rw [obKind_isDiscrete Z, hp, hq]

def isExtEqFibUniqueStep (kS : ObKind) (p1ExtEq p2ExtEq : Thunk Bool) : Bool :=
  match kS with
  | .top => p1ExtEq.get && p2ExtEq.get
  | .nat | .omega | .fib | .exp => false

theorem isExtEqFibUniqueStep_eq (X Y S Z : RawOb) (f g a b : RawMor) (p₁ p₂ : RawProof)
    {p1ExtEq p2ExtEq : Thunk Bool} (hp1 : p1ExtEq.get = isExtEq p₁) (hp2 : p2ExtEq.get = isExtEq p₂) :
    isExtEqFibUniqueStep (obKind S) p1ExtEq p2ExtEq = isExtEq (.fibUnique X Y S Z f g a b p₁ p₂) := by
  cases S with
  | top => dsimp only [isExtEqFibUniqueStep, isExtEq, obKind]; rw [hp1, hp2]
  | nat | omega | fib _ _ _ _ _ | exp _ _ => rfl

def compileProofSymStep (diag : Bool) (kX kY : ObKind) (opsX opsY : Thunk PerOps)
    (fExprT gExprT gExprF : Thunk Expr) (pExtEq : Thunk Bool) (pExprT pExprF : Thunk Expr) : Expr :=
  let d := diag || kX.isDiscrete
  match kY with
  | .top => .clam .unit
  | .nat => .thunk (if d then gExprT else gExprF)
  | .omega | .fib | .exp =>
    if pExtEq.get then
      match kY with
      | .omega => if d then valIdOmegaExpr else .thunk gExprF
      | .top | .nat | .fib | .exp => .thunk (if d then gExprT else gExprF)
    else
      match kY with
      | .omega =>
        if d then
          .clam (.pair
            (.lam (.app (.snd (.app (.thunk pExprT) (.var 1))) (.var 0)))
            (.lam (.app (.fst (.app (.thunk pExprT) (.var 1))) (.var 0))))
        else
          .clam (.pair
            (.lam (.app (.snd (.app (.thunk pExprF) (.app opsX.get.sym (.var 1)))) (.var 0)))
            (.lam (.app (.fst (.app (.thunk pExprF) (.app opsX.get.sym (.var 1)))) (.var 0))))
      | .top | .nat | .fib | .exp =>
        let oy := opsY.get
        if d then
          .clam (.app (.app (.app oy.lazyEq
            (.app (.thunk gExprT) (.var 0)))
            (.app (.thunk fExprT) (.var 0)))
            (.lam (.app oy.sym (.app (.thunk pExprT) (.var 1)))))
        else
          let ox := opsX.get
          .clam (.app (.app (.app oy.lazyEq
            (.app (.thunk gExprT) (.app ox.dom (.var 0))))
            (.app (.thunk fExprT) (.app ox.cod (.var 0))))
            (.lam (.app oy.sym (.app (.thunk pExprF) (.app ox.sym (.var 1))))))

private theorem if_bool_congr_ctx {α : Type _} {b₁ b₂ : Bool} (hb : b₁ = b₂)
    {t₁ t₂ e₁ e₂ : α} (ht : b₂ = true → t₁ = t₂) (he : b₂ = false → e₁ = e₂) :
    (if b₁ = true then t₁ else e₁) = (if b₂ = true then t₂ else e₂) := by
  cases hb
  cases h : b₁
  · exact he h
  · exact ht h

theorem compileProofSymStep_eq (diag : Bool) (X Y : RawOb) (f g : RawMor) (p : RawProof)
    {opsX opsY : Thunk PerOps} {fExprT gExprT gExprF : Thunk Expr}
    {pExtEq : Thunk Bool} {pExprT pExprF : Thunk Expr}
    (hOpsX : opsX.get = perOps X) (hOpsY : opsY.get = perOps Y)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hgT : gExprT.get.stripThunks = compileRawMor true g)
    (hgF : gExprF.get.stripThunks = compileRawMor false g)
    (hpExt : pExtEq.get = isExtEq p)
    (hpT : pExprT.get.stripThunks = compileRawProof true p)
    (hpF : pExprF.get.stripThunks = compileRawProof false p) :
    (compileProofSymStep diag (obKind X) (obKind Y) opsX opsY fExprT gExprT gExprF pExtEq pExprT pExprF).stripThunks =
      compileRawProof diag (.sym X Y f g p) := by
  have hG : (if diag || isDiscrete X then gExprT else gExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete X) g := if_compileMor _ gExprT gExprF hgT hgF
  dsimp only [compileProofSymStep, compileRawProof]
  rw [obKind_isDiscrete X]
  cases Y with
  | top => rfl
  | nat =>
    dsimp only [obKind]
    rw [Expr.stripThunks_thunk, hG]
  | omega =>
    dsimp only [obKind]
    rw [hpExt]
    cases isExtEq p
    · rw [if_bool_false, if_bool_false]
      cases diag || isDiscrete X
      · rw [if_bool_false, if_bool_false, hOpsX]
        dsimp only [Expr.stripThunks]
        rw [thunk_fn_eq, hpF, perOps_sym_stripThunks]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks]
        rw [thunk_fn_eq, hpT]
    · rw [if_bool_true, if_bool_true]
      cases diag || isDiscrete X
      · rw [if_bool_false, if_bool_false, Expr.stripThunks_thunk, hgF]
      · rw [if_bool_true, if_bool_true]; rfl
  | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [obKind]
    rw [hpExt]
    cases isExtEq p
    · rw [if_bool_false, if_bool_false, hOpsY]
      cases diag || isDiscrete X
      · rw [if_bool_false, if_bool_false, hOpsX]
        dsimp only [Expr.stripThunks]
        rw [thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hgT, hfT, hpF,
          perOps_lazyEq_stripThunks, perOps_dom_stripThunks, perOps_cod_stripThunks,
          perOps_sym_stripThunks, perOps_sym_stripThunks]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks]
        rw [thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hgT, hfT, hpT,
          perOps_lazyEq_stripThunks, perOps_sym_stripThunks]
    · rw [if_bool_true, if_bool_true, Expr.stripThunks_thunk, hG]

def compileProofTransStep (diag : Bool) (kX kY : ObKind) (xIsCompEqOp : Thunk Bool)
    (opsX opsY : Thunk PerOps) (fShape hShape : Thunk MorShape) (fExprT fExprF hExprT : Thunk Expr)
    (pExtEq qExtEq : Thunk Bool) (pExprT pExprF qExprT qExprF : Thunk Expr) : Expr :=
  let d := diag || kX.isDiscrete
  if matchDiagEqProjShape xIsCompEqOp fShape hShape then
    compileDiagEqProjKind d kY opsY
  else
    match kY with
    | .top => .clam .unit
    | .nat => .thunk (if d then fExprT else fExprF)
    | .omega | .fib | .exp =>
      let ep := pExtEq.get
      let eq := qExtEq.get
      if ep && eq then
        match kY with
        | .omega => if d then valIdOmegaExpr else .thunk fExprF
        | .top | .nat | .fib | .exp => .thunk (if d then fExprT else fExprF)
      else if ep then
        .thunk (if d then qExprT else qExprF)
      else if eq then
        .thunk (if d then pExprT else pExprF)
      else
        match kY with
        | .omega =>
          if d then
            .clam (.pair
              (.lam (.app (.fst (.app (.thunk qExprT) (.var 1)))
                (.app (.fst (.app (.thunk pExprT) (.var 1))) (.var 0))))
              (.lam (.app (.snd (.app (.thunk pExprT) (.var 1)))
                (.app (.snd (.app (.thunk qExprT) (.var 1))) (.var 0)))))
          else
            .clam (.pair
              (.lam (.app (.fst (.app (.thunk qExprF) (.var 1)))
                (.app (.fst (.app (.thunk pExprT) (.app opsX.get.dom (.var 1)))) (.var 0))))
              (.lam (.app (.snd (.app (.thunk pExprT) (.app opsX.get.dom (.var 1))))
                (.app (.snd (.app (.thunk qExprF) (.var 1))) (.var 0)))))
        | .top | .nat | .fib | .exp =>
          let oy := opsY.get
          if d then
            .clam (.app (.app (.app oy.lazyEq
              (.app (.thunk fExprT) (.var 0)))
              (.app (.thunk hExprT) (.var 0)))
              (.lam (.app2 oy.trans
                (.app (.thunk pExprT) (.var 1))
                (.app (.thunk qExprT) (.var 1)))))
          else
            let ox := opsX.get
            .clam (.app (.app (.app oy.lazyEq
              (.app (.thunk fExprT) (.app ox.dom (.var 0))))
              (.app (.thunk hExprT) (.app ox.cod (.var 0))))
              (.lam (.app2 oy.trans
                (.app (.thunk pExprT) (.app ox.dom (.var 1)))
                (.app (.thunk qExprF) (.var 1)))))

theorem compileProofTransStep_eq (diag : Bool) (X Y : RawOb) (f g h : RawMor) (p q : RawProof)
    {xIsCompEqOp : Thunk Bool} {opsX opsY : Thunk PerOps}
    {fShape hShape : Thunk MorShape} {fExprT fExprF hExprT : Thunk Expr}
    {pExtEq qExtEq : Thunk Bool} {pExprT pExprF qExprT qExprF : Thunk Expr}
    (hxEq : xIsCompEqOp.get = isRawCompEqOp X)
    (hOpsX : opsX.get = perOps X) (hOpsY : opsY.get = perOps Y)
    (hfS : fShape.get = morShape f) (hhS : hShape.get = morShape h)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hfF : fExprF.get.stripThunks = compileRawMor false f)
    (hhT : hExprT.get.stripThunks = compileRawMor true h)
    (hpExt : pExtEq.get = isExtEq p) (hqExt : qExtEq.get = isExtEq q)
    (hpT : pExprT.get.stripThunks = compileRawProof true p)
    (hpF : pExprF.get.stripThunks = compileRawProof false p)
    (hqT : qExprT.get.stripThunks = compileRawProof true q)
    (hqF : qExprF.get.stripThunks = compileRawProof false q) :
    (compileProofTransStep diag (obKind X) (obKind Y) xIsCompEqOp opsX opsY fShape hShape fExprT fExprF hExprT
        pExtEq qExtEq pExprT pExprF qExprT qExprF).stripThunks =
      compileRawProof diag (.trans X Y f g h p q) := by
  have hF : (if diag || isDiscrete X then fExprT else fExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete X) f := if_compileMor _ fExprT fExprF hfT hfF
  have hP : (if diag || isDiscrete X then pExprT else pExprF).get.stripThunks =
      compileRawProof (diag || isDiscrete X) p := if_compileProof _ pExprT pExprF hpT hpF
  have hQ : (if diag || isDiscrete X then qExprT else qExprF).get.stripThunks =
      compileRawProof (diag || isDiscrete X) q := if_compileProof _ qExprT qExprF hqT hqF
  dsimp only [compileProofTransStep, compileRawProof]
  rw [matchDiagEqProjShape_eq X hxEq hfS hhS, obKind_isDiscrete X]
  cases matchDiagEqProj X f h
  · rw [if_bool_false, if_bool_false]
    cases Y with
    | top => rfl
    | nat =>
      dsimp only [obKind]
      rw [Expr.stripThunks_thunk, hF]
    | omega =>
      dsimp only [obKind]
      rw [hpExt, hqExt]
      cases isExtEq p <;> cases isExtEq q
      · rw [b_and_ff, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_false]
        cases diag || isDiscrete X
        · rw [if_bool_false, if_bool_false, hOpsX]
          dsimp only [Expr.stripThunks]
          rw [thunk_fn_eq, thunk_fn_eq, hqF, hpT, perOps_dom_stripThunks]
        · rw [if_bool_true, if_bool_true]
          dsimp only [Expr.stripThunks]
          rw [thunk_fn_eq, thunk_fn_eq, hqT, hpT]
      · rw [b_and_ft, if_bool_false, if_bool_false, if_bool_false, if_bool_false,
            if_bool_true, if_bool_true, Expr.stripThunks_thunk, hP]
      · rw [b_and_tf, if_bool_true, if_bool_true, if_bool_false, if_bool_false,
            Expr.stripThunks_thunk, hQ]
      · rw [b_and_tt, if_bool_true, if_bool_true]
        cases diag || isDiscrete X
        · rw [if_bool_false, if_bool_false, Expr.stripThunks_thunk, hfF]
        · rw [if_bool_true, if_bool_true]; rfl
    | fib _ _ _ _ _ | exp _ _ =>
      dsimp only [obKind]
      rw [hpExt, hqExt]
      cases isExtEq p <;> cases isExtEq q
      · rw [b_and_ff, if_bool_false, if_bool_false, if_bool_false, if_bool_false,
            if_bool_false, if_bool_false, hOpsY]
        cases diag || isDiscrete X
        · rw [if_bool_false, if_bool_false, hOpsX]
          dsimp only [Expr.stripThunks, Expr.app2]
          rw [thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hfT, hhT, hpT, hqF,
            perOps_lazyEq_stripThunks, perOps_trans_stripThunks, perOps_dom_stripThunks, perOps_cod_stripThunks]
        · rw [if_bool_true, if_bool_true]
          dsimp only [Expr.stripThunks, Expr.app2]
          rw [thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hfT, hhT, hpT, hqT,
            perOps_lazyEq_stripThunks, perOps_trans_stripThunks]
      · rw [b_and_ft, if_bool_false, if_bool_false, if_bool_false, if_bool_false,
            if_bool_true, if_bool_true, Expr.stripThunks_thunk, hP]
      · rw [b_and_tf, if_bool_true, if_bool_true, if_bool_false, if_bool_false,
            Expr.stripThunks_thunk, hQ]
      · rw [b_and_tt, if_bool_true, if_bool_true, Expr.stripThunks_thunk, hF]
  · rw [if_bool_true, if_bool_true]
    exact compileDiagEqProjKind_eq (diag || isDiscrete X) Y hOpsY

def compileProofCongStep (diag : Bool) (kX kY kZ : ObKind)
    (f1Shape g1Shape : Thunk MorShape) (f1ExprT f1ExprF g1ExprT g1ExprF : Thunk Expr)
    (pExtEq qExtEq : Thunk Bool) (pExprT pExprF qExprT qExprF : Thunk Expr) : Expr :=
  let d := diag || kX.isDiscrete
  match kZ with
  | .top => .clam .unit
  | .nat =>
    compExprShape f1Shape g1Shape
      (if d || kY.isDiscrete then f1ExprT else f1ExprF)
      (if d then g1ExprT else g1ExprF)
  | .omega | .fib | .exp =>
    let ep := pExtEq.get
    let eq := qExtEq.get
    if ep && eq then
      match kZ with
      | .omega =>
        if d then valIdOmegaExpr
        else compExprShape f1Shape g1Shape
          (if d || kY.isDiscrete then f1ExprT else f1ExprF)
          (if d then g1ExprT else g1ExprF)
      | .top | .nat | .fib | .exp =>
        compExprShape f1Shape g1Shape
          (if d || kY.isDiscrete then f1ExprT else f1ExprF)
          (if d then g1ExprT else g1ExprF)
    else if ep then
      compExprLShape f1Shape (if kY.isDiscrete then f1ExprT else f1ExprF) (if d then qExprT else qExprF)
    else if eq then
      compExprRShape g1Shape (if d || kY.isDiscrete then pExprT else pExprF) (if d then g1ExprT else g1ExprF)
    else
      .clam (.app (.thunk (if kY.isDiscrete then pExprT else pExprF))
        (.app (.thunk (if d then qExprT else qExprF)) (.var 0)))

theorem compileProofCongStep_eq (diag : Bool) (X Y Z : RawOb) (f₁ f₂ g₁ g₂ : RawMor) (p q : RawProof)
    {f1Shape g1Shape : Thunk MorShape} {f1ExprT f1ExprF g1ExprT g1ExprF : Thunk Expr}
    {pExtEq qExtEq : Thunk Bool} {pExprT pExprF qExprT qExprF : Thunk Expr}
    (hf1S : f1Shape.get = morShape f₁) (hg1S : g1Shape.get = morShape g₁)
    (hf1T : f1ExprT.get.stripThunks = compileRawMor true f₁) (hf1F : f1ExprF.get.stripThunks = compileRawMor false f₁)
    (hg1T : g1ExprT.get.stripThunks = compileRawMor true g₁) (hg1F : g1ExprF.get.stripThunks = compileRawMor false g₁)
    (hpExt : pExtEq.get = isExtEq p) (hqExt : qExtEq.get = isExtEq q)
    (hpT : pExprT.get.stripThunks = compileRawProof true p) (hpF : pExprF.get.stripThunks = compileRawProof false p)
    (hqT : qExprT.get.stripThunks = compileRawProof true q) (hqF : qExprF.get.stripThunks = compileRawProof false q) :
    (compileProofCongStep diag (obKind X) (obKind Y) (obKind Z) f1Shape g1Shape
        f1ExprT f1ExprF g1ExprT g1ExprF pExtEq qExtEq pExprT pExprF qExprT qExprF).stripThunks =
      compileRawProof diag (.cong X Y Z f₁ f₂ g₁ g₂ p q) := by
  have hF : (if (diag || isDiscrete X) || isDiscrete Y then f1ExprT else f1ExprF).get.stripThunks =
      compileRawMor ((diag || isDiscrete X) || isDiscrete Y) f₁ := if_compileMor _ f1ExprT f1ExprF hf1T hf1F
  have hFY : (if isDiscrete Y then f1ExprT else f1ExprF).get.stripThunks =
      compileRawMor (isDiscrete Y) f₁ := if_compileMor _ f1ExprT f1ExprF hf1T hf1F
  have hG : (if diag || isDiscrete X then g1ExprT else g1ExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete X) g₁ := if_compileMor _ g1ExprT g1ExprF hg1T hg1F
  have hP : (if (diag || isDiscrete X) || isDiscrete Y then pExprT else pExprF).get.stripThunks =
      compileRawProof ((diag || isDiscrete X) || isDiscrete Y) p := if_compileProof _ pExprT pExprF hpT hpF
  have hPY : (if isDiscrete Y then pExprT else pExprF).get.stripThunks =
      compileRawProof (isDiscrete Y) p := if_compileProof _ pExprT pExprF hpT hpF
  have hQ : (if diag || isDiscrete X then qExprT else qExprF).get.stripThunks =
      compileRawProof (diag || isDiscrete X) q := if_compileProof _ qExprT qExprF hqT hqF
  have hFG := compExprShape_eq hf1S hg1S hF hG
  have hFQ := compExprLShape_eq hf1S hFY hQ
  have hPG := compExprRShape_eq hg1S hP hG
  dsimp only [compileProofCongStep, compileRawProof]
  rw [obKind_isDiscrete X, obKind_isDiscrete Y, hpExt, hqExt]
  cases Z with
  | top => rfl
  | nat => dsimp only [obKind]; exact hFG
  | omega =>
    dsimp only [obKind]
    cases isExtEq p <;> cases isExtEq q
    · rw [b_and_ff, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks]
      rw [thunk_fn_eq, thunk_fn_eq, hPY, hQ]
    · rw [b_and_ft, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_true, if_bool_true]
      exact hPG
    · rw [b_and_tf, if_bool_true, if_bool_true, if_bool_false, if_bool_false]
      exact hFQ
    · rw [b_and_tt, if_bool_true, if_bool_true]
      cases hdx : (diag || isDiscrete X)
      · rw [hdx, if_bool_false] at hFG
        rw [if_bool_false, if_bool_false, if_bool_false]
        exact hFG
      · rw [if_bool_true, if_bool_true]; rfl
  | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [obKind]
    cases isExtEq p <;> cases isExtEq q
    · rw [b_and_ff, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks]
      rw [thunk_fn_eq, thunk_fn_eq, hPY, hQ]
    · rw [b_and_ft, if_bool_false, if_bool_false, if_bool_false, if_bool_false, if_bool_true, if_bool_true]
      exact hPG
    · rw [b_and_tf, if_bool_true, if_bool_true, if_bool_false, if_bool_false]
      exact hFQ
    · rw [b_and_tt, if_bool_true, if_bool_true]
      exact hFG

def compileProofAssStep (diag : Bool) (kX kY kZ kU : ObKind)
    (fShape gShape hShape : Thunk MorShape)
    (fExprT fExprF gExprT gExprF hExprT hExprF : Thunk Expr) : Expr :=
  let d := diag || kX.isDiscrete
  let tail : Thunk Expr := Thunk.mk fun () =>
    compExprShape gShape hShape
      (if d || kY.isDiscrete then gExprT else gExprF)
      (if d then hExprT else hExprF)
  match kU with
  | .top => .clam .unit
  | .omega =>
    if d then valIdOmegaExpr
    else compExprLShape fShape (if d || kZ.isDiscrete then fExprT else fExprF) tail
  | .nat | .fib | .exp =>
    compExprLShape fShape (if d || kZ.isDiscrete then fExprT else fExprF) tail

theorem compileProofAssStep_eq (diag : Bool) (X Y Z U : RawOb) (f g h : RawMor)
    {fShape gShape hShape : Thunk MorShape}
    {fExprT fExprF gExprT gExprF hExprT hExprF : Thunk Expr}
    (hfS : fShape.get = morShape f) (hgS : gShape.get = morShape g) (hhS : hShape.get = morShape h)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hfF : fExprF.get.stripThunks = compileRawMor false f)
    (hgT : gExprT.get.stripThunks = compileRawMor true g)
    (hgF : gExprF.get.stripThunks = compileRawMor false g)
    (hhT : hExprT.get.stripThunks = compileRawMor true h)
    (hhF : hExprF.get.stripThunks = compileRawMor false h) :
    (compileProofAssStep diag (obKind X) (obKind Y) (obKind Z) (obKind U) fShape gShape hShape
        fExprT fExprF gExprT gExprF hExprT hExprF).stripThunks =
      compileRawProof diag (.ass X Y Z U f g h) := by
  have hF : (if (diag || isDiscrete X) || isDiscrete Z then fExprT else fExprF).get.stripThunks =
      compileRawMor ((diag || isDiscrete X) || isDiscrete Z) f := if_compileMor _ fExprT fExprF hfT hfF
  have hG : (if (diag || isDiscrete X) || isDiscrete Y then gExprT else gExprF).get.stripThunks =
      compileRawMor ((diag || isDiscrete X) || isDiscrete Y) g := if_compileMor _ gExprT gExprF hgT hgF
  have hH : (if diag || isDiscrete X then hExprT else hExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete X) h := if_compileMor _ hExprT hExprF hhT hhF
  have hGH : (Thunk.mk fun () => compExprShape gShape hShape
      (if (diag || isDiscrete X) || isDiscrete Y then gExprT else gExprF)
      (if diag || isDiscrete X then hExprT else hExprF)).get.stripThunks =
      compExpr g h (compileRawMor ((diag || isDiscrete X) || isDiscrete Y) g)
        (compileRawMor (diag || isDiscrete X) h) :=
    compExprShape_eq hgS hhS hG hH
  have hAll := compExprLShape_eq hfS hF hGH
  dsimp only [compileProofAssStep, compileRawProof]
  rw [obKind_isDiscrete X, obKind_isDiscrete Y, obKind_isDiscrete Z]
  cases U with
  | top => rfl
  | omega =>
    rw [obKind_omega]; dsimp only
    cases hdx : (diag || isDiscrete X)
    · rw [hdx, if_bool_false] at hAll
      rw [if_bool_false, if_bool_false, if_bool_false]
      exact hAll
    · rw [if_bool_true, if_bool_true]; rfl
  | nat | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [obKind]
    exact hAll

def compileProofPi1Pi2Step (diag : Bool) (kS : ObKind) (opsS : Thunk PerOps) (gExprF : Thunk Expr) : Expr :=
  match kS with
  | .top => .clam .unit
  | .nat => .clam (.thd4 (.var 0))
  | .omega | .fib | .exp =>
    if diag then .clam (.thd4 (.var 0))
    else .clam (.app2 opsS.get.trans (.thd4 (.var 0)) (.app (.thunk gExprF) (.snd4 (.var 0))))

theorem compileProofPi1Pi2Step_eq (diag : Bool) (X Y S : RawOb) (f g : RawMor)
    {opsS : Thunk PerOps} {gExprF : Thunk Expr}
    (hOpsS : opsS.get = perOps S) (hgF : gExprF.get.stripThunks = compileRawMor false g) :
    (compileProofPi1Pi2Step diag (obKind S) opsS gExprF).stripThunks =
      compileRawProof diag (.pi1Pi2 X Y S f g) := by
  cases S with
  | top | nat => rfl
  | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileProofPi1Pi2Step, compileRawProof, obKind]
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsS]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.snd4, Expr.thd4]
      rw [perOps_trans_stripThunks, thunk_fn_eq, hgF]
    · rw [if_bool_true, if_bool_true]; rfl

def compileProofFibUniqueStep (diag : Bool) (kS kZ : ObKind)
    (aExprT aExprF bExprT bExprF : Thunk Expr) (p1ExtEq p2ExtEq : Thunk Bool)
    (p1ExprT p1ExprF p2ExprT p2ExprF : Thunk Expr) : Expr :=
  let d := diag || kZ.isDiscrete
  match kS with
  | .top =>
    if p1ExtEq.get && p2ExtEq.get then
      .thunk (if d then aExprT else aExprF)
    else
      .clam (.tuple4
        (.app (.thunk (if d then p1ExprT else p1ExprF)) (.var 0))
        (.app (.thunk (if d then p2ExprT else p2ExprF)) (.var 0))
        .unit
        .unit)
  | .nat | .omega | .fib | .exp =>
    .clam (.tuple4
      (.app (.thunk (if d then p1ExprT else p1ExprF)) (.var 0))
      (.app (.thunk (if d then p2ExprT else p2ExprF)) (.var 0))
      (.thd4 (.app (.thunk (if d then aExprT else aExprF)) (.var 0)))
      (.fth4 (.app (.thunk (if d then bExprT else bExprF)) (.var 0))))

theorem compileProofFibUniqueStep_eq (diag : Bool) (X Y S Z : RawOb)
    (f g a b : RawMor) (p₁ p₂ : RawProof)
    {aExprT aExprF bExprT bExprF : Thunk Expr} {p1ExtEq p2ExtEq : Thunk Bool}
    {p1ExprT p1ExprF p2ExprT p2ExprF : Thunk Expr}
    (haT : aExprT.get.stripThunks = compileRawMor true a) (haF : aExprF.get.stripThunks = compileRawMor false a)
    (hbT : bExprT.get.stripThunks = compileRawMor true b) (hbF : bExprF.get.stripThunks = compileRawMor false b)
    (hp1Ext : p1ExtEq.get = isExtEq p₁) (hp2Ext : p2ExtEq.get = isExtEq p₂)
    (hp1T : p1ExprT.get.stripThunks = compileRawProof true p₁) (hp1F : p1ExprF.get.stripThunks = compileRawProof false p₁)
    (hp2T : p2ExprT.get.stripThunks = compileRawProof true p₂) (hp2F : p2ExprF.get.stripThunks = compileRawProof false p₂) :
    (compileProofFibUniqueStep diag (obKind S) (obKind Z) aExprT aExprF bExprT bExprF p1ExtEq p2ExtEq
        p1ExprT p1ExprF p2ExprT p2ExprF).stripThunks =
      compileRawProof diag (.fibUnique X Y S Z f g a b p₁ p₂) := by
  have ha : (if diag || isDiscrete Z then aExprT else aExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete Z) a := if_compileMor _ aExprT aExprF haT haF
  have hb : (if diag || isDiscrete Z then bExprT else bExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete Z) b := if_compileMor _ bExprT bExprF hbT hbF
  have hp1 : (if diag || isDiscrete Z then p1ExprT else p1ExprF).get.stripThunks =
      compileRawProof (diag || isDiscrete Z) p₁ := if_compileProof _ p1ExprT p1ExprF hp1T hp1F
  have hp2 : (if diag || isDiscrete Z then p2ExprT else p2ExprF).get.stripThunks =
      compileRawProof (diag || isDiscrete Z) p₂ := if_compileProof _ p2ExprT p2ExprF hp2T hp2F
  dsimp only [compileProofFibUniqueStep, compileRawProof]
  rw [obKind_isDiscrete Z, hp1Ext, hp2Ext]
  cases S with
  | top =>
    dsimp only [obKind]
    cases isExtEq p₁ <;> cases isExtEq p₂
    · rw [b_and_ff, if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, hp1, hp2]
    · rw [b_and_ft, if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, hp1, hp2]
    · rw [b_and_tf, if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, hp1, hp2]
    · rw [b_and_tt, if_bool_true, if_bool_true, Expr.stripThunks_thunk, ha]
  | nat | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [obKind, Expr.stripThunks, Expr.tuple4, Expr.thd4, Expr.fth4]
    rw [thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hp1, hp2, ha, hb]

def compileProofCurryUniqueStep (diag : Bool) (kX kZ : ObKind) (opsZ : Thunk PerOps)
    (fExprT fExprF gExprT gExprF : Thunk Expr) (pExtEq : Thunk Bool) (pExprT pExprF : Thunk Expr) : Expr :=
  let d := diag || kZ.isDiscrete
  let fSelf := if kX.isDiscrete then fExprT else fExprF
  let mkSelf := .clam (.lam (.app (.thunk fSelf) (.tuple4 (.var 1) (.var 0) .unit .unit)))
  if pExtEq.get then
    match kZ with
    | .top =>
      .clam (.letE (.app mkSelf .unit)
        (.tuple3 (.fst3 (.app (.thunk gExprT) (.var 1))) (.var 0) (.var 0)))
    | .nat =>
      .clam (.letE (.app mkSelf (.var 0))
        (.tuple3 (.fst3 (.app (.thunk gExprT) (.var 1))) (.var 0) (.var 0)))
    | .omega | .fib | .exp =>
      if d then
        .clam (.letE (.app mkSelf (.app opsZ.get.cod (.var 0)))
          (.tuple3 (.fst3 (.app (.thunk gExprT) (.var 1))) (.var 0) (.var 0)))
      else
        let mkOff := .clam (.lam (.app (.thunk fExprF) (.tuple4 (.var 1) (.var 0) .unit .unit)))
        .clam (.tuple3
          (.fst3 (.app (.thunk gExprF) (.var 0)))
          (.app mkSelf (.app opsZ.get.cod (.var 0)))
          (.app mkOff (.var 0)))
  else
    let pUse := if d && kX.isDiscrete then pExprT else pExprF
    match kZ with
    | .top =>
      .clam (.tuple3
        (.fst3 (.app (.thunk gExprT) (.var 0)))
        (.app mkSelf .unit)
        (.lam (.app (.thunk pUse) (.tuple4 (.var 1) (.var 0) .unit .unit))))
    | .nat =>
      .clam (.tuple3
        (.fst3 (.app (.thunk gExprT) (.var 0)))
        (.app mkSelf (.var 0))
        (.lam (.app (.thunk pUse) (.tuple4 (.var 1) (.var 0) .unit .unit))))
    | .omega | .fib | .exp =>
      .clam (.tuple3
        (.fst3 (.app (.thunk (if d then gExprT else gExprF)) (.var 0)))
        (.app mkSelf (.app opsZ.get.cod (.var 0)))
        (.lam (.app (.thunk pUse) (.tuple4 (.var 1) (.var 0) .unit .unit))))

theorem compileProofCurryUniqueStep_eq (diag : Bool) (X Y Z : RawOb) (f g : RawMor) (q p : RawProof)
    {opsZ : Thunk PerOps} {fExprT fExprF gExprT gExprF : Thunk Expr}
    {pExtEq : Thunk Bool} {pExprT pExprF : Thunk Expr}
    (hOpsZ : opsZ.get = perOps Z)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hfF : fExprF.get.stripThunks = compileRawMor false f)
    (hgT : gExprT.get.stripThunks = compileRawMor true g)
    (hgF : gExprF.get.stripThunks = compileRawMor false g)
    (hpExt : pExtEq.get = isExtEq p)
    (hpT : pExprT.get.stripThunks = compileRawProof true p)
    (hpF : pExprF.get.stripThunks = compileRawProof false p) :
    (compileProofCurryUniqueStep diag (obKind X) (obKind Z) opsZ fExprT fExprF gExprT gExprF pExtEq pExprT pExprF).stripThunks =
      compileRawProof diag (.curryUnique X Y Z f g q p) := by
  have hg : (if diag || isDiscrete Z then gExprT else gExprF).get.stripThunks =
      compileRawMor (diag || isDiscrete Z) g := if_compileMor _ gExprT gExprF hgT hgF
  have hfS : (if isDiscrete X then fExprT else fExprF).get.stripThunks =
      compileRawMor (isDiscrete X) f := if_compileMor _ fExprT fExprF hfT hfF
  have hpUse : (if (diag || isDiscrete Z) && isDiscrete X then pExprT else pExprF).get.stripThunks =
      compileRawProof ((diag || isDiscrete Z) && isDiscrete X) p := if_compileProof _ pExprT pExprF hpT hpF
  dsimp only [compileProofCurryUniqueStep, compileRawProof]
  rw [obKind_isDiscrete Z, obKind_isDiscrete X, hpExt]
  cases isExtEq p
  · rw [if_bool_false, if_bool_false]
    cases Z with
    | top | nat =>
      dsimp only [obKind, Expr.stripThunks, Expr.tuple3, Expr.fst3, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hgT, hfS, hpUse]
    | omega | fib _ _ _ _ _ | exp _ _ =>
      dsimp only [obKind, Expr.stripThunks, Expr.tuple3, Expr.fst3, Expr.tuple4]
      rw [hOpsZ, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq,
          hg, hfS, perOps_cod_stripThunks, hpUse]
  · rw [if_bool_true, if_bool_true]
    cases Z with
    | top | nat =>
      dsimp only [obKind, Expr.stripThunks, Expr.tuple3, Expr.fst3, Expr.tuple4]
      rw [thunk_fn_eq, thunk_fn_eq, hfS, hgT]
    | omega | fib _ _ _ _ _ | exp _ _ =>
      dsimp only [obKind]
      cases diag || isDiscrete _
      · rw [if_bool_false, if_bool_false]
        dsimp only [Expr.stripThunks, Expr.tuple3, Expr.fst3, Expr.tuple4]
        rw [hOpsZ, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq,
            hgF, hfS, hfF, perOps_cod_stripThunks]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks, Expr.tuple3, Expr.fst3, Expr.tuple4]
        rw [hOpsZ, thunk_fn_eq, thunk_fn_eq, hgT, hfS, perOps_cod_stripThunks]

def compileProofRecSStep (kX : ObKind) (zExprT sExprT : Thunk Expr) : Expr :=
  match kX with
  | .top => .clam .unit
  | .omega => valIdOmegaExpr
  | .nat | .fib | .exp =>
    .clam (.letE (.thunk sExprT)
      (.app (.var 0)
        (.natRec
          (.app (.thunk zExprT) .unit)
          (.lam (.lam (.app (.var 2) (.var 0))))
          (.var 1))))

theorem compileProofRecSStep_eq (diag : Bool) (X : RawOb) (z s : RawMor)
    {zExprT sExprT : Thunk Expr}
    (hzT : zExprT.get.stripThunks = compileRawMor true z)
    (hsT : sExprT.get.stripThunks = compileRawMor true s) :
    (compileProofRecSStep (obKind X) zExprT sExprT).stripThunks = compileRawProof diag (.recS X z s) := by
  cases X with
  | top | omega => rfl
  | nat | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileProofRecSStep, compileRawProof, obKind, Expr.stripThunks]
    rw [thunk_fn_eq, thunk_fn_eq, hsT, hzT]

def compileProofRecUniqueStep (kX : ObKind) (opsX : Thunk PerOps)
    (sExprF fExprT pzExprT psExprT : Thunk Expr) : Expr :=
  match kX with
  | .top => .clam .unit
  | .nat => .thunk fExprT
  | .omega | .fib | .exp =>
    .clam (.natRec
      (.app (.thunk pzExprT) .unit)
      (.lam (.lam
        (.app2 opsX.get.trans
          (.app (.thunk psExprT) (.var 1))
          (.app (.thunk sExprF) (.var 0)))))
      (.var 0))

theorem compileProofRecUniqueStep_eq (diag : Bool) (X : RawOb) (z s f : RawMor) (pz ps : RawProof)
    {opsX : Thunk PerOps} {sExprF fExprT pzExprT psExprT : Thunk Expr}
    (hOpsX : opsX.get = perOps X)
    (hsF : sExprF.get.stripThunks = compileRawMor false s)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hpzT : pzExprT.get.stripThunks = compileRawProof true pz)
    (hpsT : psExprT.get.stripThunks = compileRawProof true ps) :
    (compileProofRecUniqueStep (obKind X) opsX sExprF fExprT pzExprT psExprT).stripThunks =
      compileRawProof diag (.recUnique X z s f pz ps) := by
  cases X with
  | top => rfl
  | nat =>
    dsimp only [compileProofRecUniqueStep, compileRawProof, obKind]
    rw [Expr.stripThunks_thunk, hfT]
  | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileProofRecUniqueStep, compileRawProof, obKind, Expr.stripThunks, Expr.app2]
    rw [hOpsX, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq,
        hpzT, perOps_trans_stripThunks, hpsT, hsF]

def compileProofChiCommStep (opsX : Thunk PerOps) (fExprT : Thunk Expr) : Expr :=
  .clam (.letE (.app opsX.get.dom (.var 0))
    (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (.thunk fExprT) (.var 1))))))

theorem compileProofChiCommStep_eq (diag : Bool) (X Y : RawOb) (f : RawMor) (mono : RawProof)
    {opsX : Thunk PerOps} {fExprT : Thunk Expr}
    (hOpsX : opsX.get = perOps X) (hfT : fExprT.get.stripThunks = compileRawMor true f) :
    (compileProofChiCommStep opsX fExprT).stripThunks = compileRawProof diag (.chiComm X Y f mono) := by
  dsimp only [compileProofChiCommStep, compileRawProof, Expr.stripThunks]
  rw [hOpsX, perOps_dom_stripThunks, thunk_fn_eq, hfT]

def compileProofOmegaFactorStep (diag : Bool) (kY : ObKind) (opsY : Thunk PerOps) : Expr :=
  match kY with
  | .top => .clam .unit
  | .nat => .clam (.fst4 (.var 0))
  | .omega | .fib | .exp =>
    if diag then
      .clam (.snd (.app (.snd (.thd4 (.var 0))) .unit))
    else
      .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
        (.app2 opsY.get.trans (.snd (.var 0)) (.fst4 (.var 1))))

theorem compileProofOmegaFactorStep_eq (diag : Bool) (X Y : RawOb) (f : RawMor) (mono : RawProof)
    {opsY : Thunk PerOps} (hOpsY : opsY.get = perOps Y) :
    (compileProofOmegaFactorStep diag (obKind Y) opsY).stripThunks =
      compileRawProof diag (.omegaFactor X Y f mono) := by
  cases Y with
  | top | nat => rfl
  | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [compileProofOmegaFactorStep, compileRawProof, obKind]
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsY]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.fst4, Expr.thd4]
      rw [perOps_trans_stripThunks]
    · rw [if_bool_true, if_bool_true]; rfl

def compileProofChiUniqueStep (diag : Bool) (kY : ObKind) (opsY : Thunk PerOps)
    (fExprF gExprF uExprT vExprT : Thunk Expr) (p1ExtEq p2ExtEq : Thunk Bool)
    (p1ExprT p2ExprT : Thunk Expr) : Expr :=
  let d := diag || kY.isDiscrete
  let fwdBody := .thunk (Thunk.mk fun () =>
    let oy := opsY.get
    if p1ExtEq.get then
      if d then
        .letE (.pair (.lam .unit) (.lam (.var 1)))
        (.letE (.tuple4 (.app oy.dom (.var 2)) .unit (.var 0) (.var 0))
        (.letE (.app (.thunk uExprT) (.var 0))
          (.app (.snd (.thd4 (.var 0))) .unit)))
      else
        .letE (.pair (.lam .unit) (.lam (.var 1)))
        (.letE (.tuple4 (.app oy.dom (.var 2)) .unit (.var 0) (.var 0))
        (.letE (.app (.thunk uExprT) (.var 0))
        (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.app (.fst (.app (.thunk gExprF) (.var 5))) (.var 0)))))
    else
      .letE (.pair (.lam .unit) (.lam (.var 1)))
      (.letE (.tuple4 (.app oy.dom (.var 2)) .unit (.var 0) (.var 0))
      (.letE (.app (.thunk uExprT) (.var 0))
      (.letE (.app (.snd (.thd4 (.var 0))) .unit)
      (.letE (.app (.thunk p1ExprT) (.var 2))
      (.letE (.app2 oy.trans (.var 0) (.var 6))
        (.app (.fst (.app (.thunk gExprF) (.var 0))) (.var 2))))))))
  let bwdBody := .thunk (Thunk.mk fun () =>
    let oy := opsY.get
    if p2ExtEq.get then
      if d then
        .letE (.pair (.lam .unit) (.lam (.var 1)))
        (.letE (.tuple4 (.app oy.cod (.var 2)) .unit (.var 0) (.var 0))
        (.letE (.app (.thunk vExprT) (.var 0))
          (.app (.snd (.thd4 (.var 0))) .unit)))
      else
        .letE (.pair (.lam .unit) (.lam (.var 1)))
        (.letE (.tuple4 (.app oy.cod (.var 2)) .unit (.var 0) (.var 0))
        (.letE (.app (.thunk vExprT) (.var 0))
        (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.app (.fst (.app (.thunk fExprF) (.app oy.sym (.var 5)))) (.var 0)))))
    else
      .letE (.pair (.lam .unit) (.lam (.var 1)))
      (.letE (.tuple4 (.app oy.cod (.var 2)) .unit (.var 0) (.var 0))
      (.letE (.app (.thunk vExprT) (.var 0))
      (.letE (.app (.snd (.thd4 (.var 0))) .unit)
      (.letE (.app (.thunk p2ExprT) (.var 2))
      (.letE (.app2 oy.trans (.var 0) (.app oy.sym (.var 6)))
        (.app (.fst (.app (.thunk fExprF) (.var 0))) (.var 2))))))))
  .clam (.pair (.lam fwdBody) (.lam bwdBody))

theorem compileProofChiUniqueStep_eq (diag : Bool) (Y : RawOb) (f g u v : RawMor) (p₁ p₂ : RawProof)
    {opsY : Thunk PerOps} {fExprF gExprF uExprT vExprT : Thunk Expr}
    {p1ExtEq p2ExtEq : Thunk Bool} {p1ExprT p2ExprT : Thunk Expr}
    (hOpsY : opsY.get = perOps Y)
    (hfF : fExprF.get.stripThunks = compileRawMor false f)
    (hgF : gExprF.get.stripThunks = compileRawMor false g)
    (huT : uExprT.get.stripThunks = compileRawMor true u)
    (hvT : vExprT.get.stripThunks = compileRawMor true v)
    (hp1Ext : p1ExtEq.get = isExtEq p₁) (hp2Ext : p2ExtEq.get = isExtEq p₂)
    (hp1T : p1ExprT.get.stripThunks = compileRawProof true p₁)
    (hp2T : p2ExprT.get.stripThunks = compileRawProof true p₂) :
    (compileProofChiUniqueStep diag (obKind Y) opsY fExprF gExprF uExprT vExprT p1ExtEq p2ExtEq p1ExprT p2ExprT).stripThunks =
      compileRawProof diag (.chiUnique Y f g u v p₁ p₂) := by
  dsimp only [compileProofChiUniqueStep, compileRawProof, Expr.stripThunks]
  rw [obKind_isDiscrete Y, hOpsY, hp1Ext, hp2Ext]
  have hFwd :
      (if isExtEq p₁ = true then
        if (diag || isDiscrete Y) = true then
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).dom (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.thunk uExprT) (Expr.var 0))
                (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)))
        else
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).dom (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.thunk uExprT) (Expr.var 0))
                (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                  (Expr.app (Expr.fst (Expr.app (Expr.thunk gExprF) (Expr.var 5))) (Expr.var 0)))))
      else
        Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
          (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).dom (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
            (Expr.letE (Expr.app (Expr.thunk uExprT) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                (Expr.letE (Expr.app (Expr.thunk p1ExprT) (Expr.var 2))
                  (Expr.letE (Expr.app2 (perOps Y).trans (Expr.var 0) (Expr.var 6))
                    (Expr.app (Expr.fst (Expr.app (Expr.thunk gExprF) (Expr.var 0))) (Expr.var 2)))))))).stripThunks =
      if isExtEq p₁ = true then
        if (diag || isDiscrete Y) = true then
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).dom (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (compileRawMor true u) (Expr.var 0))
                (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)))
        else
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).dom (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (compileRawMor true u) (Expr.var 0))
                (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                  (Expr.app (Expr.fst (Expr.app (compileRawMor false g) (Expr.var 5))) (Expr.var 0)))))
      else
        Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
          (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).dom (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
            (Expr.letE (Expr.app (compileRawMor true u) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                (Expr.letE (Expr.app (compileRawProof true p₁) (Expr.var 2))
                  (Expr.letE (Expr.app2 (perOps Y).trans (Expr.var 0) (Expr.var 6))
                    (Expr.app (Expr.fst (Expr.app (compileRawMor false g) (Expr.var 0))) (Expr.var 2))))))) := by
    cases isExtEq p₁
    · rw [if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.thd4]
      rw [perOps_dom_stripThunks, perOps_trans_stripThunks,
          thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, huT, hp1T, hgF]
    · rw [if_bool_true, if_bool_true]
      cases diag || isDiscrete Y
      · rw [if_bool_false, if_bool_false]
        dsimp only [Expr.stripThunks, Expr.tuple4, Expr.thd4]
        rw [perOps_dom_stripThunks, thunk_fn_eq, thunk_fn_eq, huT, hgF]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks, Expr.tuple4, Expr.thd4]
        rw [perOps_dom_stripThunks, thunk_fn_eq, huT]
  have hBwd :
      (if isExtEq p₂ = true then
        if (diag || isDiscrete Y) = true then
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).cod (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.thunk vExprT) (Expr.var 0))
                (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)))
        else
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).cod (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.thunk vExprT) (Expr.var 0))
                (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                  (Expr.app (Expr.fst (Expr.app (Expr.thunk fExprF) (Expr.app (perOps Y).sym (Expr.var 5)))) (Expr.var 0)))))
      else
        Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
          (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).cod (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
            (Expr.letE (Expr.app (Expr.thunk vExprT) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                (Expr.letE (Expr.app (Expr.thunk p2ExprT) (Expr.var 2))
                  (Expr.letE (Expr.app2 (perOps Y).trans (Expr.var 0) (Expr.app (perOps Y).sym (Expr.var 6)))
                    (Expr.app (Expr.fst (Expr.app (Expr.thunk fExprF) (Expr.var 0))) (Expr.var 2)))))))).stripThunks =
      if isExtEq p₂ = true then
        if (diag || isDiscrete Y) = true then
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).cod (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (compileRawMor true v) (Expr.var 0))
                (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)))
        else
          Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
            (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).cod (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
              (Expr.letE (Expr.app (compileRawMor true v) (Expr.var 0))
                (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                  (Expr.app (Expr.fst (Expr.app (compileRawMor false f) (Expr.app (perOps Y).sym (Expr.var 5)))) (Expr.var 0)))))
      else
        Expr.letE (Expr.pair (Expr.lam Expr.unit) (Expr.lam (Expr.var 1)))
          (Expr.letE (Expr.tuple4 (Expr.app (perOps Y).cod (Expr.var 2)) Expr.unit (Expr.var 0) (Expr.var 0))
            (Expr.letE (Expr.app (compileRawMor true v) (Expr.var 0))
              (Expr.letE (Expr.app (Expr.snd (Expr.thd4 (Expr.var 0))) Expr.unit)
                (Expr.letE (Expr.app (compileRawProof true p₂) (Expr.var 2))
                  (Expr.letE (Expr.app2 (perOps Y).trans (Expr.var 0) (Expr.app (perOps Y).sym (Expr.var 6)))
                    (Expr.app (Expr.fst (Expr.app (compileRawMor false f) (Expr.var 0))) (Expr.var 2))))))) := by
    cases isExtEq p₂
    · rw [if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.thd4]
      rw [perOps_cod_stripThunks, perOps_trans_stripThunks, perOps_sym_stripThunks,
          thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hvT, hp2T, hfF]
    · rw [if_bool_true, if_bool_true]
      cases diag || isDiscrete Y
      · rw [if_bool_false, if_bool_false]
        dsimp only [Expr.stripThunks, Expr.tuple4, Expr.thd4]
        rw [perOps_cod_stripThunks, perOps_sym_stripThunks,
            thunk_fn_eq, thunk_fn_eq, hvT, hfF]
      · rw [if_bool_true, if_bool_true]
        dsimp only [Expr.stripThunks, Expr.tuple4, Expr.thd4]
        rw [perOps_cod_stripThunks, thunk_fn_eq, hvT]
  rw [hFwd, hBwd]

def compileProofImIntroStep (diag : Bool) (kE : ObKind) (opsE : Thunk PerOps) (pExprT : Thunk Expr) : Expr :=
  if diag || kE.isDiscrete then
    .clam (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (.thunk pExprT) (.var 1)))))
  else
    .clam (.pair (.lam .unit)
      (.lam (.letE (.app opsE.get.dom (.var 1)) (.pair (.var 0) (.app (.thunk pExprT) (.var 0))))))

theorem compileProofImIntroStep_eq (diag : Bool) (E B : RawOb) (p : RawMor)
    {opsE : Thunk PerOps} {pExprT : Thunk Expr}
    (hOpsE : opsE.get = perOps E) (hpT : pExprT.get.stripThunks = compileRawMor true p) :
    (compileProofImIntroStep diag (obKind E) opsE pExprT).stripThunks = compileRawProof diag (.imIntro E B p) := by
  dsimp only [compileProofImIntroStep, compileRawProof]
  rw [obKind_isDiscrete E]
  cases diag || isDiscrete E
  · rw [if_bool_false, if_bool_false, hOpsE]
    dsimp only [Expr.stripThunks]
    rw [perOps_dom_stripThunks, thunk_fn_eq, hpT]
  · rw [if_bool_true, if_bool_true]
    dsimp only [Expr.stripThunks]
    rw [thunk_fn_eq, hpT]

def compileProofImElimStep (ψExprF hExprT : Thunk Expr) : Expr :=
  let bBwd := .app (.fst (.app (.thunk ψExprF) (.snd (.var 1))))
    (.app (.snd (.app (.thunk hExprT) (.fst (.var 1)))) (.var 0))
  .clam (.letE (.app (.snd (.thd4 (.var 0))) .unit)
    (.pair (.lam .unit) (.lam bBwd)))

theorem compileProofImElimStep_eq (diag : Bool) (E B : RawOb) (p ψ : RawMor) (h : RawProof)
    {ψExprF hExprT : Thunk Expr}
    (hψF : ψExprF.get.stripThunks = compileRawMor false ψ)
    (hhT : hExprT.get.stripThunks = compileRawProof true h) :
    (compileProofImElimStep ψExprF hExprT).stripThunks = compileRawProof diag (.imElim E B p ψ h) := by
  dsimp only [compileProofImElimStep, compileRawProof, Expr.stripThunks, Expr.thd4]
  rw [thunk_fn_eq, thunk_fn_eq, hψF, hhT]

def compileProofImElimParamStep (opsP opsE : Thunk PerOps)
    (pExprT ρExprF hExprT : Thunk Expr) : Expr :=
  let esIntro := lazyOmegaOf (.clam (.pair (.lam .unit) (.lam (.pair (.var 1) (.app (.thunk pExprT) (.var 1))))))
  let ezDom := .tuple4 (.var 3) (.var 1) .unit .unit
  let ezTr := .tuple4 (.var 3)
    (.tuple4 (.snd (.var 2)) .unit (.var 0) (.thd4 (.snd4 (.var 5)))) .unit (.thd4 (.var 5))
  let bBwd :=
    .letE (.app opsP.get.dom (.fst4 (.var 1)))
    (.letE (.app (.snd (.thd4 (.snd4 (.var 2)))) .unit)
    (.letE (.app opsE.get.dom (.fst (.var 0)))
    (.letE (.app esIntro (.var 0))
      (.app (.fst (.app (.thunk ρExprF) ezTr))
        (.app (.snd (.app (.thunk hExprT) ezDom)) (.var 4))))))
  .clam (.pair (.lam .unit) (.lam bBwd))

theorem compileProofImElimParamStep_eq (diag : Bool) (P E B : RawOb) (p ρ : RawMor) (h : RawProof)
    {opsP opsE : Thunk PerOps} {pExprT ρExprF hExprT : Thunk Expr}
    (hOpsP : opsP.get = perOps P) (hOpsE : opsE.get = perOps E)
    (hpT : pExprT.get.stripThunks = compileRawMor true p)
    (hρF : ρExprF.get.stripThunks = compileRawMor false ρ)
    (hhT : hExprT.get.stripThunks = compileRawProof true h) :
    (compileProofImElimParamStep opsP opsE pExprT ρExprF hExprT).stripThunks =
      compileRawProof diag (.imElimParam P E B p ρ h) := by
  dsimp only [compileProofImElimParamStep, compileRawProof, wrapFibWitness, lazyOmegaOf,
    Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4, Expr.thd4]
  rw [hOpsP, hOpsE, perOps_dom_stripThunks, perOps_dom_stripThunks,
      thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, hpT, hρF, hhT]

def compileProofImDescParamBetaStep (diag : Bool) (kZ : ObKind)
    (opsP opsE opsB opsZ : Thunk PerOps)
    (pExprT pExprF fExprT fExprF hRespExprT hRespExprF : Thunk Expr) : Expr :=
  match kZ with
  | .top => .clam .unit
  | .nat => .thunk (if diag then fExprT else fExprF)
  | .omega =>
    if diag then
      let hBetaT : Expr :=
        .letE (.app opsE.get.dom (.snd4 (.var 1)))
        (.letE (.app (.thunk pExprT) (.var 0))
          (.app (.thunk hRespExprT)
            (.tuple4 (.fst4 (.var 3))
              (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
              .unit .unit)))
      .clam (.pair (.lam (.app (.fst hBetaT) (.var 0))) (.lam (.app (.snd hBetaT) (.var 0))))
    else
      let ob := opsB.get
      let oe := opsE.get
      let hBetaF : Expr :=
        .letE (.app oe.dom (.snd4 (.var 1)))
        (.letE (.app2 ob.trans (.app (.thunk pExprT) (.var 0)) (.app (.thunk pExprF) (.snd4 (.var 2))))
          (.app (.thunk hRespExprF)
            (.tuple4 (.fst4 (.var 3))
              (.tuple4 (.var 1) (.app oe.cod (.snd4 (.var 3))) (.var 0) (.var 0))
              .unit .unit)))
      .clam (.pair (.lam (.app (.fst hBetaF) (.var 0))) (.lam (.app (.snd hBetaF) (.var 0))))
  | .fib | .exp =>
    let oz := opsZ.get
    let oe := opsE.get
    if diag then
      let hBetaT : Expr :=
        .letE (.app oe.dom (.snd4 (.var 1)))
        (.letE (.app (.thunk pExprT) (.var 0))
          (.app (.thunk hRespExprT)
            (.tuple4 (.fst4 (.var 3))
              (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
              .unit .unit)))
      .clam (.app (.app (.app oz.lazyEq
        (.app (.thunk fExprT) (.tuple4 (.fst4 (.var 0)) (.app oe.dom (.snd4 (.var 0))) .unit .unit)))
        (.app (.thunk fExprT) (.var 0)))
        (.lam hBetaT))
    else
      let op := opsP.get
      let ob := opsB.get
      let hBetaF : Expr :=
        .letE (.app oe.dom (.snd4 (.var 1)))
        (.letE (.app2 ob.trans (.app (.thunk pExprT) (.var 0)) (.app (.thunk pExprF) (.snd4 (.var 2))))
          (.app (.thunk hRespExprF)
            (.tuple4 (.fst4 (.var 3))
              (.tuple4 (.var 1) (.app oe.cod (.snd4 (.var 3))) (.var 0) (.var 0))
              .unit .unit)))
      .clam (.app (.app (.app oz.lazyEq
        (.app (.thunk fExprT) (.tuple4 (.app op.dom (.fst4 (.var 0))) (.app oe.dom (.snd4 (.var 0))) .unit .unit)))
        (.app (.thunk fExprT) (.tuple4 (.app op.cod (.fst4 (.var 0))) (.app oe.cod (.snd4 (.var 0))) .unit .unit)))
        (.lam hBetaF))

theorem compileProofImDescParamBetaStep_eq (diag : Bool) (P E B Z : RawOb) (p f : RawMor) (hResp : RawProof)
    {opsP opsE opsB opsZ : Thunk PerOps}
    {pExprT pExprF fExprT fExprF hRespExprT hRespExprF : Thunk Expr}
    (hOpsP : opsP.get = perOps P) (hOpsE : opsE.get = perOps E)
    (hOpsB : opsB.get = perOps B) (hOpsZ : opsZ.get = perOps Z)
    (hpT : pExprT.get.stripThunks = compileRawMor true p)
    (hpF : pExprF.get.stripThunks = compileRawMor false p)
    (hfT : fExprT.get.stripThunks = compileRawMor true f)
    (hfF : fExprF.get.stripThunks = compileRawMor false f)
    (hhT : hRespExprT.get.stripThunks = compileRawProof true hResp)
    (hhF : hRespExprF.get.stripThunks = compileRawProof false hResp) :
    (compileProofImDescParamBetaStep diag (obKind Z) opsP opsE opsB opsZ
      pExprT pExprF fExprT fExprF hRespExprT hRespExprF).stripThunks =
      compileRawProof diag (.imDescParamBeta P E B Z p f hResp) := by
  have hF := if_compileMor diag fExprT fExprF hfT hfF
  dsimp only [compileProofImDescParamBetaStep, compileRawProof]
  cases Z with
  | top => rfl
  | nat =>
    rw [obKind_nat]
    dsimp only [Expr.stripThunks]
    exact hF
  | omega =>
    rw [obKind_omega]
    dsimp only
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsB, hOpsE]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.snd4]
      rw [perOps_dom_stripThunks, perOps_cod_stripThunks, perOps_trans_stripThunks,
        thunk_fn_eq, hpT, thunk_fn_eq, hpF, thunk_fn_eq, hhF]
    · rw [if_bool_true, if_bool_true, hOpsE]
      dsimp only [Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4]
      rw [perOps_dom_stripThunks, thunk_fn_eq, hpT, thunk_fn_eq, hhT]
  | fib _ _ _ _ _ | exp _ _ =>
    first | rw [obKind_fib] | rw [obKind_exp]
    dsimp only
    cases diag
    · rw [if_bool_false, if_bool_false, hOpsZ, hOpsE, hOpsP, hOpsB]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.tuple4, Expr.fst4, Expr.snd4]
      rw [perOps_lazyEq_stripThunks, perOps_dom_stripThunks P, perOps_dom_stripThunks E,
        perOps_cod_stripThunks P, perOps_cod_stripThunks E, perOps_trans_stripThunks,
        thunk_fn_eq, hfT, thunk_fn_eq, hpT, thunk_fn_eq, hpF,
        thunk_fn_eq, hhF]
    · rw [if_bool_true, if_bool_true, hOpsZ, hOpsE]
      dsimp only [Expr.stripThunks, Expr.tuple4, Expr.fst4, Expr.snd4]
      rw [perOps_lazyEq_stripThunks, perOps_dom_stripThunks E,
        thunk_fn_eq, hfT, thunk_fn_eq, hpT, thunk_fn_eq, hhT]

def compileProofDiagElimStep (diag : Bool) (kΓ kX : ObKind)
    (opsΓ opsX : Thunk PerOps)
    (tExprT tExprF uExprT uExprF hExprT : Thunk Expr) : Expr :=
  let d := diag || kΓ.isDiscrete
  match kX with
  | .top => .clam .unit
  | .nat => .thunk (if d then tExprT else tExprF)
  | .omega | .fib | .exp =>
    let ox := opsX.get
    let og := opsΓ.get
    if d then
      .clam
        (.app (.app (.app ox.lazyEq
          (.app (.thunk tExprT) (.var 0)))
          (.app (.thunk uExprT) (.var 0)))
          (.lam
            (.letE (.snd (.app (.snd (.app (.thunk hExprT) (.var 1))) .unit))
              (.app2 ox.trans (.app ox.sym (.fst4 (.var 0))) (.snd4 (.var 0))))))
    else
      .clam
        (.letE (.app og.dom (.var 0))
          (.app (.app (.app ox.lazyEq
            (.app (.thunk tExprT) (.var 0)))
            (.app (.thunk uExprT) (.app og.cod (.var 1))))
            (.lam
              (.letE (.snd (.app (.snd (.app (.thunk hExprT) (.var 1))) .unit))
                (.app2 ox.trans
                  (.app2 ox.trans (.app ox.sym (.fst4 (.var 0))) (.snd4 (.var 0)))
                  (.app (.thunk uExprF) (.var 3)))))))

theorem compileProofDiagElimStep_eq (diag : Bool) (Γ X : RawOb) (mono : RawProof) (t u : RawMor) (h : RawProof)
    {opsΓ opsX : Thunk PerOps} {tExprT tExprF uExprT uExprF hExprT : Thunk Expr}
    (hOpsΓ : opsΓ.get = perOps Γ) (hOpsX : opsX.get = perOps X)
    (htT : tExprT.get.stripThunks = compileRawMor true t)
    (htF : tExprF.get.stripThunks = compileRawMor false t)
    (huT : uExprT.get.stripThunks = compileRawMor true u)
    (huF : uExprF.get.stripThunks = compileRawMor false u)
    (hhT : hExprT.get.stripThunks = compileRawProof true h) :
    (compileProofDiagElimStep diag (obKind Γ) (obKind X) opsΓ opsX tExprT tExprF uExprT uExprF hExprT).stripThunks =
      compileRawProof diag (.diagElim Γ X mono t u h) := by
  have hT := if_compileMor (diag || isDiscrete Γ) tExprT tExprF htT htF
  dsimp only [compileProofDiagElimStep, compileRawProof]
  rw [obKind_isDiscrete Γ]
  cases X with
  | top => rfl
  | nat =>
    rw [obKind_nat]; dsimp only [Expr.stripThunks]
    exact hT
  | omega | fib _ _ _ _ _ | exp _ _ =>
    first | rw [obKind_omega] | rw [obKind_fib] | rw [obKind_exp]
    dsimp only
    cases (diag || isDiscrete Γ)
    · rw [if_bool_false, if_bool_false]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.fst4, Expr.snd4]
      rw [hOpsΓ, hOpsX, perOps_dom_stripThunks, perOps_cod_stripThunks,
        perOps_lazyEq_stripThunks, perOps_trans_stripThunks, perOps_sym_stripThunks,
        thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, htT, huT, hhT, huF]
    · rw [if_bool_true, if_bool_true]
      dsimp only [Expr.stripThunks, Expr.app2, Expr.fst4, Expr.snd4]
      rw [hOpsX, perOps_lazyEq_stripThunks, perOps_trans_stripThunks, perOps_sym_stripThunks,
        thunk_fn_eq, thunk_fn_eq, thunk_fn_eq, htT, huT, hhT]

def compileProofAcNatStep (kE : ObKind) (opsΓ : Thunk PerOps) (pShape : Thunk MorShape)
    (pExprT hSurjExprT : Thunk Expr) : Expr :=
  let compBodyLhs := compExprLShape pShape pExprT (Thunk.pure (acNatEvalExprKind kE))
  let mkSelfLhs := .clam (.lam (.app compBodyLhs (.tuple4 (.var 1) (.var 0) .unit .unit)))
  let mkSelfRhs := .clam (.lam (.app (.clam (.var 0)) (.tuple4 (.var 1) (.var 0) .unit .unit)))
  let ch := Expr.thunk hSurjExprT
  let vfS := Expr.lam (.fst (.app (.snd (.app ch
    (.tuple4 (.var 2) (.var 0) .unit .unit))) .unit))
  let efSec := Expr.lam (.snd (.app (.snd (.app ch
    (.tuple4 (.var 4) (.var 0) .unit .unit))) .unit))
  let esSec := Expr.tuple3 (.app mkSelfLhs (.var 0)) (.app mkSelfRhs (.var 3)) efSec
  let bwdBody := Expr.letE vfS
    (.letE (.tuple3 (.var 0) (.var 0) (.var 0))
      (.letE esSec (.pair (.tuple4 (.var 1) (.var 4) (.var 0) (.var 0)) (.var 4))))
  .clam (.letE (.app opsΓ.get.dom (.var 0)) (.pair (.lam .unit) (.lam bwdBody)))

theorem compileProofAcNatStep_eq (diag : Bool) (E Γ : RawOb) (p : RawMor) (hSurj : RawProof)
    {opsΓ : Thunk PerOps} {pShape : Thunk MorShape} {pExprT hSurjExprT : Thunk Expr}
    (hOpsΓ : opsΓ.get = perOps Γ) (hpS : pShape.get = morShape p)
    (hpT : pExprT.get.stripThunks = compileRawMor true p)
    (hhS : hSurjExprT.get.stripThunks = compileRawProof true hSurj) :
    (compileProofAcNatStep (obKind E) opsΓ pShape pExprT hSurjExprT).stripThunks =
      compileRawProof diag (.acNat E Γ p hSurj) := by
  have hEval : (Thunk.pure (acNatEvalExprKind (obKind E)) : Thunk Expr).get.stripThunks = acNatEvalExpr E :=
    acNatEvalExprKind_eq E
  have hL : (compExprLShape pShape pExprT (Thunk.pure (acNatEvalExprKind (obKind E)))).stripThunks =
      compExpr p (.eval .nat E) (compileRawMor true p) (acNatEvalExpr E) :=
    compExprLShape_eq hpS hpT hEval
  dsimp only [compileProofAcNatStep, compileRawProof, Expr.stripThunks, Expr.tuple3, Expr.tuple4]
  rw [hOpsΓ, perOps_dom_stripThunks, hL, thunk_fn_eq, hhS]

end Protop.VM
