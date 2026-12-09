import Protop.Internal.DSL
import Protop.VM.Compile

set_option relaxedAutoImplicit false

open Protop Protop.Internal Protop.Internal.DSL

-- ============================================================
-- 1. Positive DSL Tests
-- ============================================================

-- Predicate-valued comprehension elaborates cleanly to Ob.omega ^ₜ Ob.nat.
def predicateComprehension : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) :=
  mb[ ⊢ { x : Ob.nat | x = x } ]

-- Predicate-valued comprehension subobject elaborates to a Comp object.
def predicateSubobject : Ob :=
  mb_sub{ x : Ob.nat | x = x }

-- General lambda remains unrestricted in codomain.
def lambdaIdentity : Ob.top ⟶ (Ob.nat ^ₜ Ob.nat) :=
  mb[ ⊢ fun x : Ob.nat => x ]

-- Nested quantifier/binder shadowing inside the body remains valid.
def nestedShadowing : Ob.nat ⟶ Ob.omega :=
  mb[ x : Ob.nat ⊢ ∀ x : Ob.nat, x = x ]

-- Alpha-equivalence checks for comprehension, universal, and existential binders.
example : (mb[ x : Ob.nat ⊢ { x : Ob.nat | x = 0 } ]).raw =
    (mb[ x : Ob.nat ⊢ { y : Ob.nat | y = 0 } ]).raw := rfl

example : (mb[ x : Ob.nat ⊢ ∀ x : Ob.nat, x = 0 ]).raw =
    (mb[ x : Ob.nat ⊢ ∀ y : Ob.nat, y = 0 ]).raw := rfl

example : (mb[ x : Ob.nat ⊢ ∃ x : Ob.nat, x = 0 ]).raw =
    (mb[ x : Ob.nat ⊢ ∃ y : Ob.nat, y = 0 ]).raw := rfl

-- Non-reflexive shadowing probes distinguish inner binder vs retained outer binder.
def innerWins : Ob.nat ⟶ Ob.nat :=
  mb[ x : Ob.nat ⊢ (fun x : Ob.nat => x) @ 9 ]

def outerRetained : Ob.nat ⟶ Ob.nat :=
  mb[ x : Ob.nat ⊢ (fun y : Ob.nat => x) @ 9 ]

namespace CallShadowing

def f : Ob.nat ⟶ Ob.nat := Mor.suc

def zeroFunction : Ob.top ⟶ (Ob.nat ^ₜ Ob.nat) :=
  Mor.curry (Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))

-- Internal exponential application refers to the bound variable `f`.
def explicitApplication : (Ob.nat ^ₜ Ob.nat) ⟶ Ob.nat :=
  mb[ f : Ob.nat ^ₜ Ob.nat ⊢ f @ 0 ]

-- Explicit escape `$(f)(...)` refers to the ambient Lean morphism `f`.
def explicitAmbientCall : (Ob.nat ^ₜ Ob.nat) ⟶ Ob.nat :=
  mb[ f : Ob.nat ^ₜ Ob.nat ⊢ $(f)(0) ]

example : explicitAmbientCall.raw =
    (f ∘ (Mor.numeral 0 ∘ Mor.bang (Ob.nat ^ₜ Ob.nat))).raw := rfl

-- When `f` is NOT bound in the Protop context, `f(0)` resolves to the ambient morphism.
def unshadowedAmbientCall : Ob.top ⟶ Ob.nat :=
  mb[ ⊢ f(0) ]

example : unshadowedAmbientCall.raw =
    (f ∘ Mor.numeral 0).raw := rfl

-- Nested bound exponential function vs explicit ambient escape inside inner binder.
def innerFunction : Ob.top ⟶ Ob.nat :=
  mb[ ⊢ (fun f : Ob.nat ^ₜ Ob.nat => f @ 0) @ $(zeroFunction) ]

def escapedAmbient : Ob.top ⟶ Ob.nat :=
  mb[ ⊢ (fun f : Ob.nat ^ₜ Ob.nat => $(f)(0)) @ $(zeroFunction) ]

#eval (do
  let check (label : String) (pt : Ob.top ⟶ Ob.nat) (expected : Nat) : IO Unit := do
    match Protop.VM.evalNat 10000 pt with
    | .ok n =>
      if n != expected then
        throw (IO.userError s!"DSL test `{label}` mismatch: got {n}, expected {expected}")
    | .error err =>
      throw (IO.userError s!"DSL test `{label}` failed: {err}")
  check "explicitApplication" (explicitApplication ∘ zeroFunction) 0
  check "explicitAmbientCall" (explicitAmbientCall ∘ zeroFunction) 1
  check "unshadowedAmbientCall" unshadowedAmbientCall 1
  check "innerWins" (innerWins ∘ Mor.numeral 7) 9
  check "outerRetained" (outerRetained ∘ Mor.numeral 7) 7
  check "innerFunction" innerFunction 0
  check "escapedAmbient" escapedAmbient 1
  : IO Unit)

end CallShadowing

-- ============================================================
-- 2. Negative Validation Tests (F4 & F5 regressions)
-- ============================================================

/-- error: set comprehension body must be a predicate (codomain `Protop.Ob.omega`), got codomain Ob.nat; use `fun x : ... => ...` for general functions -/
#guard_msgs in
def badComprehension : Ob.top ⟶ (Ob.nat ^ₜ Ob.nat) :=
  mb[ ⊢ { x : Ob.nat | x } ]

/-- error: comprehension subobject body must be a predicate (codomain `Protop.Ob.omega`), got codomain Ob.nat -/
#guard_msgs in
def badSubobject : Ob :=
  mb_sub{ x : Ob.nat | x }

/-- error: duplicate binder name `x` in Protop `mb[...]` context -/
#guard_msgs in
def badDuplicateBinder : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  mb[ x : Ob.nat, x : Ob.nat ⊢ x ]

section NegativeCallShadowing

def g : Ob.nat ⟶ Ob.nat := Mor.suc

/-- error: identifier `g` is bound in the Protop context and cannot be called with external morphism syntax `g(...)`; use `g @ ...` for internal exponential application or `$(g)(...)` to refer to an ambient Lean morphism -/
#guard_msgs in
def badShadowedCall : (Ob.nat ^ₜ Ob.nat) ⟶ Ob.nat :=
  mb[ g : Ob.nat ^ₜ Ob.nat ⊢ g(0) ]

/-- error: identifier `g` is bound in the Protop context and cannot be called with external morphism syntax `g(...)`; use `g @ ...` for internal exponential application or `$(g)(...)` to refer to an ambient Lean morphism -/
#guard_msgs in
def badShadowedZeroArgCall : Ob.nat ⟶ Ob.nat :=
  mb[ g : Ob.nat ⊢ g() ]

end NegativeCallShadowing

section NestedCallShadowing

private def f : Ob.nat ⟶ Ob.nat := Mor.suc

/-- error: identifier `f` is bound in the Protop context and cannot be called with external morphism syntax `f(...)`; use `f @ ...` for internal exponential application or `$(f)(...)` to refer to an ambient Lean morphism -/
#guard_msgs in
def rejectNestedExternalCall :=
  mb[ ⊢ fun f : Ob.nat ^ₜ Ob.nat => f(0) ]

end NestedCallShadowing
