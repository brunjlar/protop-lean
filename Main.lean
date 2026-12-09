import Protop

open Protop
open Protop.VM
open Protop.Examples
open Protop.Internal.Examples
open Protop.Analysis.Examples

def runCase (label : String) (pt : Ob.top ⟶ Ob.nat) (expected : Nat) : IO Bool := do
  match evalNatWithSteps defaultFuel pt with
  | .ok (actual, steps) =>
    if actual == expected then
      IO.println s!"[PASS] {label} = {actual} ({steps} CEK steps)"
      return true
    else
      IO.eprintln s!"[FAIL] {label}: expected {expected}, got {actual} ({steps} CEK steps)"
      return false
  | .error err =>
    IO.eprintln s!"[FAIL] {label}: VM error ({err})"
    return false

def main : IO Unit := do
  IO.println s!"Protop (Lean 4) v{Protop.version} — Free Elementary Topos Realizer VM"
  let checks : List (String × (Ob.top ⟶ Ob.nat) × Nat) :=
    [ ("add 0 0", addPt 0 0, 0)
    , ("add 17 25", addPt 17 25, 42)
    , ("mul 6 7", mulPt 6 7, 42)
    , ("pred 1 via ω", predViaOmega 0, 0)
    , ("pred 42 via ω", predViaOmega 41, 41)
    , ("pred 42 via Χ-uniqueness + ω (bwd)", predViaChiAndOmega 41, 41)
    , ("pred 42 via Χ-uniqueness + ω (fwd)", predViaChiRev 41, 41)
    , ("predDSL 1 (mb_sub + the)", predDSLPt 0, 0)
    , ("predDSL 42 (mb_sub + the)", predDSLPt 41, 41)
    , ("bcond 42 7 true", boolTruePt, 42)
    , ("bcond 42 7 false", boolFalsePt, 7)
    , ("copair (+10) (*2) (inl 5)", sumLeftPt 5, 15)
    , ("copair (+10) (*2) (inr 21)", sumRightPt 21, 42)
    , ("quotLift pred (proj 0)", quotPredPt 0, 0)
    , ("quotLift pred (proj 1)", quotPredPt 1, 0)
    , ("quotLift pred (proj 42)", quotPredPt 42, 41)
    , ("coeqLift pred (proj 0)", predCoeqPt 0, 0)
    , ("coeqLift pred (proj 1)", predCoeqPt 1, 0)
    , ("coeqLift pred (proj 42)", predCoeqPt 42, 41)
    , ("pushoutLift id pred (inl 42)", wedgeLeftPt 42, 42)
    , ("pushoutLift id pred (inr 42)", wedgeRightPt 42, 41)
    , ("42 / 5 (pure)", exDiv42By5, 8)
    , ("42 % 5 (pure)", exMod42By5, 2)
    , ("isqrt 20000 (pure)", exIsqrt20000, 141)
    , ("floor (10 * √2_C) (pure)", exFloor10Sqrt2C, 14)
    , ("floor (100 * √2_C) (pure)", exFloor100Sqrt2C, 141)
    , ("floor (1000 * √2_C) (pure)", exFloor1000Sqrt2C, 1414)
    , ("round (√2_C * √2_C) (pure)", exRoundSqrt2CSq, 2)
    , ("round (10 * √2_C) (pure)", exRound10Sqrt2C, 14)
    , ("round (√2_D * √2_D) via AC_ℕ", exRoundSqrt2DSq, 2)
    , ("round (10 * √2_D) via AC_ℕ", exRound10Sqrt2D, 14)
    ]
  let mut allOk := true
  for (label, pt, expected) in checks do
    let ok ← runCase label pt expected
    if !ok then
      allOk := false
  if !allOk then
    IO.Process.exit 1
