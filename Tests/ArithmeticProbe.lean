import Protop.Analysis.Rat
import Protop.VM.Compile

set_option relaxedAutoImplicit false

open Protop Protop.Analysis Protop.VM

-- Independent checks of signs, zero cancellation, and noncanonical quotient representatives.
def main : IO Unit := do
  let m3 : Ob.top ⟶ ℤₜ := intPair (natNumT 100) (natNumT 103)
  let p7 : Ob.top ⟶ ℤₜ := intPair (natNumT 100) (natNumT 93)
  let half : Ob.top ⟶ ℚₜ := ratPair (intNumT 1) (natNumT 1)
  let negTwoFourths : Ob.top ⟶ ℚₜ := ratPair (intPair (natNumT 5) (natNumT 7)) (natNumT 3)
  let cancelled := ratAddT half negTwoFourths
  let negThreeHalves : Ob.top ⟶ ℚₜ := ratPair m3 (natNumT 1)
  let invNegative := ratInvTotalT negThreeHalves
  let cases : List (String × (Ob.top ⟶ Ob.nat) × Nat) :=
    [ ("noncanonical integer -3 + 7, positive part", intPosGapT (intAddT m3 p7), 4)
    , ("noncanonical integer -3 + 7, negative part", intNegGapT (intAddT m3 p7), 0)
    , ("noncanonical integer -3 * 7, negative part", intNegGapT (intMulT m3 p7), 21)
    , ("1/2 - 2/4, positive sign", ratPosBit ∘ cancelled, 0)
    , ("1/2 - 2/4, negative sign", ratPosBit ∘ ratNegT cancelled, 0)
    , ("inverse of -3/2 remains negative", ratPosBit ∘ invNegative, 0)
    , ("inverse of -3/2 has positive negation", ratPosBit ∘ ratNegT invNegative, 1)
    , ("9 * abs(inverse(-3/2))", ratFloorNatT (ratMulT (ratOfNat (natNumT 9)) (ratAbsT invNegative)), 6)
    , ("totalized inverse of zero", ratFloorNatT (ratAbsT (ratInvTotalT ratZeroT)), 0)
    , ("natural floor of -3/2 truncates to zero", ratFloorNatT negThreeHalves, 0)
    ]
  let mut failed := false
  for (label, point, expected) in cases do
    match evalNatWithSteps 4000000 point with
    | .ok (actual, steps) =>
      let ok := actual == expected
      IO.println s!"{if ok then "PASS" else "FAIL"}: {label}: {actual}, expected {expected}, {steps} steps"
      if !ok then failed := true
    | .error err =>
      IO.println s!"ERROR: {label}: {err}"
      failed := true
  if failed then IO.Process.exit 1
