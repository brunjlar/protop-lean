import Protop.Pure.Core

set_option relaxedAutoImplicit false

namespace Protop.Canonicity

open Protop

-- ============================================================
-- Section 1: Zero-Axiom Certified Equality & Purity Helpers
-- ============================================================

private theorem bool_and_true : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

private theorem b3 {a₁ a₂ a₃ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) :
    ((a₁ && a₂) && a₃) = true :=
  bool_and_true (bool_and_true h₁ h₂) h₃

private theorem b4 {a₁ a₂ a₃ a₄ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) (h₄ : a₄ = true) :
    (((a₁ && a₂) && a₃) && a₄) = true :=
  bool_and_true (b3 h₁ h₂ h₃) h₄

private theorem b5 {a₁ a₂ a₃ a₄ a₅ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) (h₄ : a₄ = true) (h₅ : a₅ = true) :
    ((((a₁ && a₂) && a₃) && a₄) && a₅) = true :=
  bool_and_true (b4 h₁ h₂ h₃ h₄) h₅

private theorem b6 {a₁ a₂ a₃ a₄ a₅ a₆ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true)
    (h₄ : a₄ = true) (h₅ : a₅ = true) (h₆ : a₆ = true) :
    (((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) = true :=
  bool_and_true (b5 h₁ h₂ h₃ h₄ h₅) h₆

private theorem b7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) (h₄ : a₄ = true)
    (h₅ : a₅ = true) (h₆ : a₆ = true) (h₇ : a₇ = true) :
    ((((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) && a₇) = true :=
  bool_and_true (b6 h₁ h₂ h₃ h₄ h₅ h₆) h₇

private theorem b9 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true)
    (h₄ : a₄ = true) (h₅ : a₅ = true) (h₆ : a₆ = true)
    (h₇ : a₇ = true) (h₈ : a₈ = true) (h₉ : a₉ = true) :
    ((((((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) && a₇) && a₈) && a₉) = true :=
  bool_and_true (bool_and_true (b7 h₁ h₂ h₃ h₄ h₅ h₆ h₇) h₈) h₉

private theorem b10 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true)
    (h₄ : a₄ = true) (h₅ : a₅ = true) (h₆ : a₆ = true)
    (h₇ : a₇ = true) (h₈ : a₈ = true) (h₉ : a₉ = true) (h₁₀ : a₁₀ = true) :
    (((((((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) && a₇) && a₈) && a₉) && a₁₀) = true :=
  bool_and_true (b9 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉) h₁₀

mutual
  theorem rawObEq_refl : (a : RawOb) → rawObEq a a = true
    | .top => rfl
    | .fib X Y S f g =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawMorEq_refl f) (rawMorEq_refl g)
    | .exp Y X => bool_and_true (rawObEq_refl Y) (rawObEq_refl X)
    | .nat => rfl
    | .omega => rfl

  theorem rawMorEq_refl : (f : RawMor) → rawMorEq f f = true
    | .id X => rawObEq_refl X
    | .comp X Y Z f g =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl Z) (rawMorEq_refl f) (rawMorEq_refl g)
    | .bang X => rawObEq_refl X
    | .pi1 X Y S f g =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawMorEq_refl f) (rawMorEq_refl g)
    | .pi2 X Y S f g =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawMorEq_refl f) (rawMorEq_refl g)
    | .fib X Y S Z f g u v p =>
      b9 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawObEq_refl Z)
        (rawMorEq_refl f) (rawMorEq_refl g) (rawMorEq_refl u) (rawMorEq_refl v) (rawProofEq_refl p)
    | .eval X Y => bool_and_true (rawObEq_refl X) (rawObEq_refl Y)
    | .curry X Y Z f => b4 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl Z) (rawMorEq_refl f)
    | .zero => rfl
    | .suc => rfl
    | .natRec X z s => b3 (rawObEq_refl X) (rawMorEq_refl z) (rawMorEq_refl s)
    | .true => rfl
    | .chi X Y f m => b4 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f) (rawProofEq_refl m)
    | .omega X Y f m => b4 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f) (rawProofEq_refl m)
    | .im E B p => b3 (rawObEq_refl E) (rawObEq_refl B) (rawMorEq_refl p)
    | .imDescParam P E B Z p f hResp =>
      b7 (rawObEq_refl P) (rawObEq_refl E) (rawObEq_refl B) (rawObEq_refl Z)
        (rawMorEq_refl p) (rawMorEq_refl f) (rawProofEq_refl hResp)

  theorem rawProofEq_refl : (p : RawProof) → rawProofEq p p = true
    | .refl X Y f => b3 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f)
    | .sym X Y f g p =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f) (rawMorEq_refl g) (rawProofEq_refl p)
    | .trans X Y f g h p q =>
      b7 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f) (rawMorEq_refl g)
        (rawMorEq_refl h) (rawProofEq_refl p) (rawProofEq_refl q)
    | .cong X Y Z f₁ f₂ g₁ g₂ p q =>
      b9 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl Z)
        (rawMorEq_refl f₁) (rawMorEq_refl f₂) (rawMorEq_refl g₁) (rawMorEq_refl g₂)
        (rawProofEq_refl p) (rawProofEq_refl q)
    | .ass X Y Z U f g h =>
      b7 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl Z) (rawObEq_refl U)
        (rawMorEq_refl f) (rawMorEq_refl g) (rawMorEq_refl h)
    | .leftId X Y f => b3 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f)
    | .rightId X Y f => b3 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f)
    | .term X f g => b3 (rawObEq_refl X) (rawMorEq_refl f) (rawMorEq_refl g)
    | .pi1Pi2 X Y S f g =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawMorEq_refl f) (rawMorEq_refl g)
    | .fib1 X Y S Z f g u v p =>
      b9 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawObEq_refl Z)
        (rawMorEq_refl f) (rawMorEq_refl g) (rawMorEq_refl u) (rawMorEq_refl v) (rawProofEq_refl p)
    | .fib2 X Y S Z f g u v p =>
      b9 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawObEq_refl Z)
        (rawMorEq_refl f) (rawMorEq_refl g) (rawMorEq_refl u) (rawMorEq_refl v) (rawProofEq_refl p)
    | .fibUnique X Y S Z f g a b p q =>
      b10 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl S) (rawObEq_refl Z)
        (rawMorEq_refl f) (rawMorEq_refl g) (rawMorEq_refl a) (rawMorEq_refl b)
        (rawProofEq_refl p) (rawProofEq_refl q)
    | .curryEval X Y Z f q =>
      b5 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl Z) (rawMorEq_refl f) (rawProofEq_refl q)
    | .curryUnique X Y Z f g q p =>
      b7 (rawObEq_refl X) (rawObEq_refl Y) (rawObEq_refl Z)
        (rawMorEq_refl f) (rawMorEq_refl g) (rawProofEq_refl q) (rawProofEq_refl p)
    | .recZ X z s => b3 (rawObEq_refl X) (rawMorEq_refl z) (rawMorEq_refl s)
    | .recS X z s => b3 (rawObEq_refl X) (rawMorEq_refl z) (rawMorEq_refl s)
    | .recUnique X z s f pz ps =>
      b6 (rawObEq_refl X) (rawMorEq_refl z) (rawMorEq_refl s) (rawMorEq_refl f)
        (rawProofEq_refl pz) (rawProofEq_refl ps)
    | .chiComm X Y f m => b4 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f) (rawProofEq_refl m)
    | .omegaFactor X Y f m => b4 (rawObEq_refl X) (rawObEq_refl Y) (rawMorEq_refl f) (rawProofEq_refl m)
    | .chiUnique Y f g u v p q =>
      b7 (rawObEq_refl Y) (rawMorEq_refl f) (rawMorEq_refl g)
        (rawMorEq_refl u) (rawMorEq_refl v) (rawProofEq_refl p) (rawProofEq_refl q)
    | .imIntro E B p => b3 (rawObEq_refl E) (rawObEq_refl B) (rawMorEq_refl p)
    | .imElim E B p ψ h =>
      b5 (rawObEq_refl E) (rawObEq_refl B) (rawMorEq_refl p) (rawMorEq_refl ψ) (rawProofEq_refl h)
    | .imElimParam P E B p ρ h =>
      b6 (rawObEq_refl P) (rawObEq_refl E) (rawObEq_refl B)
        (rawMorEq_refl p) (rawMorEq_refl ρ) (rawProofEq_refl h)
    | .imDescParamBeta P E B Z p f hResp =>
      b7 (rawObEq_refl P) (rawObEq_refl E) (rawObEq_refl B) (rawObEq_refl Z)
        (rawMorEq_refl p) (rawMorEq_refl f) (rawProofEq_refl hResp)
    | .diagElim Γ X m t u h =>
      b6 (rawObEq_refl Γ) (rawObEq_refl X) (rawProofEq_refl m)
        (rawMorEq_refl t) (rawMorEq_refl u) (rawProofEq_refl h)
    | .acNat E Γ p h =>
      b4 (rawObEq_refl E) (rawObEq_refl Γ) (rawMorEq_refl p) (rawProofEq_refl h)
end

private def eqObAux (a b : RawOb) : (v : Bool) → rawObEq a b = v → Option (PLift (a = b))
  | true, h => some ⟨rawObEq_eq h⟩
  | false, _ => none

private theorem eqObAux_true {a b : RawOb} {v : Bool} (hv : v = true) (h : rawObEq a b = v) :
    eqObAux a b v h = some ⟨rawObEq_eq (h.trans hv)⟩ := by
  subst hv; rfl

def eqOb? (a b : RawOb) : Option (PLift (a = b)) :=
  eqObAux a b (rawObEq a b) rfl

theorem eqOb?_self (a : RawOb) : eqOb? a a = some ⟨rfl⟩ :=
  eqObAux_true (rawObEq_refl a) rfl

private def eqMorAux (a b : RawMor) : (v : Bool) → rawMorEq a b = v → Option (PLift (a = b))
  | true, h => some ⟨rawMorEq_eq h⟩
  | false, _ => none

private theorem eqMorAux_true {a b : RawMor} {v : Bool} (hv : v = true) (h : rawMorEq a b = v) :
    eqMorAux a b v h = some ⟨rawMorEq_eq (h.trans hv)⟩ := by
  subst hv; rfl

def eqMor? (a b : RawMor) : Option (PLift (a = b)) :=
  eqMorAux a b (rawMorEq a b) rfl

theorem eqMor?_self (a : RawMor) : eqMor? a a = some ⟨rfl⟩ :=
  eqMorAux_true (rawMorEq_refl a) rfl

private def eqProofAux (a b : RawProof) : (v : Bool) → rawProofEq a b = v → Option (PLift (a = b))
  | true, h => some ⟨rawProofEq_eq h⟩
  | false, _ => none

private theorem eqProofAux_true {a b : RawProof} {v : Bool} (hv : v = true) (h : rawProofEq a b = v) :
    eqProofAux a b v h = some ⟨rawProofEq_eq (h.trans hv)⟩ := by
  subst hv; rfl

def eqProof? (a b : RawProof) : Option (PLift (a = b)) :=
  eqProofAux a b (rawProofEq a b) rfl

theorem eqProof?_self (a : RawProof) : eqProof? a a = some ⟨rfl⟩ :=
  eqProofAux_true (rawProofEq_refl a) rfl

private def checkPureAux (p : RawProof) : (v : Bool) → p.isPure = v → Option (PLift (p.isPure = true))
  | true, h => some ⟨h⟩
  | false, _ => none

private theorem checkPureAux_true {p : RawProof} {v : Bool} (hv : v = true) (h : p.isPure = v) :
    checkPureAux p v h = some ⟨h.trans hv⟩ := by
  subst hv; rfl

def checkPureProof (p : RawProof) : Option (PLift (p.isPure = true)) :=
  checkPureAux p p.isPure rfl

theorem checkPureProof_of_true {p : RawProof} (hPure : p.isPure = true) :
    checkPureProof p = some ⟨hPure⟩ :=
  checkPureAux_true hPure rfl

-- ============================================================
-- Section 2: Certified Typing Results & Transport Helpers
-- ============================================================

structure MorTyping (f : RawMor) where
  dom : RawOb
  cod : RawOb
  wf  : WfMor f dom cod

structure ProofTyping (p : RawProof) where
  dom : RawOb
  cod : RawOb
  lhs : RawMor
  rhs : RawMor
  wf  : WfProof p dom cod lhs rhs

private def castMor (f : RawMor) (domf codf : RawOb) (hf : WfMor f domf codf)
    (X Y : RawOb) : Option (PLift (WfMor f X Y)) :=
  match eqOb? domf X with
  | none => none
  | some ⟨hX⟩ =>
    match eqOb? codf Y with
    | none => none
    | some ⟨hY⟩ => some ⟨hX ▸ hY ▸ hf⟩

private theorem castMor_self {f : RawMor} {X Y : RawOb} (hf : WfMor f X Y) :
    castMor f X Y hf X Y = some ⟨hf⟩ := by
  unfold castMor
  rw [eqOb?_self X, eqOb?_self Y]

private def castProof (p : RawProof) (domp codp : RawOb) (lhsp rhsp : RawMor)
    (hp : WfProof p domp codp lhsp rhsp) (X Y : RawOb) (f g : RawMor) :
    Option (PLift (WfProof p X Y f g)) :=
  match eqOb? domp X with
  | none => none
  | some ⟨hX⟩ =>
    match eqOb? codp Y with
    | none => none
    | some ⟨hY⟩ =>
      match eqMor? lhsp f with
      | none => none
      | some ⟨hlhs⟩ =>
        match eqMor? rhsp g with
        | none => none
        | some ⟨hrhs⟩ => some ⟨hX ▸ hY ▸ hlhs ▸ hrhs ▸ hp⟩

private theorem castProof_self {p : RawProof} {X Y : RawOb} {f g : RawMor}
    (hp : WfProof p X Y f g) :
    castProof p X Y f g hp X Y f g = some ⟨hp⟩ := by
  unfold castProof
  rw [eqOb?_self X, eqOb?_self Y, eqMor?_self f, eqMor?_self g]

-- ============================================================
-- Section 3: Linear Structural Checker & Completeness
-- ============================================================

mutual
  def checkWfOb : (X : RawOb) → Option (PLift (WfOb X))
    | .top => some ⟨.top⟩
    | .fib X Y S f g =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ =>
        match checkWfOb Y with
        | none => none
        | some ⟨hY⟩ =>
          match checkWfOb S with
          | none => none
          | some ⟨hS⟩ =>
            match inferWfMor f with
            | none => none
            | some ⟨domf, codf, hf⟩ =>
              match castMor f domf codf hf X S with
              | none => none
              | some ⟨hf'⟩ =>
                match inferWfMor g with
                | none => none
                | some ⟨domg, codg, hg⟩ =>
                  match castMor g domg codg hg Y S with
                  | none => none
                  | some ⟨hg'⟩ => some ⟨.fib hX hY hS hf' hg'⟩
    | .exp Y X =>
      match checkWfOb Y with
      | none => none
      | some ⟨hY⟩ =>
        match checkWfOb X with
        | none => none
        | some ⟨hX⟩ => some ⟨.exp hY hX⟩
    | .nat => some ⟨.nat⟩
    | .omega => some ⟨.omega⟩

  def inferWfMor : (f : RawMor) → Option (MorTyping f)
    | .id X =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ => some ⟨X, X, .id hX⟩
    | .comp X Y Z f g =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf Y Z with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg X Y with
            | none => none
            | some ⟨hg'⟩ => some ⟨X, Z, .comp hf' hg'⟩
    | .bang X =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ => some ⟨X, .top, .bang hX⟩
    | .pi1 X Y S f g =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ => some ⟨.fib X Y S f g, X, .pi1 hf' hg'⟩
    | .pi2 X Y S f g =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ => some ⟨.fib X Y S f g, Y, .pi2 hf' hg'⟩
    | .fib X Y S Z f g u v p =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ =>
              match inferWfMor u with
              | none => none
              | some ⟨domu, codu, hu⟩ =>
                match castMor u domu codu hu Z X with
                | none => none
                | some ⟨hu'⟩ =>
                  match inferWfMor v with
                  | none => none
                  | some ⟨domv, codv, hv⟩ =>
                    match castMor v domv codv hv Z Y with
                    | none => none
                    | some ⟨hv'⟩ =>
                      match inferWfProof p with
                      | none => none
                      | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
                        match castProof p domp codp lhsp rhsp hp Z S (.comp Z X S f u) (.comp Z Y S g v) with
                        | none => none
                        | some ⟨hp'⟩ => some ⟨Z, .fib X Y S f g, .fib hf' hg' hu' hv' hp'⟩
    | .eval X Y =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ =>
        match checkWfOb Y with
        | none => none
        | some ⟨hY⟩ =>
          some ⟨.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X), Y, .eval hX hY⟩
    | .curry X Y Z f =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ =>
        match checkWfOb Y with
        | none => none
        | some ⟨hY⟩ =>
          match checkWfOb Z with
          | none => none
          | some ⟨hZ⟩ =>
            match inferWfMor f with
            | none => none
            | some ⟨domf, codf, hf⟩ =>
              match castMor f domf codf hf (.fib Z X .top (.bang Z) (.bang X)) Y with
              | none => none
              | some ⟨hf'⟩ => some ⟨Z, .exp Y X, .curry hX hY hZ hf'⟩
    | .zero => some ⟨.top, .nat, .zero⟩
    | .suc => some ⟨.nat, .nat, .suc⟩
    | .natRec X z s =>
      match inferWfMor z with
      | none => none
      | some ⟨domz, codz, hz⟩ =>
        match castMor z domz codz hz .top X with
        | none => none
        | some ⟨hz'⟩ =>
          match inferWfMor s with
          | none => none
          | some ⟨doms, cods, hs⟩ =>
            match castMor s doms cods hs X X with
            | none => none
            | some ⟨hs'⟩ => some ⟨.nat, X, .natRec hz' hs'⟩
    | .true => some ⟨.top, .omega, .true⟩
    | .chi X Y f mono =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfProof mono with
          | none => none
          | some ⟨domm, codm, lhsm, rhsm, hm⟩ =>
            match castProof mono domm codm lhsm rhsm hm (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) with
            | none => none
            | some ⟨hm'⟩ => some ⟨Y, .omega, .chi hf' hm'⟩
    | .omega X Y f mono =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfProof mono with
          | none => none
          | some ⟨domm, codm, lhsm, rhsm, hm⟩ =>
            match castProof mono domm codm lhsm rhsm hm (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) with
            | none => none
            | some ⟨hm'⟩ => some ⟨.fib Y .top .omega (.chi X Y f mono) .true, X, .omega hf' hm'⟩
    | .im E B p =>
      match inferWfMor p with
      | none => none
      | some ⟨domp, codp, hp⟩ =>
        match castMor p domp codp hp E B with
        | none => none
        | some ⟨hp'⟩ => some ⟨B, .omega, .im hp'⟩
    | .imDescParam P E B Z p f hResp =>
      match checkWfOb P with
      | none => none
      | some ⟨hP⟩ =>
        match checkWfOb Z with
        | none => none
        | some ⟨hZ⟩ =>
          match inferWfMor p with
          | none => none
          | some ⟨domp, codp, hp⟩ =>
            match castMor p domp codp hp E B with
            | none => none
            | some ⟨hp'⟩ =>
              match inferWfMor f with
              | none => none
              | some ⟨domf, codf, hf⟩ =>
                match castMor f domf codf hf (rawProd P E) Z with
                | none => none
                | some ⟨hf'⟩ =>
                  match inferWfProof hResp with
                  | none => none
                  | some ⟨domh, codh, lhsh, rhsh, hh⟩ =>
                    match castProof hResp domh codh lhsh rhsh hh (rawProd P (.fib E E B p p)) Z
                        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
                          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
                        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
                          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))) with
                    | none => none
                    | some ⟨hh'⟩ => some ⟨rawProd P (rawImComp E B p), Z, .imDescParam hP hZ hp' hf' hh'⟩

  def inferWfProof : (p : RawProof) → Option (ProofTyping p)
    | .refl X Y f =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ => some ⟨X, Y, f, f, .refl hf'⟩
    | .sym X Y f g p =>
      match inferWfProof p with
      | none => none
      | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
        match castProof p domp codp lhsp rhsp hp X Y f g with
        | none => none
        | some ⟨hp'⟩ => some ⟨X, Y, g, f, .sym hp'⟩
    | .trans X Y f g h p q =>
      match inferWfProof p with
      | none => none
      | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
        match castProof p domp codp lhsp rhsp hp X Y f g with
        | none => none
        | some ⟨hp'⟩ =>
          match inferWfProof q with
          | none => none
          | some ⟨domq, codq, lhsq, rhsq, hq⟩ =>
            match castProof q domq codq lhsq rhsq hq X Y g h with
            | none => none
            | some ⟨hq'⟩ => some ⟨X, Y, f, h, .trans hp' hq'⟩
    | .cong X Y Z f₁ f₂ g₁ g₂ p q =>
      match inferWfProof p with
      | none => none
      | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
        match castProof p domp codp lhsp rhsp hp Y Z f₁ f₂ with
        | none => none
        | some ⟨hp'⟩ =>
          match inferWfProof q with
          | none => none
          | some ⟨domq, codq, lhsq, rhsq, hq⟩ =>
            match castProof q domq codq lhsq rhsq hq X Y g₁ g₂ with
            | none => none
            | some ⟨hq'⟩ =>
              some ⟨X, Z, .comp X Y Z f₁ g₁, .comp X Y Z f₂ g₂, .cong hp' hq'⟩
    | .ass X Y Z U f g h =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf Z U with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y Z with
            | none => none
            | some ⟨hg'⟩ =>
              match inferWfMor h with
              | none => none
              | some ⟨domh, codh, hh⟩ =>
                match castMor h domh codh hh X Y with
                | none => none
                | some ⟨hh'⟩ =>
                  some ⟨X, U, .comp X Y U (.comp Y Z U f g) h,
                    .comp X Z U f (.comp X Y Z g h), .ass hf' hg' hh'⟩
    | .leftId X Y f =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ => some ⟨X, Y, .comp X Y Y (.id Y) f, f, .leftId hf'⟩
    | .rightId X Y f =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ => some ⟨X, Y, .comp X X Y f (.id X), f, .rightId hf'⟩
    | .term X f g =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X .top with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg X .top with
            | none => none
            | some ⟨hg'⟩ => some ⟨X, .top, f, g, .term hf' hg'⟩
    | .pi1Pi2 X Y S f g =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ =>
              some ⟨.fib X Y S f g, S,
                .comp (.fib X Y S f g) X S f (.pi1 X Y S f g),
                .comp (.fib X Y S f g) Y S g (.pi2 X Y S f g),
                .pi1Pi2 hf' hg'⟩
    | .fib1 X Y S Z f g u v p =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ =>
              match inferWfMor u with
              | none => none
              | some ⟨domu, codu, hu⟩ =>
                match castMor u domu codu hu Z X with
                | none => none
                | some ⟨hu'⟩ =>
                  match inferWfMor v with
                  | none => none
                  | some ⟨domv, codv, hv⟩ =>
                    match castMor v domv codv hv Z Y with
                    | none => none
                    | some ⟨hv'⟩ =>
                      match inferWfProof p with
                      | none => none
                      | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
                        match castProof p domp codp lhsp rhsp hp Z S (.comp Z X S f u) (.comp Z Y S g v) with
                        | none => none
                        | some ⟨hp'⟩ =>
                          some ⟨Z, X, .comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p),
                            u, .fib1 hf' hg' hu' hv' hp'⟩
    | .fib2 X Y S Z f g u v p =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ =>
              match inferWfMor u with
              | none => none
              | some ⟨domu, codu, hu⟩ =>
                match castMor u domu codu hu Z X with
                | none => none
                | some ⟨hu'⟩ =>
                  match inferWfMor v with
                  | none => none
                  | some ⟨domv, codv, hv⟩ =>
                    match castMor v domv codv hv Z Y with
                    | none => none
                    | some ⟨hv'⟩ =>
                      match inferWfProof p with
                      | none => none
                      | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
                        match castProof p domp codp lhsp rhsp hp Z S (.comp Z X S f u) (.comp Z Y S g v) with
                        | none => none
                        | some ⟨hp'⟩ =>
                          some ⟨Z, Y, .comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p),
                            v, .fib2 hf' hg' hu' hv' hp'⟩
    | .fibUnique X Y S Z f g a b p₁ p₂ =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X S with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y S with
            | none => none
            | some ⟨hg'⟩ =>
              match inferWfMor a with
              | none => none
              | some ⟨doma, coda, ha⟩ =>
                match castMor a doma coda ha Z (.fib X Y S f g) with
                | none => none
                | some ⟨ha'⟩ =>
                  match inferWfMor b with
                  | none => none
                  | some ⟨domb, codb, hb⟩ =>
                    match castMor b domb codb hb Z (.fib X Y S f g) with
                    | none => none
                    | some ⟨hb'⟩ =>
                      match inferWfProof p₁ with
                      | none => none
                      | some ⟨dom1, cod1, lhs1, rhs1, hp₁⟩ =>
                        match castProof p₁ dom1 cod1 lhs1 rhs1 hp₁ Z X
                            (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
                            (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b) with
                        | none => none
                        | some ⟨hp₁'⟩ =>
                          match inferWfProof p₂ with
                          | none => none
                          | some ⟨dom2, cod2, lhs2, rhs2, hp₂⟩ =>
                            match castProof p₂ dom2 cod2 lhs2 rhs2 hp₂ Z Y
                                (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
                                (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b) with
                            | none => none
                            | some ⟨hp₂'⟩ =>
                              some ⟨Z, .fib X Y S f g, a, b, .fibUnique hf' hg' ha' hb' hp₁' hp₂'⟩
    | .curryEval X Y Z f q =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ =>
        match checkWfOb Y with
        | none => none
        | some ⟨hY⟩ =>
          match checkWfOb Z with
          | none => none
          | some ⟨hZ⟩ =>
            match inferWfMor f with
            | none => none
            | some ⟨domf, codf, hf⟩ =>
              match castMor f domf codf hf (.fib Z X .top (.bang Z) (.bang X)) Y with
              | none => none
              | some ⟨hf'⟩ =>
                match inferWfProof q with
                | none => none
                | some ⟨domq, codq, lhsq, rhsq, hq⟩ =>
                  match castProof q domq codq lhsq rhsq hq
                      (.fib Z X .top (.bang Z) (.bang X)) .top
                      (.comp (.fib Z X .top (.bang Z) (.bang X)) (.exp Y X) .top
                        (.bang (.exp Y X))
                        (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
                          (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
                      (.comp (.fib Z X .top (.bang Z) (.bang X)) X .top
                        (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) with
                  | none => none
                  | some ⟨hq'⟩ =>
                    some ⟨.fib Z X .top (.bang Z) (.bang X), Y,
                      (.comp (.fib Z X .top (.bang Z) (.bang X))
                        (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
                        (.eval X Y)
                        (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X))
                          (.bang (.exp Y X)) (.bang X)
                          (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
                            (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
                          (.pi2 Z X .top (.bang Z) (.bang X))
                          q)),
                      f, .curryEval hX hY hZ hf' hq'⟩
    | .curryUnique X Y Z f g q p =>
      match checkWfOb X with
      | none => none
      | some ⟨hX⟩ =>
        match checkWfOb Y with
        | none => none
        | some ⟨hY⟩ =>
          match checkWfOb Z with
          | none => none
          | some ⟨hZ⟩ =>
            match inferWfMor f with
            | none => none
            | some ⟨domf, codf, hf⟩ =>
              match castMor f domf codf hf (.fib Z X .top (.bang Z) (.bang X)) Y with
              | none => none
              | some ⟨hf'⟩ =>
                match inferWfMor g with
                | none => none
                | some ⟨domg, codg, hg⟩ =>
                  match castMor g domg codg hg Z (.exp Y X) with
                  | none => none
                  | some ⟨hg'⟩ =>
                    match inferWfProof q with
                    | none => none
                    | some ⟨domq, codq, lhsq, rhsq, hq⟩ =>
                      match castProof q domq codq lhsq rhsq hq
                          (.fib Z X .top (.bang Z) (.bang X)) .top
                          (.comp (.fib Z X .top (.bang Z) (.bang X)) (.exp Y X) .top
                            (.bang (.exp Y X))
                            (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
                              g (.pi1 Z X .top (.bang Z) (.bang X))))
                          (.comp (.fib Z X .top (.bang Z) (.bang X)) X .top
                            (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) with
                      | none => none
                      | some ⟨hq'⟩ =>
                        match inferWfProof p with
                        | none => none
                        | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
                          match castProof p domp codp lhsp rhsp hp
                              (.fib Z X .top (.bang Z) (.bang X)) Y
                              (.comp (.fib Z X .top (.bang Z) (.bang X))
                                (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
                                (.eval X Y)
                                (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X))
                                  (.bang (.exp Y X)) (.bang X)
                                  (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
                                    g (.pi1 Z X .top (.bang Z) (.bang X)))
                                  (.pi2 Z X .top (.bang Z) (.bang X))
                                  q))
                              f with
                          | none => none
                          | some ⟨hp'⟩ =>
                            some ⟨Z, .exp Y X, g, .curry X Y Z f,
                              .curryUnique hX hY hZ hf' hg' hq' hp'⟩
    | .recZ X z s =>
      match inferWfMor z with
      | none => none
      | some ⟨domz, codz, hz⟩ =>
        match castMor z domz codz hz .top X with
        | none => none
        | some ⟨hz'⟩ =>
          match inferWfMor s with
          | none => none
          | some ⟨doms, cods, hs⟩ =>
            match castMor s doms cods hs X X with
            | none => none
            | some ⟨hs'⟩ =>
              some ⟨.top, X, .comp .top .nat X (.natRec X z s) .zero, z, .recZ hz' hs'⟩
    | .recS X z s =>
      match inferWfMor z with
      | none => none
      | some ⟨domz, codz, hz⟩ =>
        match castMor z domz codz hz .top X with
        | none => none
        | some ⟨hz'⟩ =>
          match inferWfMor s with
          | none => none
          | some ⟨doms, cods, hs⟩ =>
            match castMor s doms cods hs X X with
            | none => none
            | some ⟨hs'⟩ =>
              some ⟨.nat, X,
                .comp .nat .nat X (.natRec X z s) .suc,
                .comp .nat X X s (.natRec X z s),
                .recS hz' hs'⟩
    | .recUnique X z s f pz ps =>
      match inferWfMor z with
      | none => none
      | some ⟨domz, codz, hz⟩ =>
        match castMor z domz codz hz .top X with
        | none => none
        | some ⟨hz'⟩ =>
          match inferWfMor s with
          | none => none
          | some ⟨doms, cods, hs⟩ =>
            match castMor s doms cods hs X X with
            | none => none
            | some ⟨hs'⟩ =>
              match inferWfMor f with
              | none => none
              | some ⟨domf, codf, hf⟩ =>
                match castMor f domf codf hf .nat X with
                | none => none
                | some ⟨hf'⟩ =>
                  match inferWfProof pz with
                  | none => none
                  | some ⟨dompz, codpz, lhspz, rhspz, hpz⟩ =>
                    match castProof pz dompz codpz lhspz rhspz hpz .top X (.comp .top .nat X f .zero) z with
                    | none => none
                    | some ⟨hpz'⟩ =>
                      match inferWfProof ps with
                      | none => none
                      | some ⟨domps, codps, lhsps, rhsps, hps⟩ =>
                        match castProof ps domps codps lhsps rhsps hps
                            .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f) with
                        | none => none
                        | some ⟨hps'⟩ =>
                          some ⟨.nat, X, f, .natRec X z s, .recUnique hz' hs' hf' hpz' hps'⟩
    | .chiComm X Y f mono =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfProof mono with
          | none => none
          | some ⟨domm, codm, lhsm, rhsm, hm⟩ =>
            match castProof mono domm codm lhsm rhsm hm (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) with
            | none => none
            | some ⟨hm'⟩ =>
              some ⟨X, .omega,
                .comp X Y .omega (.chi X Y f mono) f,
                .comp X .top .omega .true (.bang X),
                .chiComm hf' hm'⟩
    | .omegaFactor X Y f mono =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf X Y with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfProof mono with
          | none => none
          | some ⟨domm, codm, lhsm, rhsm, hm⟩ =>
            match castProof mono domm codm lhsm rhsm hm (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) with
            | none => none
            | some ⟨hm'⟩ =>
              some ⟨.fib Y .top .omega (.chi X Y f mono) .true, Y,
                .comp (.fib Y .top .omega (.chi X Y f mono) .true) X Y f (.omega X Y f mono),
                .pi1 Y .top .omega (.chi X Y f mono) .true,
                .omegaFactor hf' hm'⟩
    | .chiUnique Y f g u v p₁ p₂ =>
      match inferWfMor f with
      | none => none
      | some ⟨domf, codf, hf⟩ =>
        match castMor f domf codf hf Y .omega with
        | none => none
        | some ⟨hf'⟩ =>
          match inferWfMor g with
          | none => none
          | some ⟨domg, codg, hg⟩ =>
            match castMor g domg codg hg Y .omega with
            | none => none
            | some ⟨hg'⟩ =>
              match inferWfMor u with
              | none => none
              | some ⟨domu, codu, hu⟩ =>
                match castMor u domu codu hu (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) with
                | none => none
                | some ⟨hu'⟩ =>
                  match inferWfMor v with
                  | none => none
                  | some ⟨domv, codv, hv⟩ =>
                    match castMor v domv codv hv (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) with
                    | none => none
                    | some ⟨hv'⟩ =>
                      match inferWfProof p₁ with
                      | none => none
                      | some ⟨dom1, cod1, lhs1, rhs1, hp₁⟩ =>
                        match castProof p₁ dom1 cod1 lhs1 rhs1 hp₁
                            (.fib Y .top .omega f .true) Y
                            (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y
                              (.pi1 Y .top .omega g .true) u)
                            (.pi1 Y .top .omega f .true) with
                        | none => none
                        | some ⟨hp₁'⟩ =>
                          match inferWfProof p₂ with
                          | none => none
                          | some ⟨dom2, cod2, lhs2, rhs2, hp₂⟩ =>
                            match castProof p₂ dom2 cod2 lhs2 rhs2 hp₂
                                (.fib Y .top .omega g .true) Y
                                (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y
                                  (.pi1 Y .top .omega f .true) v)
                                (.pi1 Y .top .omega g .true) with
                            | none => none
                            | some ⟨hp₂'⟩ =>
                              some ⟨Y, .omega, f, g, .chiUnique hf' hg' hu' hv' hp₁' hp₂'⟩
    | .imIntro E B p =>
      match inferWfMor p with
      | none => none
      | some ⟨domp, codp, hp⟩ =>
        match castMor p domp codp hp E B with
        | none => none
        | some ⟨hp'⟩ =>
          some ⟨E, .omega, .comp E B .omega (.im E B p) p, .comp E .top .omega .true (.bang E), .imIntro hp'⟩
    | .imElim E B p ψ h =>
      match inferWfMor p with
      | none => none
      | some ⟨domp, codp, hp⟩ =>
        match castMor p domp codp hp E B with
        | none => none
        | some ⟨hp'⟩ =>
          match inferWfMor ψ with
          | none => none
          | some ⟨domψ, codψ, hψ⟩ =>
            match castMor ψ domψ codψ hψ B .omega with
            | none => none
            | some ⟨hψ'⟩ =>
              match inferWfProof h with
              | none => none
              | some ⟨domh, codh, lhsh, rhsh, hh⟩ =>
                match castProof h domh codh lhsh rhsh hh
                    E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E)) with
                | none => none
                | some ⟨hh'⟩ =>
                  some ⟨.fib B .top .omega (.im E B p) .true, .omega,
                    .comp (.fib B .top .omega (.im E B p) .true) B .omega ψ (.pi1 B .top .omega (.im E B p) .true),
                    .comp (.fib B .top .omega (.im E B p) .true) .top .omega .true
                      (.bang (.fib B .top .omega (.im E B p) .true)),
                    .imElim hp' hψ' hh'⟩
    | .imElimParam P E B p ρ h =>
      match checkWfOb P with
      | none => none
      | some ⟨hP⟩ =>
        match inferWfMor p with
        | none => none
        | some ⟨domp, codp, hp⟩ =>
          match castMor p domp codp hp E B with
          | none => none
          | some ⟨hp'⟩ =>
            match inferWfMor ρ with
            | none => none
            | some ⟨domρ, codρ, hρ⟩ =>
              match castMor ρ domρ codρ hρ (rawProd P (rawImComp E B p)) .omega with
              | none => none
              | some ⟨hρ'⟩ =>
                match inferWfProof h with
                | none => none
                | some ⟨domh, codh, lhsh, rhsh, hh⟩ =>
                  match castProof h domh codh lhsh rhsh hh
                      (rawProd P E) .omega
                      (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
                      (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))) with
                  | none => none
                  | some ⟨hh'⟩ =>
                    some ⟨rawProd P (rawImComp E B p), .omega, ρ,
                      .comp (rawProd P (rawImComp E B p)) .top .omega .true
                        (.bang (rawProd P (rawImComp E B p))),
                      .imElimParam hP hp' hρ' hh'⟩
    | .imDescParamBeta P E B Z p f hResp =>
      match checkWfOb P with
      | none => none
      | some ⟨hP⟩ =>
        match checkWfOb Z with
        | none => none
        | some ⟨hZ⟩ =>
          match inferWfMor p with
          | none => none
          | some ⟨domp, codp, hp⟩ =>
            match castMor p domp codp hp E B with
            | none => none
            | some ⟨hp'⟩ =>
              match inferWfMor f with
              | none => none
              | some ⟨domf, codf, hf⟩ =>
                match castMor f domf codf hf (rawProd P E) Z with
                | none => none
                | some ⟨hf'⟩ =>
                  match inferWfProof hResp with
                  | none => none
                  | some ⟨domh, codh, lhsh, rhsh, hh⟩ =>
                    match castProof hResp domh codh lhsh rhsh hh
                        (rawProd P (.fib E E B p p)) Z
                        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
                          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
                        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
                          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))) with
                    | none => none
                    | some ⟨hh'⟩ =>
                      some ⟨rawProd P E, Z,
                        (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z
                          (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p)),
                        f, .imDescParamBeta hP hZ hp' hf' hh'⟩
    | .diagElim Γ X mono t u h =>
      match checkWfOb Γ with
      | none => none
      | some ⟨hΓ⟩ =>
        match checkWfOb X with
        | none => none
        | some ⟨hX⟩ =>
          match inferWfProof mono with
          | none => none
          | some ⟨domm, codm, lhsm, rhsm, hm⟩ =>
            match castProof mono domm codm lhsm rhsm hm
                (.fib X X (rawProd X X) (rawDiag X) (rawDiag X)) X
                (.pi1 X X (rawProd X X) (rawDiag X) (rawDiag X))
                (.pi2 X X (rawProd X X) (rawDiag X) (rawDiag X)) with
            | none => none
            | some ⟨hm'⟩ =>
              match inferWfMor t with
              | none => none
              | some ⟨domt, codt, ht⟩ =>
                match castMor t domt codt ht Γ X with
                | none => none
                | some ⟨ht'⟩ =>
                  match inferWfMor u with
                  | none => none
                  | some ⟨domu, codu, hu⟩ =>
                    match castMor u domu codu hu Γ X with
                    | none => none
                    | some ⟨hu'⟩ =>
                      match inferWfProof h with
                      | none => none
                      | some ⟨domh, codh, lhsh, rhsh, hh⟩ =>
                        match castProof h domh codh lhsh rhsh hh
                            Γ .omega
                            (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
                            (.comp Γ .top .omega .true (.bang Γ)) with
                        | none => none
                        | some ⟨hh'⟩ => some ⟨Γ, X, t, u, .diagElim hΓ hX hm' ht' hu' hh'⟩
    | .acNat E Γ p hSurj =>
      match inferWfMor p with
      | none => none
      | some ⟨domp, codp, hp⟩ =>
        match castMor p domp codp hp E (rawProd Γ .nat) with
        | none => none
        | some ⟨hp'⟩ =>
          match inferWfProof hSurj with
          | none => none
          | some ⟨doms, cods, lhss, rhss, hs⟩ =>
            match castProof hSurj doms cods lhss rhss hs
                (rawProd Γ .nat) .omega
                (.im E (rawProd Γ .nat) p)
                (.comp (rawProd Γ .nat) .top .omega .true (.bang (rawProd Γ .nat))) with
            | none => none
            | some ⟨hs'⟩ =>
              some ⟨Γ, .omega, .im (rawSecOb E Γ p) Γ (rawSecProj E Γ p),
                .comp Γ .top .omega .true (.bang Γ), .acNat hp' hs'⟩
end

mutual
  theorem checkWfOb_complete : ∀ {X : RawOb} (h : WfOb X), checkWfOb X = some ⟨h⟩
    | _, .top => rfl
    | _, .fib hX hY hS hf hg => by
      unfold checkWfOb
      rw [checkWfOb_complete hX, checkWfOb_complete hY, checkWfOb_complete hS,
        inferWfMor_complete hf, inferWfMor_complete hg]
      dsimp only
      rw [castMor_self hf, castMor_self hg]
    | _, .exp hY hX => by
      unfold checkWfOb
      rw [checkWfOb_complete hY, checkWfOb_complete hX]
    | _, .nat => rfl
    | _, .omega => rfl

  theorem inferWfMor_complete : ∀ {f : RawMor} {X Y : RawOb} (h : WfMor f X Y),
      inferWfMor f = some ⟨X, Y, h⟩
    | _, _, _, .id hX => by
      unfold inferWfMor; rw [checkWfOb_complete hX]
    | _, _, _, .comp hf hg => by
      unfold inferWfMor
      rw [inferWfMor_complete hf, inferWfMor_complete hg]
      dsimp only
      rw [castMor_self hf, castMor_self hg]
    | _, _, _, .bang hX => by
      unfold inferWfMor; rw [checkWfOb_complete hX]
    | _, _, _, .pi1 hf hg => by
      unfold inferWfMor
      rw [inferWfMor_complete hf, inferWfMor_complete hg]
      dsimp only
      rw [castMor_self hf, castMor_self hg]
    | _, _, _, .pi2 hf hg => by
      unfold inferWfMor
      rw [inferWfMor_complete hf, inferWfMor_complete hg]
      dsimp only
      rw [castMor_self hf, castMor_self hg]
    | _, _, _, .fib hf hg hu hv hp => by
      unfold inferWfMor
      rw [inferWfMor_complete hf, inferWfMor_complete hg,
        inferWfMor_complete hu, inferWfMor_complete hv, inferWfProof_complete hp]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castMor_self hu, castMor_self hv, castProof_self hp]
    | _, _, _, .eval hX hY => by
      unfold inferWfMor; rw [checkWfOb_complete hX, checkWfOb_complete hY]
    | _, _, _, .curry hX hY hZ hf => by
      unfold inferWfMor
      rw [checkWfOb_complete hX, checkWfOb_complete hY, checkWfOb_complete hZ,
        inferWfMor_complete hf]
      dsimp only
      rw [castMor_self hf]
    | _, _, _, .zero => rfl
    | _, _, _, .suc => rfl
    | _, _, _, .natRec hz hs => by
      unfold inferWfMor
      rw [inferWfMor_complete hz, inferWfMor_complete hs]
      dsimp only
      rw [castMor_self hz, castMor_self hs]
    | _, _, _, .true => rfl
    | _, _, _, .chi hf hm => by
      unfold inferWfMor
      rw [inferWfMor_complete hf, inferWfProof_complete hm]
      dsimp only
      rw [castMor_self hf, castProof_self hm]
    | _, _, _, .omega hf hm => by
      unfold inferWfMor
      rw [inferWfMor_complete hf, inferWfProof_complete hm]
      dsimp only
      rw [castMor_self hf, castProof_self hm]
    | _, _, _, .im hp => by
      unfold inferWfMor
      rw [inferWfMor_complete hp]
      dsimp only
      rw [castMor_self hp]
    | _, _, _, .imDescParam hP hZ hp hf hh => by
      unfold inferWfMor
      rw [checkWfOb_complete hP, checkWfOb_complete hZ,
        inferWfMor_complete hp, inferWfMor_complete hf, inferWfProof_complete hh]
      dsimp only
      rw [castMor_self hp, castMor_self hf, castProof_self hh]

  theorem inferWfProof_complete : ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor}
      (h : WfProof p X Y f g), inferWfProof p = some ⟨X, Y, f, g, h⟩
    | _, _, _, _, _, .refl hf => by
      unfold inferWfProof
      rw [inferWfMor_complete hf]
      dsimp only
      rw [castMor_self hf]
    | _, _, _, _, _, .sym hp => by
      unfold inferWfProof
      rw [inferWfProof_complete hp]
      dsimp only
      rw [castProof_self hp]
    | _, _, _, _, _, .trans hp hq => by
      unfold inferWfProof
      rw [inferWfProof_complete hp, inferWfProof_complete hq]
      dsimp only
      rw [castProof_self hp, castProof_self hq]
    | _, _, _, _, _, .cong hp hq => by
      unfold inferWfProof
      rw [inferWfProof_complete hp, inferWfProof_complete hq]
      dsimp only
      rw [castProof_self hp, castProof_self hq]
    | _, _, _, _, _, .ass hf hg hh => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg, inferWfMor_complete hh]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castMor_self hh]
    | _, _, _, _, _, .leftId hf => by
      unfold inferWfProof
      rw [inferWfMor_complete hf]
      dsimp only
      rw [castMor_self hf]
    | _, _, _, _, _, .rightId hf => by
      unfold inferWfProof
      rw [inferWfMor_complete hf]
      dsimp only
      rw [castMor_self hf]
    | _, _, _, _, _, .term hf hg => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg]
      dsimp only
      rw [castMor_self hf, castMor_self hg]
    | _, _, _, _, _, .pi1Pi2 hf hg => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg]
      dsimp only
      rw [castMor_self hf, castMor_self hg]
    | _, _, _, _, _, .fib1 hf hg hu hv hp => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg,
        inferWfMor_complete hu, inferWfMor_complete hv, inferWfProof_complete hp]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castMor_self hu, castMor_self hv, castProof_self hp]
    | _, _, _, _, _, .fib2 hf hg hu hv hp => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg,
        inferWfMor_complete hu, inferWfMor_complete hv, inferWfProof_complete hp]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castMor_self hu, castMor_self hv, castProof_self hp]
    | _, _, _, _, _, .fibUnique hf hg ha hb hp₁ hp₂ => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg,
        inferWfMor_complete ha, inferWfMor_complete hb,
        inferWfProof_complete hp₁, inferWfProof_complete hp₂]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castMor_self ha, castMor_self hb,
        castProof_self hp₁, castProof_self hp₂]
    | _, _, _, _, _, .curryEval hX hY hZ hf hq => by
      unfold inferWfProof
      rw [checkWfOb_complete hX, checkWfOb_complete hY, checkWfOb_complete hZ,
        inferWfMor_complete hf, inferWfProof_complete hq]
      dsimp only
      rw [castMor_self hf, castProof_self hq]
    | _, _, _, _, _, .curryUnique hX hY hZ hf hg hq hp => by
      unfold inferWfProof
      rw [checkWfOb_complete hX, checkWfOb_complete hY, checkWfOb_complete hZ,
        inferWfMor_complete hf, inferWfMor_complete hg,
        inferWfProof_complete hq, inferWfProof_complete hp]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castProof_self hq, castProof_self hp]
    | _, _, _, _, _, .recZ hz hs => by
      unfold inferWfProof
      rw [inferWfMor_complete hz, inferWfMor_complete hs]
      dsimp only
      rw [castMor_self hz, castMor_self hs]
    | _, _, _, _, _, .recS hz hs => by
      unfold inferWfProof
      rw [inferWfMor_complete hz, inferWfMor_complete hs]
      dsimp only
      rw [castMor_self hz, castMor_self hs]
    | _, _, _, _, _, .recUnique hz hs hf hpz hps => by
      unfold inferWfProof
      rw [inferWfMor_complete hz, inferWfMor_complete hs,
        inferWfMor_complete hf, inferWfProof_complete hpz, inferWfProof_complete hps]
      dsimp only
      rw [castMor_self hz, castMor_self hs, castMor_self hf,
        castProof_self hpz, castProof_self hps]
    | _, _, _, _, _, .chiComm hf hm => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfProof_complete hm]
      dsimp only
      rw [castMor_self hf, castProof_self hm]
    | _, _, _, _, _, .omegaFactor hf hm => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfProof_complete hm]
      dsimp only
      rw [castMor_self hf, castProof_self hm]
    | _, _, _, _, _, .chiUnique hf hg hu hv hp₁ hp₂ => by
      unfold inferWfProof
      rw [inferWfMor_complete hf, inferWfMor_complete hg,
        inferWfMor_complete hu, inferWfMor_complete hv,
        inferWfProof_complete hp₁, inferWfProof_complete hp₂]
      dsimp only
      rw [castMor_self hf, castMor_self hg, castMor_self hu, castMor_self hv,
        castProof_self hp₁, castProof_self hp₂]
    | _, _, _, _, _, .imIntro hp => by
      unfold inferWfProof
      rw [inferWfMor_complete hp]
      dsimp only
      rw [castMor_self hp]
    | _, _, _, _, _, .imElim hp hψ hh => by
      unfold inferWfProof
      rw [inferWfMor_complete hp, inferWfMor_complete hψ, inferWfProof_complete hh]
      dsimp only
      rw [castMor_self hp, castMor_self hψ, castProof_self hh]
    | _, _, _, _, _, .imElimParam hP hp hρ hh => by
      unfold inferWfProof
      rw [checkWfOb_complete hP, inferWfMor_complete hp,
        inferWfMor_complete hρ, inferWfProof_complete hh]
      dsimp only
      rw [castMor_self hp, castMor_self hρ, castProof_self hh]
    | _, _, _, _, _, .imDescParamBeta hP hZ hp hf hh => by
      unfold inferWfProof
      rw [checkWfOb_complete hP, checkWfOb_complete hZ,
        inferWfMor_complete hp, inferWfMor_complete hf, inferWfProof_complete hh]
      dsimp only
      rw [castMor_self hp, castMor_self hf, castProof_self hh]
    | _, _, _, _, _, .diagElim hΓ hX hm ht hu hh => by
      unfold inferWfProof
      rw [checkWfOb_complete hΓ, checkWfOb_complete hX,
        inferWfProof_complete hm, inferWfMor_complete ht,
        inferWfMor_complete hu, inferWfProof_complete hh]
      dsimp only
      rw [castProof_self hm, castMor_self ht, castMor_self hu, castProof_self hh]
    | _, _, _, _, _, .acNat hp hs => by
      unfold inferWfProof
      rw [inferWfMor_complete hp, inferWfProof_complete hs]
      dsimp only
      rw [castMor_self hp, castProof_self hs]
end

-- ============================================================
-- Section 4: Top-Level Certified Verification & Lifting
-- ============================================================

def verifyPureProof (X Y : RawOb) (f g : RawMor) (p : RawProof) :
    Option (PLift (WfProof p X Y f g ∧ p.isPure = true)) :=
  match checkPureProof p with
  | none => none
  | some ⟨hPure⟩ =>
    match inferWfProof p with
    | none => none
    | some ⟨domp, codp, lhsp, rhsp, hp⟩ =>
      match castProof p domp codp lhsp rhsp hp X Y f g with
      | none => none
      | some ⟨hp'⟩ => some ⟨⟨hp', hPure⟩⟩

theorem verifyPureProof_complete {X Y : RawOb} {f g : RawMor} {p : RawProof}
    (hWf : WfProof p X Y f g) (hPure : p.isPure = true) :
    verifyPureProof X Y f g p = some ⟨⟨hWf, hPure⟩⟩ := by
  unfold verifyPureProof
  rw [checkPureProof_of_true hPure, inferWfProof_complete hWf]
  dsimp only
  rw [castProof_self hWf]

def certifyPureProof {X Y : Ob} (f g : X ⟶ Y) (p : RawProof) :
    Option { p' : f ≅ g // p'.raw = p ∧ p'.isPure = true } :=
  match verifyPureProof X.raw Y.raw f.raw g.raw p with
  | none => none
  | some ⟨h⟩ => some (Proof.ofPureRawTyped p h.1 h.2)

theorem certifyPureProof_complete {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g)
    (hPure : p.isPure = true) :
    certifyPureProof f g p.raw = some (Proof.ofPureRawTyped p.raw p.wf hPure) := by
  unfold certifyPureProof
  rw [verifyPureProof_complete p.wf hPure]

end Protop.Canonicity
