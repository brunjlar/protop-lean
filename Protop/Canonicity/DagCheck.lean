import Protop.Canonicity.ProofCheck

set_option relaxedAutoImplicit false
set_option backward.match.sparseCases false

namespace Protop.Canonicity

open Protop

-- ============================================================
-- Section 1: Zero-Axiom Total Node Count Metrics (Ob + Mor + Proof)
-- ============================================================

mutual
  def rawObNodeCount : RawOb → Nat
    | .top => 1
    | .fib X Y S f g =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S +
      rawMorNodeCount f + rawMorNodeCount g
    | .exp Y X => 1 + rawObNodeCount Y + rawObNodeCount X
    | .nat => 1
    | .omega => 1

  def rawMorNodeCount : RawMor → Nat
    | .id X => 1 + rawObNodeCount X
    | .comp X Y Z f g =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount Z +
      rawMorNodeCount f + rawMorNodeCount g
    | .bang X => 1 + rawObNodeCount X
    | .pi1 X Y S f g =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S +
      rawMorNodeCount f + rawMorNodeCount g
    | .pi2 X Y S f g =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S +
      rawMorNodeCount f + rawMorNodeCount g
    | .fib X Y S Z f g u v p =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S + rawObNodeCount Z +
      rawMorNodeCount f + rawMorNodeCount g + rawMorNodeCount u + rawMorNodeCount v +
      rawProofTotalNodeCount p
    | .eval X Y => 1 + rawObNodeCount X + rawObNodeCount Y
    | .curry X Y Z f =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount Z + rawMorNodeCount f
    | .zero => 1
    | .suc => 1
    | .natRec X z s => 1 + rawObNodeCount X + rawMorNodeCount z + rawMorNodeCount s
    | .true => 1
    | .chi X Y f m =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f + rawProofTotalNodeCount m
    | .omega X Y f m =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f + rawProofTotalNodeCount m
    | .im E B p => 1 + rawObNodeCount E + rawObNodeCount B + rawMorNodeCount p
    | .imDescParam P E B Z p f hResp =>
      1 + rawObNodeCount P + rawObNodeCount E + rawObNodeCount B + rawObNodeCount Z +
      rawMorNodeCount p + rawMorNodeCount f + rawProofTotalNodeCount hResp

  def rawProofTotalNodeCount : RawProof → Nat
    | .refl X Y f => 1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f
    | .sym X Y f g p =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f + rawMorNodeCount g +
      rawProofTotalNodeCount p
    | .trans X Y f g h p q =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f + rawMorNodeCount g +
      rawMorNodeCount h + rawProofTotalNodeCount p + rawProofTotalNodeCount q
    | .cong X Y Z f₁ f₂ g₁ g₂ p q =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount Z +
      rawMorNodeCount f₁ + rawMorNodeCount f₂ + rawMorNodeCount g₁ + rawMorNodeCount g₂ +
      rawProofTotalNodeCount p + rawProofTotalNodeCount q
    | .ass X Y Z U f g h =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount Z + rawObNodeCount U +
      rawMorNodeCount f + rawMorNodeCount g + rawMorNodeCount h
    | .leftId X Y f => 1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f
    | .rightId X Y f => 1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f
    | .term X f g => 1 + rawObNodeCount X + rawMorNodeCount f + rawMorNodeCount g
    | .pi1Pi2 X Y S f g =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S +
      rawMorNodeCount f + rawMorNodeCount g
    | .fib1 X Y S Z f g u v p =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S + rawObNodeCount Z +
      rawMorNodeCount f + rawMorNodeCount g + rawMorNodeCount u + rawMorNodeCount v +
      rawProofTotalNodeCount p
    | .fib2 X Y S Z f g u v p =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S + rawObNodeCount Z +
      rawMorNodeCount f + rawMorNodeCount g + rawMorNodeCount u + rawMorNodeCount v +
      rawProofTotalNodeCount p
    | .fibUnique X Y S Z f g a b p₁ p₂ =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount S + rawObNodeCount Z +
      rawMorNodeCount f + rawMorNodeCount g + rawMorNodeCount a + rawMorNodeCount b +
      rawProofTotalNodeCount p₁ + rawProofTotalNodeCount p₂
    | .curryEval X Y Z f q =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount Z +
      rawMorNodeCount f + rawProofTotalNodeCount q
    | .curryUnique X Y Z f g q p =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawObNodeCount Z +
      rawMorNodeCount f + rawMorNodeCount g +
      rawProofTotalNodeCount q + rawProofTotalNodeCount p
    | .recZ X z s => 1 + rawObNodeCount X + rawMorNodeCount z + rawMorNodeCount s
    | .recS X z s => 1 + rawObNodeCount X + rawMorNodeCount z + rawMorNodeCount s
    | .recUnique X z s f pz ps =>
      1 + rawObNodeCount X + rawMorNodeCount z + rawMorNodeCount s + rawMorNodeCount f +
      rawProofTotalNodeCount pz + rawProofTotalNodeCount ps
    | .chiComm X Y f m =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f + rawProofTotalNodeCount m
    | .omegaFactor X Y f m =>
      1 + rawObNodeCount X + rawObNodeCount Y + rawMorNodeCount f + rawProofTotalNodeCount m
    | .chiUnique Y f g u v p₁ p₂ =>
      1 + rawObNodeCount Y + rawMorNodeCount f + rawMorNodeCount g +
      rawMorNodeCount u + rawMorNodeCount v +
      rawProofTotalNodeCount p₁ + rawProofTotalNodeCount p₂
    | .imIntro E B p => 1 + rawObNodeCount E + rawObNodeCount B + rawMorNodeCount p
    | .imElim E B p ψ h =>
      1 + rawObNodeCount E + rawObNodeCount B + rawMorNodeCount p + rawMorNodeCount ψ +
      rawProofTotalNodeCount h
    | .imElimParam P E B p ρ h =>
      1 + rawObNodeCount P + rawObNodeCount E + rawObNodeCount B +
      rawMorNodeCount p + rawMorNodeCount ρ + rawProofTotalNodeCount h
    | .imDescParamBeta P E B Z p f hResp =>
      1 + rawObNodeCount P + rawObNodeCount E + rawObNodeCount B + rawObNodeCount Z +
      rawMorNodeCount p + rawMorNodeCount f + rawProofTotalNodeCount hResp
    | .diagElim Γ X m t u h =>
      1 + rawObNodeCount Γ + rawObNodeCount X + rawProofTotalNodeCount m +
      rawMorNodeCount t + rawMorNodeCount u + rawProofTotalNodeCount h
    | .acNat E Γ p h =>
      1 + rawObNodeCount E + rawObNodeCount Γ + rawMorNodeCount p + rawProofTotalNodeCount h
end

-- ============================================================
-- Section 2: Topological Indexed DAG Certificate Representation
-- (Pure fragment by construction: `DagProofRule` excludes `acNat`.)
-- ============================================================

inductive DagOb : Type where
  | top   : DagOb
  | fib   : Nat → Nat → Nat → Nat → Nat → DagOb
  | exp   : Nat → Nat → DagOb
  | nat   : DagOb
  | omega : DagOb
  deriving Repr, BEq, DecidableEq

inductive DagMor : Type where
  | id          : Nat → DagMor
  | comp        : Nat → Nat → Nat → Nat → Nat → DagMor
  | bang        : Nat → DagMor
  | pi1         : Nat → Nat → Nat → Nat → Nat → DagMor
  | pi2         : Nat → Nat → Nat → Nat → Nat → DagMor
  | fib         : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagMor
  | eval        : Nat → Nat → DagMor
  | curry       : Nat → Nat → Nat → Nat → DagMor
  | zero        : DagMor
  | suc         : DagMor
  | natRec      : Nat → Nat → Nat → DagMor
  | true        : DagMor
  | chi         : Nat → Nat → Nat → Nat → DagMor
  | omega       : Nat → Nat → Nat → Nat → DagMor
  | im          : Nat → Nat → Nat → DagMor
  | imDescParam : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagMor
  deriving Repr, BEq, DecidableEq

structure DagMorEntry : Type where
  domIdx : Nat
  codIdx : Nat
  op     : DagMor
  deriving Repr, BEq, DecidableEq

inductive DagProofRule : Type where
  | refl            : Nat → DagProofRule
  | sym             : Nat → DagProofRule
  | trans           : Nat → Nat → DagProofRule
  | cong            : Nat → Nat → DagProofRule
  | ass             : Nat → Nat → Nat → DagProofRule
  | leftId          : Nat → DagProofRule
  | rightId         : Nat → DagProofRule
  | term            : Nat → Nat → Nat → DagProofRule
  | pi1Pi2          : Nat → Nat → DagProofRule
  | fib1            : Nat → DagProofRule
  | fib2            : Nat → DagProofRule
  | fibUnique       : Nat → Nat → Nat → Nat → Nat → Nat → DagProofRule
  | curryEval       : Nat → Nat → Nat → Nat → Nat → DagProofRule
  | curryUnique     : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofRule
  | recZ            : Nat → Nat → Nat → DagProofRule
  | recS            : Nat → Nat → Nat → DagProofRule
  | recUnique       : Nat → Nat → Nat → Nat → Nat → Nat → DagProofRule
  | chiComm         : Nat → Nat → DagProofRule
  | omegaFactor     : Nat → Nat → DagProofRule
  | chiUnique       : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofRule
  | imIntro         : Nat → DagProofRule
  | imElim          : Nat → Nat → Nat → DagProofRule
  | imElimParam     : Nat → Nat → Nat → Nat → DagProofRule
  | imDescParamBeta : Nat → Nat → Nat → Nat → Nat → DagProofRule
  | diagElim        : Nat → Nat → Nat → Nat → Nat → Nat → DagProofRule
  deriving Repr, BEq, DecidableEq

structure DagProofEntry : Type where
  domIdx : Nat
  codIdx : Nat
  lhsIdx : Nat
  rhsIdx : Nat
  rule   : DagProofRule
  deriving Repr, BEq, DecidableEq

inductive DagEntry : Type where
  | ob    : DagOb → DagEntry
  | mor   : DagMorEntry → DagEntry
  | proof : DagProofEntry → DagEntry
  deriving Repr, BEq, DecidableEq

structure DagCert : Type where
  entries : Array DagEntry
  root    : Nat
  deriving Repr

structure DagStats : Type where
  totalEntries : Nat
  obEntries    : Nat
  morEntries   : Nat
  proofEntries : Nat
  deriving Repr, BEq

-- ============================================================
-- Section 3: Zero-Axiom Array Primitives & Basic Pure Helpers
-- ============================================================

private def boolAnd : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

private theorem b3 {a₁ a₂ a₃ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) :
    ((a₁ && a₂) && a₃) = true :=
  boolAnd (boolAnd h₁ h₂) h₃

private theorem b4 {a₁ a₂ a₃ a₄ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) (h₄ : a₄ = true) :
    (((a₁ && a₂) && a₃) && a₄) = true :=
  boolAnd (b3 h₁ h₂ h₃) h₄

private theorem b5 {a₁ a₂ a₃ a₄ a₅ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) (h₄ : a₄ = true) (h₅ : a₅ = true) :
    ((((a₁ && a₂) && a₃) && a₄) && a₅) = true :=
  boolAnd (b4 h₁ h₂ h₃ h₄) h₅

private theorem b6 {a₁ a₂ a₃ a₄ a₅ a₆ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true)
    (h₄ : a₄ = true) (h₅ : a₅ = true) (h₆ : a₆ = true) :
    (((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) = true :=
  boolAnd (b5 h₁ h₂ h₃ h₄ h₅) h₆

private theorem b7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true) (h₄ : a₄ = true)
    (h₅ : a₅ = true) (h₆ : a₆ = true) (h₇ : a₇ = true) :
    ((((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) && a₇) = true :=
  boolAnd (b6 h₁ h₂ h₃ h₄ h₅ h₆) h₇

private theorem b9 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true)
    (h₄ : a₄ = true) (h₅ : a₅ = true) (h₆ : a₆ = true)
    (h₇ : a₇ = true) (h₈ : a₈ = true) (h₉ : a₉ = true) :
    ((((((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) && a₇) && a₈) && a₉) = true :=
  boolAnd (boolAnd (b7 h₁ h₂ h₃ h₄ h₅ h₆ h₇) h₈) h₉

private theorem b10 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Bool}
    (h₁ : a₁ = true) (h₂ : a₂ = true) (h₃ : a₃ = true)
    (h₄ : a₄ = true) (h₅ : a₅ = true) (h₆ : a₆ = true)
    (h₇ : a₇ = true) (h₈ : a₈ = true) (h₉ : a₉ = true) (h₁₀ : a₁₀ = true) :
    (((((((((a₁ && a₂) && a₃) && a₄) && a₅) && a₆) && a₇) && a₈) && a₉) && a₁₀) = true :=
  boolAnd (b9 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉) h₁₀

private def arrGet? {α : Type} (a : Array α) (i : Nat) : Option α :=
  if _ : i < a.size then some a[i] else none

def dagCertStats (cert : DagCert) : DagStats :=
  let n := cert.entries.size
  let rec go : Nat → Nat → Nat → Nat → Nat → DagStats
    | 0, _, obC, morC, prfC =>
      { totalEntries := obC + morC + prfC
        obEntries := obC
        morEntries := morC
        proofEntries := prfC }
    | fuel + 1, i, obC, morC, prfC =>
      match arrGet? cert.entries i with
      | some (.ob _) => go fuel (i + 1) (obC + 1) morC prfC
      | some (.mor _) => go fuel (i + 1) obC (morC + 1) prfC
      | some (.proof _) => go fuel (i + 1) obC morC (prfC + 1)
      | none =>
        { totalEntries := obC + morC + prfC
          obEntries := obC
          morEntries := morC
          proofEntries := prfC }
  go n 0 0 0 0

private def eqNat? (a b : Nat) : Option (PLift (a = b)) :=
  match Nat.decEq a b with
  | isTrue h => some ⟨h⟩
  | isFalse _ => none

private theorem list_concat_length {α : Type} : ∀ (xs : List α) (x : α),
    (xs.concat x).length = xs.length + 1
  | [], _ => rfl
  | _ :: xs, x => congrArg Nat.succ (list_concat_length xs x)

private theorem list_getElem_concat_left {α : Type} :
    ∀ (xs : List α) (x : α) (i : Nat) (h1 : i < xs.length) (h2 : i < (xs.concat x).length),
      (xs.concat x)[i]'h2 = xs[i]'h1
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, x, i + 1, h1, h2 =>
    list_getElem_concat_left xs x i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem list_getElem_concat_self {α : Type} :
    ∀ (xs : List α) (x : α) (h : xs.length < (xs.concat x).length),
      (xs.concat x)[xs.length]'h = x
  | [], _, _ => rfl
  | _ :: xs, x, h => list_getElem_concat_self xs x (Nat.lt_of_succ_lt_succ h)

private theorem arrGet?_push_of_some {α : Type} (a : Array α) (x : α) (i : Nat) (v : α)
    (h : arrGet? a i = some v) : arrGet? (a.push x) i = some v := by
  unfold arrGet? at h ⊢
  cases a with
  | mk xs =>
    change (if h' : i < xs.length then some (xs[i]'h') else none) = some v at h
    change (if h' : i < (xs.concat x).length then some ((xs.concat x)[i]'h') else none) = some v
    split at h
    · rename_i hi
      have hi2 : i < (xs.concat x).length := by
        rw [list_concat_length]
        exact Nat.lt_succ_of_lt hi
      rw [dif_pos hi2, list_getElem_concat_left xs x i hi hi2]
      exact h
    · cases h

private theorem arrGet?_push_cases {α : Type} (a : Array α) (x : α) (i : Nat) (v : α)
    (h : arrGet? (a.push x) i = some v) :
    v = x ∨ arrGet? a i = some v := by
  unfold arrGet? at h ⊢
  cases a with
  | mk xs =>
    change (if h' : i < (xs.concat x).length then some ((xs.concat x)[i]'h') else none) = some v at h
    change v = x ∨ (if h' : i < xs.length then some (xs[i]'h') else none) = some v
    split at h
    · rename_i hi2
      have hlen : i < xs.length + 1 := by
        rw [← list_concat_length xs x]
        exact hi2
      match Nat.decLt i xs.length with
      | isTrue hi =>
        right
        rw [dif_pos hi]
        rw [list_getElem_concat_left xs x i hi hi2] at h
        exact h
      | isFalse hnot =>
        have heq : i = xs.length := Nat.le_antisymm (Nat.le_of_lt_succ hlen) (Nat.le_of_not_lt hnot)
        left
        subst heq
        rw [list_getElem_concat_self xs x hi2] at h
        exact (Option.some.inj h).symm
    · cases h

-- ============================================================
-- Section 4: Zero-Axiom Checked DAG State & Shallow Matchers
-- ============================================================

private inductive DagProofSkel : Type where
  | refl            : Nat → Nat → Nat → DagProofSkel
  | sym             : Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | trans           : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | cong            : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | ass             : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | leftId          : Nat → Nat → Nat → DagProofSkel
  | rightId         : Nat → Nat → Nat → DagProofSkel
  | term            : Nat → Nat → Nat → DagProofSkel
  | pi1Pi2          : Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | fib1            : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | fib2            : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | fibUnique       : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | curryEval       : Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | curryUnique     : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | recZ            : Nat → Nat → Nat → DagProofSkel
  | recS            : Nat → Nat → Nat → DagProofSkel
  | recUnique       : Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | chiComm         : Nat → Nat → Nat → Nat → DagProofSkel
  | omegaFactor     : Nat → Nat → Nat → Nat → DagProofSkel
  | chiUnique       : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | imIntro         : Nat → Nat → Nat → DagProofSkel
  | imElim          : Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | imElimParam     : Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | imDescParamBeta : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel
  | diagElim        : Nat → Nat → Nat → Nat → Nat → Nat → DagProofSkel

private inductive CheckedEntry : Type where
  | ob
      (raw : RawOb) (skel : DagOb)
      (hWf : WfOb raw) (hPure : raw.isPure = true)
  | mor
      (raw : RawMor) (skel : DagMor)
      (domIdx codIdx : Nat) (dom cod : RawOb)
      (hWf : WfMor raw dom cod) (hPure : raw.isPure = true)
  | proof
      (raw : RawProof) (skel : DagProofSkel)
      (domIdx codIdx lhsIdx rhsIdx : Nat)
      (dom cod : RawOb) (lhs rhs : RawMor)
      (hWf : WfProof raw dom cod lhs rhs) (hPure : raw.isPure = true)

private def getObRaw? (arr : Array CheckedEntry) (idx : Nat) : Option RawOb :=
  match arrGet? arr idx with
  | some (.ob raw _ _ _) => some raw
  | some (.mor ..) | some (.proof ..) | none => none

private def getMorRaw? (arr : Array CheckedEntry) (idx : Nat) : Option RawMor :=
  match arrGet? arr idx with
  | some (.mor raw _ _ _ _ _ _ _) => some raw
  | some (.ob ..) | some (.proof ..) | none => none

private def getProofRaw? (arr : Array CheckedEntry) (idx : Nat) : Option RawProof :=
  match arrGet? arr idx with
  | some (.proof raw ..) => some raw
  | some (.ob ..) | some (.mor ..) | none => none

private def decodeDagOb (arr : Array CheckedEntry) : DagOb → Option RawOb
  | .top => some .top
  | .nat => some .nat
  | .omega => some .omega
  | .exp yIdx xIdx =>
    match getObRaw? arr yIdx, getObRaw? arr xIdx with
    | some Y, some X => some (.exp Y X)
    | _, _ => none
  | .fib xIdx yIdx sIdx fIdx gIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getObRaw? arr sIdx,
          getMorRaw? arr fIdx, getMorRaw? arr gIdx with
    | some X, some Y, some S, some f, some g => some (.fib X Y S f g)
    | _, _, _, _, _ => none

private def decodeDagMor (arr : Array CheckedEntry) : DagMor → Option RawMor
  | .id xIdx =>
    match getObRaw? arr xIdx with
    | some X => some (.id X)
    | none => none
  | .comp xIdx yIdx zIdx fIdx gIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getObRaw? arr zIdx,
          getMorRaw? arr fIdx, getMorRaw? arr gIdx with
    | some X, some Y, some Z, some f, some g => some (.comp X Y Z f g)
    | _, _, _, _, _ => none
  | .bang xIdx =>
    match getObRaw? arr xIdx with
    | some X => some (.bang X)
    | none => none
  | .pi1 xIdx yIdx sIdx fIdx gIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getObRaw? arr sIdx,
          getMorRaw? arr fIdx, getMorRaw? arr gIdx with
    | some X, some Y, some S, some f, some g => some (.pi1 X Y S f g)
    | _, _, _, _, _ => none
  | .pi2 xIdx yIdx sIdx fIdx gIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getObRaw? arr sIdx,
          getMorRaw? arr fIdx, getMorRaw? arr gIdx with
    | some X, some Y, some S, some f, some g => some (.pi2 X Y S f g)
    | _, _, _, _, _ => none
  | .fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getObRaw? arr sIdx, getObRaw? arr zIdx,
          getMorRaw? arr fIdx, getMorRaw? arr gIdx, getMorRaw? arr uIdx, getMorRaw? arr vIdx,
          getProofRaw? arr pIdx with
    | some X, some Y, some S, some Z, some f, some g, some u, some v, some p =>
      some (.fib X Y S Z f g u v p)
    | _, _, _, _, _, _, _, _, _ => none
  | .eval xIdx yIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx with
    | some X, some Y => some (.eval X Y)
    | _, _ => none
  | .curry xIdx yIdx zIdx fIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getObRaw? arr zIdx, getMorRaw? arr fIdx with
    | some X, some Y, some Z, some f => some (.curry X Y Z f)
    | _, _, _, _ => none
  | .zero => some .zero
  | .suc => some .suc
  | .natRec xIdx zIdx sIdx =>
    match getObRaw? arr xIdx, getMorRaw? arr zIdx, getMorRaw? arr sIdx with
    | some X, some z, some s => some (.natRec X z s)
    | _, _, _ => none
  | .true => some .true
  | .chi xIdx yIdx fIdx mIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getMorRaw? arr fIdx, getProofRaw? arr mIdx with
    | some X, some Y, some f, some m => some (.chi X Y f m)
    | _, _, _, _ => none
  | .omega xIdx yIdx fIdx mIdx =>
    match getObRaw? arr xIdx, getObRaw? arr yIdx, getMorRaw? arr fIdx, getProofRaw? arr mIdx with
    | some X, some Y, some f, some m => some (.omega X Y f m)
    | _, _, _, _ => none
  | .im eIdx bIdx pIdx =>
    match getObRaw? arr eIdx, getObRaw? arr bIdx, getMorRaw? arr pIdx with
    | some E, some B, some p => some (.im E B p)
    | _, _, _ => none
  | .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx =>
    match getObRaw? arr pIdx, getObRaw? arr eIdx, getObRaw? arr bIdx, getObRaw? arr zIdx,
          getMorRaw? arr prIdx, getMorRaw? arr fIdx, getProofRaw? arr hIdx with
    | some P, some E, some B, some Z, some pr, some f, some h =>
      some (.imDescParam P E B Z pr f h)
    | _, _, _, _, _, _, _ => none

private def bOpt {α β : Type} (o : Option α) (k : α → Option β) : Option β :=
  match o with
  | some a => k a
  | none => none

private theorem bOpt_mono {α β : Type} {o1 o2 : Option α} {k1 k2 : α → Option β} {y : β}
    (ho : ∀ x, o1 = some x → o2 = some x)
    (hk : ∀ x, k1 x = some y → k2 x = some y)
    (h : bOpt o1 k1 = some y) : bOpt o2 k2 = some y := by
  cases o1 with
  | none => cases h
  | some x =>
    dsimp only [bOpt] at h ⊢
    rw [ho x rfl]
    exact hk x h

private def decodeProofWith
    (getOb : Nat → Option RawOb) (getMor : Nat → Option RawMor)
    (getPr : Nat → Option RawProof) : DagProofSkel → Option RawProof
  | .refl xIdx yIdx fIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      some (.refl X Y f)
  | .sym xIdx yIdx fIdx gIdx pIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      bOpt (getMor gIdx) fun g => bOpt (getPr pIdx) fun p =>
        some (.sym X Y f g p)
  | .trans xIdx yIdx fIdx gIdx hIdx pIdx qIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      bOpt (getMor gIdx) fun g => bOpt (getMor hIdx) fun h =>
        bOpt (getPr pIdx) fun p => bOpt (getPr qIdx) fun q =>
          some (.trans X Y f g h p q)
  | .cong xIdx yIdx zIdx f1Idx f2Idx g1Idx g2Idx pIdx qIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb zIdx) fun Z =>
      bOpt (getMor f1Idx) fun f1 => bOpt (getMor f2Idx) fun f2 =>
        bOpt (getMor g1Idx) fun g1 => bOpt (getMor g2Idx) fun g2 =>
          bOpt (getPr pIdx) fun p => bOpt (getPr qIdx) fun q =>
            some (.cong X Y Z f1 f2 g1 g2 p q)
  | .ass xIdx yIdx zIdx uIdx fIdx gIdx hIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb zIdx) fun Z =>
      bOpt (getOb uIdx) fun U => bOpt (getMor fIdx) fun f =>
        bOpt (getMor gIdx) fun g => bOpt (getMor hIdx) fun h =>
          some (.ass X Y Z U f g h)
  | .leftId xIdx yIdx fIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      some (.leftId X Y f)
  | .rightId xIdx yIdx fIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      some (.rightId X Y f)
  | .term xIdx fIdx gIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getMor fIdx) fun f => bOpt (getMor gIdx) fun g =>
      some (.term X f g)
  | .pi1Pi2 xIdx yIdx sIdx fIdx gIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb sIdx) fun S =>
      bOpt (getMor fIdx) fun f => bOpt (getMor gIdx) fun g =>
        some (.pi1Pi2 X Y S f g)
  | .fib1 xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb sIdx) fun S =>
      bOpt (getOb zIdx) fun Z => bOpt (getMor fIdx) fun f =>
        bOpt (getMor gIdx) fun g => bOpt (getMor uIdx) fun u =>
          bOpt (getMor vIdx) fun v => bOpt (getPr pIdx) fun p =>
            some (.fib1 X Y S Z f g u v p)
  | .fib2 xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb sIdx) fun S =>
      bOpt (getOb zIdx) fun Z => bOpt (getMor fIdx) fun f =>
        bOpt (getMor gIdx) fun g => bOpt (getMor uIdx) fun u =>
          bOpt (getMor vIdx) fun v => bOpt (getPr pIdx) fun p =>
            some (.fib2 X Y S Z f g u v p)
  | .fibUnique xIdx yIdx sIdx zIdx fIdx gIdx aIdx bIdx p1Idx p2Idx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb sIdx) fun S =>
      bOpt (getOb zIdx) fun Z => bOpt (getMor fIdx) fun f =>
        bOpt (getMor gIdx) fun g => bOpt (getMor aIdx) fun a =>
          bOpt (getMor bIdx) fun b => bOpt (getPr p1Idx) fun p1 =>
            bOpt (getPr p2Idx) fun p2 =>
              some (.fibUnique X Y S Z f g a b p1 p2)
  | .curryEval xIdx yIdx zIdx fIdx qIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb zIdx) fun Z =>
      bOpt (getMor fIdx) fun f => bOpt (getPr qIdx) fun q =>
        some (.curryEval X Y Z f q)
  | .curryUnique xIdx yIdx zIdx fIdx gIdx qIdx pIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getOb zIdx) fun Z =>
      bOpt (getMor fIdx) fun f => bOpt (getMor gIdx) fun g =>
        bOpt (getPr qIdx) fun q => bOpt (getPr pIdx) fun p =>
          some (.curryUnique X Y Z f g q p)
  | .recZ xIdx zIdx sIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getMor zIdx) fun z => bOpt (getMor sIdx) fun s =>
      some (.recZ X z s)
  | .recS xIdx zIdx sIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getMor zIdx) fun z => bOpt (getMor sIdx) fun s =>
      some (.recS X z s)
  | .recUnique xIdx zIdx sIdx fIdx pzIdx psIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getMor zIdx) fun z => bOpt (getMor sIdx) fun s =>
      bOpt (getMor fIdx) fun f => bOpt (getPr pzIdx) fun pz =>
        bOpt (getPr psIdx) fun ps =>
          some (.recUnique X z s f pz ps)
  | .chiComm xIdx yIdx fIdx mIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      bOpt (getPr mIdx) fun m =>
        some (.chiComm X Y f m)
  | .omegaFactor xIdx yIdx fIdx mIdx =>
    bOpt (getOb xIdx) fun X => bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f =>
      bOpt (getPr mIdx) fun m =>
        some (.omegaFactor X Y f m)
  | .chiUnique yIdx fIdx gIdx uIdx vIdx p1Idx p2Idx =>
    bOpt (getOb yIdx) fun Y => bOpt (getMor fIdx) fun f => bOpt (getMor gIdx) fun g =>
      bOpt (getMor uIdx) fun u => bOpt (getMor vIdx) fun v =>
        bOpt (getPr p1Idx) fun p1 => bOpt (getPr p2Idx) fun p2 =>
          some (.chiUnique Y f g u v p1 p2)
  | .imIntro eIdx bIdx pIdx =>
    bOpt (getOb eIdx) fun E => bOpt (getOb bIdx) fun B => bOpt (getMor pIdx) fun p =>
      some (.imIntro E B p)
  | .imElim eIdx bIdx pIdx psiIdx hIdx =>
    bOpt (getOb eIdx) fun E => bOpt (getOb bIdx) fun B => bOpt (getMor pIdx) fun p =>
      bOpt (getMor psiIdx) fun psi => bOpt (getPr hIdx) fun h =>
        some (.imElim E B p psi h)
  | .imElimParam pObIdx eIdx bIdx prIdx rhoIdx hIdx =>
    bOpt (getOb pObIdx) fun P => bOpt (getOb eIdx) fun E => bOpt (getOb bIdx) fun B =>
      bOpt (getMor prIdx) fun pr => bOpt (getMor rhoIdx) fun rho =>
        bOpt (getPr hIdx) fun h =>
          some (.imElimParam P E B pr rho h)
  | .imDescParamBeta pObIdx eIdx bIdx zIdx prIdx fIdx hRespIdx =>
    bOpt (getOb pObIdx) fun P => bOpt (getOb eIdx) fun E => bOpt (getOb bIdx) fun B =>
      bOpt (getOb zIdx) fun Z => bOpt (getMor prIdx) fun pr =>
        bOpt (getMor fIdx) fun f => bOpt (getPr hRespIdx) fun hResp =>
          some (.imDescParamBeta P E B Z pr f hResp)
  | .diagElim gIdx xIdx mIdx tIdx uIdx hIdx =>
    bOpt (getOb gIdx) fun G => bOpt (getOb xIdx) fun X => bOpt (getPr mIdx) fun m =>
      bOpt (getMor tIdx) fun t => bOpt (getMor uIdx) fun u => bOpt (getPr hIdx) fun h =>
        some (.diagElim G X m t u h)

private def decodeDagProof (arr : Array CheckedEntry) (s : DagProofSkel) : Option RawProof :=
  decodeProofWith (getObRaw? arr) (getMorRaw? arr) (getProofRaw? arr) s

private def EntryConsistent (arr : Array CheckedEntry) : CheckedEntry → Prop
  | .ob raw skel _ _ => decodeDagOb arr skel = some raw
  | .mor raw skel domIdx codIdx dom cod _ _ =>
    getObRaw? arr domIdx = some dom ∧
    getObRaw? arr codIdx = some cod ∧
    decodeDagMor arr skel = some raw
  | .proof raw skel domIdx codIdx lhsIdx rhsIdx dom cod lhs rhs _ _ =>
    getObRaw? arr domIdx = some dom ∧
    getObRaw? arr codIdx = some cod ∧
    getMorRaw? arr lhsIdx = some lhs ∧
    getMorRaw? arr rhsIdx = some rhs ∧
    decodeDagProof arr skel = some raw

private def DagConsistent (arr : Array CheckedEntry) : Prop :=
  ∀ (i : Nat) (e : CheckedEntry), arrGet? arr i = some e → EntryConsistent arr e

private structure CheckedDag : Type where
  arr   : Array CheckedEntry
  hCons : DagConsistent arr

private theorem getObRaw?_push_of_some {arr : Array CheckedEntry} {x : CheckedEntry}
    {i : Nat} {r : RawOb} (h : getObRaw? arr i = some r) :
    getObRaw? (arr.push x) i = some r := by
  unfold getObRaw? at h ⊢
  cases hget : arrGet? arr i with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h
    rw [arrGet?_push_of_some arr x i e hget]
    exact h

private theorem getMorRaw?_push_of_some {arr : Array CheckedEntry} {x : CheckedEntry}
    {i : Nat} {r : RawMor} (h : getMorRaw? arr i = some r) :
    getMorRaw? (arr.push x) i = some r := by
  unfold getMorRaw? at h ⊢
  cases hget : arrGet? arr i with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h
    rw [arrGet?_push_of_some arr x i e hget]
    exact h

private theorem getProofRaw?_push_of_some {arr : Array CheckedEntry} {x : CheckedEntry}
    {i : Nat} {r : RawProof} (h : getProofRaw? arr i = some r) :
    getProofRaw? (arr.push x) i = some r := by
  unfold getProofRaw? at h ⊢
  cases hget : arrGet? arr i with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h
    rw [arrGet?_push_of_some arr x i e hget]
    exact h

private theorem decodeDagOb_push_of_some {arr : Array CheckedEntry} {x : CheckedEntry} :
    ∀ {s : DagOb} {r : RawOb}, decodeDagOb arr s = some r → decodeDagOb (arr.push x) s = some r
  | .top, _, h => h
  | .nat, _, h => h
  | .omega, _, h => h
  | .exp yIdx xIdx, _, h => by
    dsimp only [decodeDagOb] at h ⊢
    cases hy : getObRaw? arr yIdx with
    | none => rw [hy] at h; cases h
    | some Y =>
      cases hx : getObRaw? arr xIdx with
      | none => rw [hy, hx] at h; cases h
      | some X =>
        rw [hy, hx] at h
        rw [getObRaw?_push_of_some hy, getObRaw?_push_of_some hx]
        exact h
  | .fib xIdx yIdx sIdx fIdx gIdx, _, h => by
    dsimp only [decodeDagOb] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hs : getObRaw? arr sIdx with
        | none => rw [hx, hy, hs] at h; cases h
        | some S =>
          cases hf : getMorRaw? arr fIdx with
          | none => rw [hx, hy, hs, hf] at h; cases h
          | some f =>
            cases hg : getMorRaw? arr gIdx with
            | none => rw [hx, hy, hs, hf, hg] at h; cases h
            | some g =>
              rw [hx, hy, hs, hf, hg] at h
              rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
                getObRaw?_push_of_some hs, getMorRaw?_push_of_some hf,
                getMorRaw?_push_of_some hg]
              exact h

private theorem decodeDagMor_push_of_some {arr : Array CheckedEntry} {x : CheckedEntry} :
    ∀ {s : DagMor} {r : RawMor}, decodeDagMor arr s = some r → decodeDagMor (arr.push x) s = some r
  | .id xIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X => rw [hx] at h; rw [getObRaw?_push_of_some hx]; exact h
  | .comp xIdx yIdx zIdx fIdx gIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hz : getObRaw? arr zIdx with
        | none => rw [hx, hy, hz] at h; cases h
        | some Z =>
          cases hf : getMorRaw? arr fIdx with
          | none => rw [hx, hy, hz, hf] at h; cases h
          | some f =>
            cases hg : getMorRaw? arr gIdx with
            | none => rw [hx, hy, hz, hf, hg] at h; cases h
            | some g =>
              rw [hx, hy, hz, hf, hg] at h
              rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
                getObRaw?_push_of_some hz, getMorRaw?_push_of_some hf,
                getMorRaw?_push_of_some hg]
              exact h
  | .bang xIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X => rw [hx] at h; rw [getObRaw?_push_of_some hx]; exact h
  | .pi1 xIdx yIdx sIdx fIdx gIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hs : getObRaw? arr sIdx with
        | none => rw [hx, hy, hs] at h; cases h
        | some S =>
          cases hf : getMorRaw? arr fIdx with
          | none => rw [hx, hy, hs, hf] at h; cases h
          | some f =>
            cases hg : getMorRaw? arr gIdx with
            | none => rw [hx, hy, hs, hf, hg] at h; cases h
            | some g =>
              rw [hx, hy, hs, hf, hg] at h
              rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
                getObRaw?_push_of_some hs, getMorRaw?_push_of_some hf,
                getMorRaw?_push_of_some hg]
              exact h
  | .pi2 xIdx yIdx sIdx fIdx gIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hs : getObRaw? arr sIdx with
        | none => rw [hx, hy, hs] at h; cases h
        | some S =>
          cases hf : getMorRaw? arr fIdx with
          | none => rw [hx, hy, hs, hf] at h; cases h
          | some f =>
            cases hg : getMorRaw? arr gIdx with
            | none => rw [hx, hy, hs, hf, hg] at h; cases h
            | some g =>
              rw [hx, hy, hs, hf, hg] at h
              rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
                getObRaw?_push_of_some hs, getMorRaw?_push_of_some hf,
                getMorRaw?_push_of_some hg]
              exact h
  | .fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hs : getObRaw? arr sIdx with
        | none => rw [hx, hy, hs] at h; cases h
        | some S =>
          cases hz : getObRaw? arr zIdx with
          | none => rw [hx, hy, hs, hz] at h; cases h
          | some Z =>
            cases hf : getMorRaw? arr fIdx with
            | none => rw [hx, hy, hs, hz, hf] at h; cases h
            | some f =>
              cases hg : getMorRaw? arr gIdx with
              | none => rw [hx, hy, hs, hz, hf, hg] at h; cases h
              | some g =>
                cases hu : getMorRaw? arr uIdx with
                | none => rw [hx, hy, hs, hz, hf, hg, hu] at h; cases h
                | some u =>
                  cases hv : getMorRaw? arr vIdx with
                  | none => rw [hx, hy, hs, hz, hf, hg, hu, hv] at h; cases h
                  | some v =>
                    cases hp : getProofRaw? arr pIdx with
                    | none => rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at h; cases h
                    | some p =>
                      rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at h
                      rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
                        getObRaw?_push_of_some hs, getObRaw?_push_of_some hz,
                        getMorRaw?_push_of_some hf, getMorRaw?_push_of_some hg,
                        getMorRaw?_push_of_some hu, getMorRaw?_push_of_some hv,
                        getProofRaw?_push_of_some hp]
                      exact h
  | .eval xIdx yIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        rw [hx, hy] at h
        rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy]
        exact h
  | .curry xIdx yIdx zIdx fIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hz : getObRaw? arr zIdx with
        | none => rw [hx, hy, hz] at h; cases h
        | some Z =>
          cases hf : getMorRaw? arr fIdx with
          | none => rw [hx, hy, hz, hf] at h; cases h
          | some f =>
            rw [hx, hy, hz, hf] at h
            rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
              getObRaw?_push_of_some hz, getMorRaw?_push_of_some hf]
            exact h
  | .zero, _, h => h
  | .suc, _, h => h
  | .natRec xIdx zIdx sIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hz : getMorRaw? arr zIdx with
      | none => rw [hx, hz] at h; cases h
      | some z =>
        cases hs : getMorRaw? arr sIdx with
        | none => rw [hx, hz, hs] at h; cases h
        | some s =>
          rw [hx, hz, hs] at h
          rw [getObRaw?_push_of_some hx, getMorRaw?_push_of_some hz,
            getMorRaw?_push_of_some hs]
          exact h
  | .true, _, h => h
  | .chi xIdx yIdx fIdx mIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hf : getMorRaw? arr fIdx with
        | none => rw [hx, hy, hf] at h; cases h
        | some f =>
          cases hm : getProofRaw? arr mIdx with
          | none => rw [hx, hy, hf, hm] at h; cases h
          | some m =>
            rw [hx, hy, hf, hm] at h
            rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
              getMorRaw?_push_of_some hf, getProofRaw?_push_of_some hm]
            exact h
  | .omega xIdx yIdx fIdx mIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hx : getObRaw? arr xIdx with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : getObRaw? arr yIdx with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hf : getMorRaw? arr fIdx with
        | none => rw [hx, hy, hf] at h; cases h
        | some f =>
          cases hm : getProofRaw? arr mIdx with
          | none => rw [hx, hy, hf, hm] at h; cases h
          | some m =>
            rw [hx, hy, hf, hm] at h
            rw [getObRaw?_push_of_some hx, getObRaw?_push_of_some hy,
              getMorRaw?_push_of_some hf, getProofRaw?_push_of_some hm]
            exact h
  | .im eIdx bIdx pIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases he : getObRaw? arr eIdx with
    | none => rw [he] at h; cases h
    | some E =>
      cases hb : getObRaw? arr bIdx with
      | none => rw [he, hb] at h; cases h
      | some B =>
        cases hp : getMorRaw? arr pIdx with
        | none => rw [he, hb, hp] at h; cases h
        | some p =>
          rw [he, hb, hp] at h
          rw [getObRaw?_push_of_some he, getObRaw?_push_of_some hb,
            getMorRaw?_push_of_some hp]
          exact h
  | .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx, _, h => by
    dsimp only [decodeDagMor] at h ⊢
    cases hp : getObRaw? arr pIdx with
    | none => rw [hp] at h; cases h
    | some P =>
      cases he : getObRaw? arr eIdx with
      | none => rw [hp, he] at h; cases h
      | some E =>
        cases hb : getObRaw? arr bIdx with
        | none => rw [hp, he, hb] at h; cases h
        | some B =>
          cases hz : getObRaw? arr zIdx with
          | none => rw [hp, he, hb, hz] at h; cases h
          | some Z =>
            cases hpr : getMorRaw? arr prIdx with
            | none => rw [hp, he, hb, hz, hpr] at h; cases h
            | some pr =>
              cases hf : getMorRaw? arr fIdx with
              | none => rw [hp, he, hb, hz, hpr, hf] at h; cases h
              | some f =>
                cases hh : getProofRaw? arr hIdx with
                | none => rw [hp, he, hb, hz, hpr, hf, hh] at h; cases h
                | some hRaw =>
                  rw [hp, he, hb, hz, hpr, hf, hh] at h
                  rw [getObRaw?_push_of_some hp, getObRaw?_push_of_some he,
                    getObRaw?_push_of_some hb, getObRaw?_push_of_some hz,
                    getMorRaw?_push_of_some hpr, getMorRaw?_push_of_some hf,
                    getProofRaw?_push_of_some hh]
                  exact h

private theorem decodeProofWith_mono
    {gO1 gO2 : Nat → Option RawOb} {gM1 gM2 : Nat → Option RawMor} {gP1 gP2 : Nat → Option RawProof}
    (hO : ∀ i r, gO1 i = some r → gO2 i = some r)
    (hM : ∀ i r, gM1 i = some r → gM2 i = some r)
    (hP : ∀ i r, gP1 i = some r → gP2 i = some r) :
    ∀ {s : DagProofSkel} {raw : RawProof},
      decodeProofWith gO1 gM1 gP1 s = some raw →
      decodeProofWith gO2 gM2 gP2 s = some raw
  | .refl _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .sym _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h))))) h
  | .trans _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ =>
        bOpt_mono (hP _) (fun _ h => h))))))) h
  | .cong _ _ _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
        bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ => bOpt_mono (hP _) (fun _ h => h))))))))) h
  | .ass _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
        bOpt_mono (hM _) (fun _ h => h))))))) h
  | .leftId _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .rightId _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .term _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .pi1Pi2 _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ h => h))))) h
  | .fib1 _ _ _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
        bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h))))))))) h
  | .fib2 _ _ _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
        bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h))))))))) h
  | .fibUnique _ _ _ _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
        bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ =>
          bOpt_mono (hP _) (fun _ h => h)))))))))) h
  | .curryEval _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h))))) h
  | .curryUnique _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ =>
        bOpt_mono (hP _) (fun _ h => h))))))) h
  | .recZ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .recS _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .recUnique _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ => bOpt_mono (hP _) (fun _ h => h)))))) h
  | .chiComm _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hP _) (fun _ h => h)))) h
  | .omegaFactor _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hP _) (fun _ h => h)))) h
  | .chiUnique _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ =>
        bOpt_mono (hP _) (fun _ h => h))))))) h
  | .imIntro _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ h => h))) h
  | .imElim _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h))))) h
  | .imElimParam _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h)))))) h
  | .imDescParamBeta _ _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ =>
      bOpt_mono (hO _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ =>
        bOpt_mono (hP _) (fun _ h => h))))))) h
  | .diagElim _ _ _ _ _ _, _, h =>
    bOpt_mono (hO _) (fun _ => bOpt_mono (hO _) (fun _ => bOpt_mono (hP _) (fun _ =>
      bOpt_mono (hM _) (fun _ => bOpt_mono (hM _) (fun _ => bOpt_mono (hP _) (fun _ h => h)))))) h

private theorem decodeDagProof_push_of_some {arr : Array CheckedEntry} {x : CheckedEntry}
    {s : DagProofSkel} {r : RawProof}
    (h : decodeDagProof arr s = some r) : decodeDagProof (arr.push x) s = some r :=
  decodeProofWith_mono
    (fun _ _ hi => getObRaw?_push_of_some hi)
    (fun _ _ hi => getMorRaw?_push_of_some hi)
    (fun _ _ hi => getProofRaw?_push_of_some hi) h

private theorem entryConsistent_push (arr : Array CheckedEntry) (x e : CheckedEntry)
    (he : EntryConsistent arr e) : EntryConsistent (arr.push x) e := by
  cases e with
  | ob _ _ _ _ => exact decodeDagOb_push_of_some he
  | mor _ _ _ _ _ _ _ _ =>
    exact ⟨getObRaw?_push_of_some he.1, getObRaw?_push_of_some he.2.1, decodeDagMor_push_of_some he.2.2⟩
  | proof _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨getObRaw?_push_of_some he.1, getObRaw?_push_of_some he.2.1,
      getMorRaw?_push_of_some he.2.2.1, getMorRaw?_push_of_some he.2.2.2.1,
      decodeDagProof_push_of_some he.2.2.2.2⟩

private def CheckedDag.push (st : CheckedDag) (e : CheckedEntry)
    (he : EntryConsistent st.arr e) : CheckedDag :=
  { arr := st.arr.push e
    hCons := fun i e' hget =>
      match arrGet?_push_cases st.arr e i e' hget with
      | .inl hEq => hEq ▸ entryConsistent_push st.arr e e he
      | .inr hOld => entryConsistent_push st.arr e e' (st.hCons i e' hOld) }

-- Typed cell structures tying raw objects/morphisms/proofs to array invariants

private structure ObCell (arr : Array CheckedEntry) (idx : Nat) where
  raw   : RawOb
  skel  : DagOb
  hWf   : WfOb raw
  hPure : raw.isPure = true
  hGet  : getObRaw? arr idx = some raw
  hSkel : decodeDagOb arr skel = some raw

private structure MorCell (arr : Array CheckedEntry) (idx : Nat) where
  raw    : RawMor
  skel   : DagMor
  domIdx : Nat
  codIdx : Nat
  dom    : RawOb
  cod    : RawOb
  hWf    : WfMor raw dom cod
  hPure  : raw.isPure = true
  hEntry : arrGet? arr idx = some (.mor raw skel domIdx codIdx dom cod hWf hPure)
  hGet   : getMorRaw? arr idx = some raw
  hDom   : getObRaw? arr domIdx = some dom
  hCod   : getObRaw? arr codIdx = some cod
  hSkel  : decodeDagMor arr skel = some raw

private structure ProofCell (arr : Array CheckedEntry) (idx : Nat) where
  raw    : RawProof
  skel   : DagProofSkel
  domIdx : Nat
  codIdx : Nat
  lhsIdx : Nat
  rhsIdx : Nat
  dom    : RawOb
  cod    : RawOb
  lhs    : RawMor
  rhs    : RawMor
  hWf    : WfProof raw dom cod lhs rhs
  hPure  : raw.isPure = true
  hGet   : getProofRaw? arr idx = some raw
  hDom   : getObRaw? arr domIdx = some dom
  hCod   : getObRaw? arr codIdx = some cod
  hLhs   : getMorRaw? arr lhsIdx = some lhs
  hRhs   : getMorRaw? arr rhsIdx = some rhs
  hSkel  : decodeDagProof arr skel = some raw

private def getObCell (st : CheckedDag) (idx : Nat) : Option (ObCell st.arr idx) :=
  match hget : arrGet? st.arr idx with
  | some (.ob raw skel hWf hPure) =>
    some ⟨raw, skel, hWf, hPure, by unfold getObRaw?; rw [hget], st.hCons idx _ hget⟩
  | some (.mor ..) | some (.proof ..) | none => none

private def getMorCell (st : CheckedDag) (idx : Nat) : Option (MorCell st.arr idx) :=
  match hget : arrGet? st.arr idx with
  | some (.mor raw skel domIdx codIdx dom cod hWf hPure) =>
    let hc := st.hCons idx _ hget
    some ⟨raw, skel, domIdx, codIdx, dom, cod, hWf, hPure, hget,
      by unfold getMorRaw?; rw [hget], hc.1, hc.2.1, hc.2.2⟩
  | some (.ob ..) | some (.proof ..) | none => none

private def getProofCell (st : CheckedDag) (idx : Nat) : Option (ProofCell st.arr idx) :=
  match hget : arrGet? st.arr idx with
  | some (.proof raw skel domIdx codIdx lhsIdx rhsIdx dom cod lhs rhs hWf hPure) =>
    let hc := st.hCons idx _ hget
    some ⟨raw, skel, domIdx, codIdx, lhsIdx, rhsIdx, dom, cod, lhs, rhs, hWf, hPure,
      by unfold getProofRaw?; rw [hget], hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  | some (.ob ..) | some (.mor ..) | none => none

private theorem ob_eq_of_getObRaw {arr : Array CheckedEntry} {idx : Nat} {a b : RawOb}
    (ha : getObRaw? arr idx = some a) (hb : getObRaw? arr idx = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

private theorem mor_eq_of_getMorRaw {arr : Array CheckedEntry} {idx : Nat} {a b : RawMor}
    (ha : getMorRaw? arr idx = some a) (hb : getMorRaw? arr idx = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

private theorem morDom_eq {arr : Array CheckedEntry} {mIdx xIdx : Nat}
    (cm : MorCell arr mIdx) (cx : ObCell arr xIdx) (h : cm.domIdx = xIdx) :
    cm.dom = cx.raw :=
  ob_eq_of_getObRaw (h ▸ cm.hDom) cx.hGet

private theorem morCod_eq {arr : Array CheckedEntry} {mIdx xIdx : Nat}
    (cm : MorCell arr mIdx) (cx : ObCell arr xIdx) (h : cm.codIdx = xIdx) :
    cm.cod = cx.raw :=
  ob_eq_of_getObRaw (h ▸ cm.hCod) cx.hGet

private theorem proofDom_eq {arr : Array CheckedEntry} {pIdx xIdx : Nat}
    (cp : ProofCell arr pIdx) (cx : ObCell arr xIdx) (h : cp.domIdx = xIdx) :
    cp.dom = cx.raw :=
  ob_eq_of_getObRaw (h ▸ cp.hDom) cx.hGet

private theorem proofCod_eq {arr : Array CheckedEntry} {pIdx xIdx : Nat}
    (cp : ProofCell arr pIdx) (cx : ObCell arr xIdx) (h : cp.codIdx = xIdx) :
    cp.cod = cx.raw :=
  ob_eq_of_getObRaw (h ▸ cp.hCod) cx.hGet

private theorem proofLhs_eq {arr : Array CheckedEntry} {pIdx mIdx : Nat}
    (cp : ProofCell arr pIdx) (cm : MorCell arr mIdx) (h : cp.lhsIdx = mIdx) :
    cp.lhs = cm.raw :=
  mor_eq_of_getMorRaw (h ▸ cp.hLhs) cm.hGet

private theorem proofRhs_eq {arr : Array CheckedEntry} {pIdx mIdx : Nat}
    (cp : ProofCell arr pIdx) (cm : MorCell arr mIdx) (h : cp.rhsIdx = mIdx) :
    cp.rhs = cm.raw :=
  mor_eq_of_getMorRaw (h ▸ cp.hRhs) cm.hGet

private theorem obCell_eq {arr : Array CheckedEntry} {i j : Nat}
    (ci : ObCell arr i) (cj : ObCell arr j) (h : i = j) : ci.raw = cj.raw := by
  subst h; exact ob_eq_of_getObRaw ci.hGet cj.hGet

private theorem morCell_eq {arr : Array CheckedEntry} {i j : Nat}
    (ci : MorCell arr i) (cj : MorCell arr j) (h : i = j) : ci.raw = cj.raw := by
  subst h; exact mor_eq_of_getMorRaw ci.hGet cj.hGet

private theorem proofCell_eq {arr : Array CheckedEntry} {i j : Nat}
    (ci : ProofCell arr i) (cj : ProofCell arr j) (h : i = j) : ci.raw = cj.raw := by
  subst h; exact Option.some.inj (ci.hGet.symm.trans cj.hGet)

private theorem wfMor_cast_endpoints {f : RawMor} {X₁ X₂ Y₁ Y₂ : RawOb}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (h : WfMor f X₁ Y₁) : WfMor f X₂ Y₂ := by
  subst hx; subst hy; exact h

private theorem wfProof_cast_endpoints {p : RawProof} {X₁ X₂ Y₁ Y₂ : RawOb} {l₁ l₂ r₁ r₂ : RawMor}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (h : WfProof p X₁ Y₁ l₁ r₁) : WfProof p X₂ Y₂ l₂ r₂ := by
  subst hx; subst hy; subst hl; subst hr; exact h

private theorem wfMor_cast_raw {f₁ f₂ : RawMor} {X Y : RawOb}
    (hf : f₁ = f₂) (h : WfMor f₁ X Y) : WfMor f₂ X Y := by
  subst hf; exact h

private theorem wfMor_comp_endpoints {X Y Z D C : RawOb} {f g : RawMor}
    (h : WfMor (.comp X Y Z f g) D C) :
    D = X ∧ C = Z ∧ WfMor f Y Z ∧ WfMor g X Y := by
  cases h
  exact ⟨rfl, rfl, ‹_›, ‹_›⟩

-- Shallow O(1) structural matchers

private def matchTopOb (st : CheckedDag) (idx : Nat) :
    Option (Σ c : ObCell st.arr idx, PLift (c.raw = .top)) :=
  match getObCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .top =>
      let hd : decodeDagOb st.arr .top = some c.raw := hsk ▸ c.hSkel
      some ⟨c, ⟨Option.some.inj hd.symm⟩⟩
    | .fib .. | .exp .. | .nat | .omega => none

private def matchNatOb (st : CheckedDag) (idx : Nat) :
    Option (Σ c : ObCell st.arr idx, PLift (c.raw = .nat)) :=
  match getObCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .nat =>
      let hd : decodeDagOb st.arr .nat = some c.raw := hsk ▸ c.hSkel
      some ⟨c, ⟨Option.some.inj hd.symm⟩⟩
    | .top | .fib .. | .exp .. | .omega => none

private def matchOmegaOb (st : CheckedDag) (idx : Nat) :
    Option (Σ c : ObCell st.arr idx, PLift (c.raw = .omega)) :=
  match getObCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .omega =>
      let hd : decodeDagOb st.arr .omega = some c.raw := hsk ▸ c.hSkel
      some ⟨c, ⟨Option.some.inj hd.symm⟩⟩
    | .top | .fib .. | .exp .. | .nat => none

private structure MatchedFibOb (arr : Array CheckedEntry) (idx : Nat) where
  c    : ObCell arr idx
  xIdx : Nat
  yIdx : Nat
  sIdx : Nat
  fIdx : Nat
  gIdx : Nat
  cx   : ObCell arr xIdx
  cy   : ObCell arr yIdx
  cs   : ObCell arr sIdx
  cf   : MorCell arr fIdx
  cg   : MorCell arr gIdx
  hEq  : c.raw = .fib cx.raw cy.raw cs.raw cf.raw cg.raw

private def matchFibOb (st : CheckedDag) (idx : Nat) : Option (MatchedFibOb st.arr idx) :=
  match getObCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .fib xIdx yIdx sIdx fIdx gIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st sIdx,
            getMorCell st fIdx, getMorCell st gIdx with
      | some cx, some cy, some cs, some cf, some cg =>
        let hd : decodeDagOb st.arr (.fib xIdx yIdx sIdx fIdx gIdx) = some c.raw := hsk ▸ c.hSkel
        let hEq : c.raw = .fib cx.raw cy.raw cs.raw cf.raw cg.raw := by
          dsimp only [decodeDagOb] at hd
          rw [cx.hGet, cy.hGet, cs.hGet, cf.hGet, cg.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨c, xIdx, yIdx, sIdx, fIdx, gIdx, cx, cy, cs, cf, cg, hEq⟩
      | _, _, _, _, _ => none
    | .top | .exp .. | .nat | .omega => none

private structure MatchedCompMor (arr : Array CheckedEntry) (idx : Nat) where
  c    : MorCell arr idx
  xIdx : Nat
  yIdx : Nat
  zIdx : Nat
  fIdx : Nat
  gIdx : Nat
  cx   : ObCell arr xIdx
  cy   : ObCell arr yIdx
  cz   : ObCell arr zIdx
  cf   : MorCell arr fIdx
  cg   : MorCell arr gIdx
  hEq  : c.raw = .comp cx.raw cy.raw cz.raw cf.raw cg.raw

private def matchCompMor (st : CheckedDag) (idx : Nat) : Option (MatchedCompMor st.arr idx) :=
  match getMorCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .comp xIdx yIdx zIdx fIdx gIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st zIdx,
            getMorCell st fIdx, getMorCell st gIdx with
      | some cx, some cy, some cz, some cf, some cg =>
        let hd : decodeDagMor st.arr (.comp xIdx yIdx zIdx fIdx gIdx) = some c.raw := hsk ▸ c.hSkel
        let hEq : c.raw = .comp cx.raw cy.raw cz.raw cf.raw cg.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cz.hGet, cf.hGet, cg.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨c, xIdx, yIdx, zIdx, fIdx, gIdx, cx, cy, cz, cf, cg, hEq⟩
      | _, _, _, _, _ => none
    | .id .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private structure MatchedImDescParamMor (arr : Array CheckedEntry) (idx : Nat) where
  c     : MorCell arr idx
  pIdx  : Nat
  eIdx  : Nat
  bIdx  : Nat
  zIdx  : Nat
  prIdx : Nat
  fIdx  : Nat
  hIdx  : Nat
  cp    : ObCell arr pIdx
  ce    : ObCell arr eIdx
  cb    : ObCell arr bIdx
  cz    : ObCell arr zIdx
  cpr   : MorCell arr prIdx
  cf    : MorCell arr fIdx
  ch    : ProofCell arr hIdx
  hEq   : c.raw = .imDescParam cp.raw ce.raw cb.raw cz.raw cpr.raw cf.raw ch.raw

private def matchImDescParamMor (st : CheckedDag) (idx : Nat) :
    Option (MatchedImDescParamMor st.arr idx) :=
  match getMorCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx =>
      match getObCell st pIdx, getObCell st eIdx, getObCell st bIdx, getObCell st zIdx,
            getMorCell st prIdx, getMorCell st fIdx, getProofCell st hIdx with
      | some cp, some ce, some cb, some cz, some cpr, some cf, some ch =>
        let hd : decodeDagMor st.arr (.imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx) = some c.raw :=
          hsk ▸ c.hSkel
        let hEq : c.raw = .imDescParam cp.raw ce.raw cb.raw cz.raw cpr.raw cf.raw ch.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cp.hGet, ce.hGet, cb.hGet, cz.hGet, cpr.hGet, cf.hGet, ch.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨c, pIdx, eIdx, bIdx, zIdx, prIdx, fIdx, hIdx, cp, ce, cb, cz, cpr, cf, ch, hEq⟩
      | _, _, _, _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. => none

private def matchZeroMor (st : CheckedDag) (idx : Nat) :
    Option (Σ c : MorCell st.arr idx, PLift (c.raw = .zero)) :=
  match getMorCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .zero =>
      let hd : decodeDagMor st.arr .zero = some c.raw := hsk ▸ c.hSkel
      some ⟨c, ⟨Option.some.inj hd.symm⟩⟩
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def matchSucMor (st : CheckedDag) (idx : Nat) :
    Option (Σ c : MorCell st.arr idx, PLift (c.raw = .suc)) :=
  match getMorCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .suc =>
      let hd : decodeDagMor st.arr .suc = some c.raw := hsk ▸ c.hSkel
      some ⟨c, ⟨Option.some.inj hd.symm⟩⟩
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def matchTrueMor (st : CheckedDag) (idx : Nat) :
    Option (Σ c : MorCell st.arr idx, PLift (c.raw = .true)) :=
  match getMorCell st idx with
  | none => none
  | some c =>
    match hsk : c.skel with
    | .true =>
      let hd : decodeDagMor st.arr .true = some c.raw := hsk ▸ c.hSkel
      some ⟨c, ⟨Option.some.inj hd.symm⟩⟩
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectIdMor (st : CheckedDag) (mIdx xIdx : Nat) (cx : ObCell st.arr xIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .id cx.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .id xIdx' =>
      match eqNat? xIdx' xIdx with
      | none => none
      | some ⟨hx⟩ =>
        let hd : decodeDagMor st.arr (.id xIdx) = some cm.raw := (hx ▸ hsk) ▸ cm.hSkel
        let hEq : cm.raw = .id cx.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
    | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectBangMor (st : CheckedDag) (mIdx xIdx : Nat) (cx : ObCell st.arr xIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .bang cx.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .bang xIdx' =>
      match eqNat? xIdx' xIdx with
      | none => none
      | some ⟨hx⟩ =>
        let hd : decodeDagMor st.arr (.bang xIdx) = some cm.raw := (hx ▸ hsk) ▸ cm.hSkel
        let hEq : cm.raw = .bang cx.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
    | .id .. | .comp .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectCompMor (st : CheckedDag) (mIdx xIdx yIdx zIdx fIdx gIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cz : ObCell st.arr zIdx)
    (cf : MorCell st.arr fIdx) (cg : MorCell st.arr gIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .comp cx.raw cy.raw cz.raw cf.raw cg.raw)) :=
  match matchCompMor st mIdx with
  | none => none
  | some mc =>
    match eqNat? mc.xIdx xIdx, eqNat? mc.yIdx yIdx, eqNat? mc.zIdx zIdx,
          eqNat? mc.fIdx fIdx, eqNat? mc.gIdx gIdx with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      let hEq : mc.c.raw = .comp cx.raw cy.raw cz.raw cf.raw cg.raw := by
        have ex := obCell_eq mc.cx cx hx
        have ey := obCell_eq mc.cy cy hy
        have ez := obCell_eq mc.cz cz hz
        have ef := morCell_eq mc.cf cf hf
        have eg := morCell_eq mc.cg cg hg
        rw [mc.hEq, ex, ey, ez, ef, eg]
      some ⟨mc.c, ⟨hEq⟩⟩
    | _, _, _, _, _ => none

private def expectPi1Mor (st : CheckedDag) (mIdx xIdx yIdx sIdx fIdx gIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cs : ObCell st.arr sIdx)
    (cf : MorCell st.arr fIdx) (cg : MorCell st.arr gIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .pi1 cx.raw cy.raw cs.raw cf.raw cg.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .pi1 x' y' s' f' g' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? s' sIdx, eqNat? f' fIdx, eqNat? g' gIdx with
      | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
        let hd : decodeDagMor st.arr (.pi1 xIdx yIdx sIdx fIdx gIdx) = some cm.raw := by
          rw [hx, hy, hs, hf, hg] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .pi1 cx.raw cy.raw cs.raw cf.raw cg.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cs.hGet, cf.hGet, cg.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectPi2Mor (st : CheckedDag) (mIdx xIdx yIdx sIdx fIdx gIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cs : ObCell st.arr sIdx)
    (cf : MorCell st.arr fIdx) (cg : MorCell st.arr gIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .pi2 cx.raw cy.raw cs.raw cf.raw cg.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .pi2 x' y' s' f' g' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? s' sIdx, eqNat? f' fIdx, eqNat? g' gIdx with
      | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
        let hd : decodeDagMor st.arr (.pi2 xIdx yIdx sIdx fIdx gIdx) = some cm.raw := by
          rw [hx, hy, hs, hf, hg] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .pi2 cx.raw cy.raw cs.raw cf.raw cg.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cs.hGet, cf.hGet, cg.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectFibOb (st : CheckedDag) (obIdx xIdx yIdx sIdx fIdx gIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cs : ObCell st.arr sIdx)
    (cf : MorCell st.arr fIdx) (cg : MorCell st.arr gIdx) :
    Option (Σ co : ObCell st.arr obIdx, PLift (co.raw = .fib cx.raw cy.raw cs.raw cf.raw cg.raw)) :=
  match matchFibOb st obIdx with
  | none => none
  | some mf =>
    match eqNat? mf.xIdx xIdx, eqNat? mf.yIdx yIdx, eqNat? mf.sIdx sIdx,
          eqNat? mf.fIdx fIdx, eqNat? mf.gIdx gIdx with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      let hEq : mf.c.raw = .fib cx.raw cy.raw cs.raw cf.raw cg.raw := by
        have ex := obCell_eq mf.cx cx hx
        have ey := obCell_eq mf.cy cy hy
        have es := obCell_eq mf.cs cs hs
        have ef := morCell_eq mf.cf cf hf
        have eg := morCell_eq mf.cg cg hg
        rw [mf.hEq, ex, ey, es, ef, eg]
      some ⟨mf.c, ⟨hEq⟩⟩
    | _, _, _, _, _ => none

private def expectExpOb (st : CheckedDag) (obIdx yIdx xIdx : Nat)
    (cy : ObCell st.arr yIdx) (cx : ObCell st.arr xIdx) :
    Option (Σ co : ObCell st.arr obIdx, PLift (co.raw = .exp cy.raw cx.raw)) :=
  match getObCell st obIdx with
  | none => none
  | some co =>
    match hsk : co.skel with
    | .exp y' x' =>
      match eqNat? y' yIdx, eqNat? x' xIdx with
      | some ⟨hy⟩, some ⟨hx⟩ =>
        let hd : decodeDagOb st.arr (.exp yIdx xIdx) = some co.raw := by
          rw [hy, hx] at hsk; exact hsk ▸ co.hSkel
        let hEq : co.raw = .exp cy.raw cx.raw := by
          dsimp only [decodeDagOb] at hd
          rw [cy.hGet, cx.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨co, ⟨hEq⟩⟩
      | _, _ => none
    | .top | .fib .. | .nat | .omega => none

private def expectEvalMor (st : CheckedDag) (mIdx xIdx yIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .eval cx.raw cy.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .eval x' y' =>
      match eqNat? x' xIdx, eqNat? y' yIdx with
      | some ⟨hx⟩, some ⟨hy⟩ =>
        let hd : decodeDagMor st.arr (.eval xIdx yIdx) = some cm.raw := by
          rw [hx, hy] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .eval cx.raw cy.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectCurryMor (st : CheckedDag) (mIdx xIdx yIdx zIdx fIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cz : ObCell st.arr zIdx)
    (cf : MorCell st.arr fIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .curry cx.raw cy.raw cz.raw cf.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .curry x' y' z' f' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? z' zIdx, eqNat? f' fIdx with
      | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf⟩ =>
        let hd : decodeDagMor st.arr (.curry xIdx yIdx zIdx fIdx) = some cm.raw := by
          rw [hx, hy, hz, hf] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .curry cx.raw cy.raw cz.raw cf.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cz.hGet, cf.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectNatRecMor (st : CheckedDag) (mIdx xIdx zIdx sIdx : Nat)
    (cx : ObCell st.arr xIdx) (cz : MorCell st.arr zIdx) (cs : MorCell st.arr sIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .natRec cx.raw cz.raw cs.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .natRec x' z' s' =>
      match eqNat? x' xIdx, eqNat? z' zIdx, eqNat? s' sIdx with
      | some ⟨hx⟩, some ⟨hz⟩, some ⟨hs⟩ =>
        let hd : decodeDagMor st.arr (.natRec xIdx zIdx sIdx) = some cm.raw := by
          rw [hx, hz, hs] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .natRec cx.raw cz.raw cs.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cz.hGet, cs.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectChiMor (st : CheckedDag) (mIdx xIdx yIdx fIdx monoIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx)
    (cf : MorCell st.arr fIdx) (cmono : ProofCell st.arr monoIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .chi cx.raw cy.raw cf.raw cmono.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .chi x' y' f' m' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? f' fIdx, eqNat? m' monoIdx with
      | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hm⟩ =>
        let hd : decodeDagMor st.arr (.chi xIdx yIdx fIdx monoIdx) = some cm.raw := by
          rw [hx, hy, hf, hm] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .chi cx.raw cy.raw cf.raw cmono.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cf.hGet, cmono.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .omega .. | .im .. | .imDescParam .. => none

private def expectOmegaMor (st : CheckedDag) (mIdx xIdx yIdx fIdx monoIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx)
    (cf : MorCell st.arr fIdx) (cmono : ProofCell st.arr monoIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .omega cx.raw cy.raw cf.raw cmono.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .omega x' y' f' m' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? f' fIdx, eqNat? m' monoIdx with
      | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hm⟩ =>
        let hd : decodeDagMor st.arr (.omega xIdx yIdx fIdx monoIdx) = some cm.raw := by
          rw [hx, hy, hf, hm] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .omega cx.raw cy.raw cf.raw cmono.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cf.hGet, cmono.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .im .. | .imDescParam .. => none

private def expectImMor (st : CheckedDag) (mIdx eIdx bIdx pIdx : Nat)
    (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx) (cp : MorCell st.arr pIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = .im ce.raw cb.raw cp.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .im e' b' p' =>
      match eqNat? e' eIdx, eqNat? b' bIdx, eqNat? p' pIdx with
      | some ⟨he⟩, some ⟨hb⟩, some ⟨hp⟩ =>
        let hd : decodeDagMor st.arr (.im eIdx bIdx pIdx) = some cm.raw := by
          rw [he, hb, hp] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .im ce.raw cb.raw cp.raw := by
          dsimp only [decodeDagMor] at hd
          rw [ce.hGet, cb.hGet, cp.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .fib .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .imDescParam .. => none

private def expectImDescParamMor (st : CheckedDag) (mIdx pIdx eIdx bIdx zIdx prIdx fIdx hIdx : Nat)
    (cp : ObCell st.arr pIdx) (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx)
    (cz : ObCell st.arr zIdx) (cpr : MorCell st.arr prIdx) (cf : MorCell st.arr fIdx)
    (ch : ProofCell st.arr hIdx) :
    Option (Σ cm : MorCell st.arr mIdx,
      PLift (cm.raw = .imDescParam cp.raw ce.raw cb.raw cz.raw cpr.raw cf.raw ch.raw)) :=
  match matchImDescParamMor st mIdx with
  | none => none
  | some md =>
    match eqNat? md.pIdx pIdx, eqNat? md.eIdx eIdx, eqNat? md.bIdx bIdx, eqNat? md.zIdx zIdx,
          eqNat? md.prIdx prIdx, eqNat? md.fIdx fIdx, eqNat? md.hIdx hIdx with
    | some ⟨hp⟩, some ⟨he⟩, some ⟨hb⟩, some ⟨hz⟩, some ⟨hpr⟩, some ⟨hf⟩, some ⟨hh⟩ =>
      let hEq : md.c.raw = .imDescParam cp.raw ce.raw cb.raw cz.raw cpr.raw cf.raw ch.raw := by
        have ep := obCell_eq md.cp cp hp
        have ee := obCell_eq md.ce ce he
        have eb := obCell_eq md.cb cb hb
        have ez := obCell_eq md.cz cz hz
        have epr := morCell_eq md.cpr cpr hpr
        have ef := morCell_eq md.cf cf hf
        have eh := proofCell_eq md.ch ch hh
        rw [md.hEq, ep, ee, eb, ez, epr, ef, eh]
      some ⟨md.c, ⟨hEq⟩⟩
    | _, _, _, _, _, _, _ => none

private def expectFibMor (st : CheckedDag) (mIdx xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cs : ObCell st.arr sIdx) (cz : ObCell st.arr zIdx)
    (cf : MorCell st.arr fIdx) (cg : MorCell st.arr gIdx) (cu : MorCell st.arr uIdx) (cv : MorCell st.arr vIdx)
    (cp : ProofCell st.arr pIdx) :
    Option (Σ cm : MorCell st.arr mIdx,
      PLift (cm.raw = .fib cx.raw cy.raw cs.raw cz.raw cf.raw cg.raw cu.raw cv.raw cp.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match hsk : cm.skel with
    | .fib x' y' s' z' f' g' u' v' p' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? s' sIdx, eqNat? z' zIdx,
            eqNat? f' fIdx, eqNat? g' gIdx, eqNat? u' uIdx, eqNat? v' vIdx, eqNat? p' pIdx with
      | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hz⟩,
        some ⟨hf⟩, some ⟨hg⟩, some ⟨hu⟩, some ⟨hv⟩, some ⟨hp⟩ =>
        let hd : decodeDagMor st.arr (.fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx) = some cm.raw := by
          rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at hsk; exact hsk ▸ cm.hSkel
        let hEq : cm.raw = .fib cx.raw cy.raw cs.raw cz.raw cf.raw cg.raw cu.raw cv.raw cp.raw := by
          dsimp only [decodeDagMor] at hd
          rw [cx.hGet, cy.hGet, cs.hGet, cz.hGet, cf.hGet, cg.hGet, cu.hGet, cv.hGet, cp.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cm, ⟨hEq⟩⟩
      | _, _, _, _, _, _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectTermProof (st : CheckedDag) (pIdx xIdx fIdx gIdx : Nat)
    (cx : ObCell st.arr xIdx) (cf : MorCell st.arr fIdx) (cg : MorCell st.arr gIdx) :
    Option (Σ cp : ProofCell st.arr pIdx, PLift (cp.raw = .term cx.raw cf.raw cg.raw)) :=
  match getProofCell st pIdx with
  | none => none
  | some cp =>
    match hsk : cp.skel with
    | .term x' f' g' =>
      match eqNat? x' xIdx, eqNat? f' fIdx, eqNat? g' gIdx with
      | some ⟨hx⟩, some ⟨hf⟩, some ⟨hg⟩ =>
        let hd : decodeDagProof st.arr (.term xIdx fIdx gIdx) = some cp.raw := by
          rw [hx, hf, hg] at hsk; exact hsk ▸ cp.hSkel
        let hEq : cp.raw = .term cx.raw cf.raw cg.raw := by
          dsimp only [decodeDagProof, decodeProofWith, bOpt] at hd
          rw [cx.hGet, cf.hGet, cg.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cp, ⟨hEq⟩⟩
      | _, _, _ => none
    | .refl .. | .sym .. | .trans .. | .cong .. | .ass ..
    | .leftId .. | .rightId .. | .pi1Pi2 .. | .fib1 .. | .fib2 ..
    | .fibUnique .. | .curryEval .. | .curryUnique ..
    | .recZ .. | .recS .. | .recUnique .. | .chiComm .. | .omegaFactor ..
    | .chiUnique .. | .imIntro .. | .imElim .. | .imElimParam ..
    | .imDescParamBeta .. | .diagElim .. => none

private def expectImIntroProof (st : CheckedDag) (pIdx eIdx bIdx prIdx : Nat)
    (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx) (cpr : MorCell st.arr prIdx) :
    Option (Σ cp : ProofCell st.arr pIdx, PLift (cp.raw = .imIntro ce.raw cb.raw cpr.raw)) :=
  match getProofCell st pIdx with
  | none => none
  | some cp =>
    match hsk : cp.skel with
    | .imIntro e' b' pr' =>
      match eqNat? e' eIdx, eqNat? b' bIdx, eqNat? pr' prIdx with
      | some ⟨he⟩, some ⟨hb⟩, some ⟨hpr⟩ =>
        let hd : decodeDagProof st.arr (.imIntro eIdx bIdx prIdx) = some cp.raw := by
          rw [he, hb, hpr] at hsk; exact hsk ▸ cp.hSkel
        let hEq : cp.raw = .imIntro ce.raw cb.raw cpr.raw := by
          dsimp only [decodeDagProof, decodeProofWith, bOpt] at hd
          rw [ce.hGet, cb.hGet, cpr.hGet] at hd
          exact (Option.some.inj hd).symm
        some ⟨cp, ⟨hEq⟩⟩
      | _, _, _ => none
    | .refl .. | .sym .. | .trans .. | .cong .. | .ass ..
    | .leftId .. | .rightId .. | .term .. | .pi1Pi2 .. | .fib1 .. | .fib2 ..
    | .fibUnique .. | .curryEval .. | .curryUnique ..
    | .recZ .. | .recS .. | .recUnique .. | .chiComm .. | .omegaFactor ..
    | .chiUnique .. | .imElim .. | .imElimParam ..
    | .imDescParamBeta .. | .diagElim .. => none

-- Composite shallow O(1) matchers

private def expectProdOb (st : CheckedDag) (prodIdx xIdx yIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) :
    Option (Σ co : ObCell st.arr prodIdx, PLift (co.raw = rawProd cx.raw cy.raw)) :=
  match matchFibOb st prodIdx with
  | none => none
  | some mf =>
    match eqNat? mf.xIdx xIdx, eqNat? mf.yIdx yIdx, matchTopOb st mf.sIdx,
          expectBangMor st mf.fIdx xIdx cx, expectBangMor st mf.gIdx yIdx cy with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨cs, ⟨hs⟩⟩, some ⟨cf, ⟨hf⟩⟩, some ⟨cg, ⟨hg⟩⟩ =>
      some ⟨mf.c, ⟨by
        have ex := obCell_eq mf.cx cx hx
        have ey := obCell_eq mf.cy cy hy
        have es := ob_eq_of_getObRaw mf.cs.hGet cs.hGet
        have ef := mor_eq_of_getMorRaw mf.cf.hGet cf.hGet
        have eg := mor_eq_of_getMorRaw mf.cg.hGet cg.hGet
        rw [mf.hEq, ex, ey, es, hs, ef, hf, eg, hg]⟩⟩
    | _, _, _, _, _ => none

private def expectPairMor (st : CheckedDag) (pairIdx zIdx xIdx yIdx uIdx vIdx : Nat)
    (cz : ObCell st.arr zIdx) (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx)
    (cu : MorCell st.arr uIdx) (cv : MorCell st.arr vIdx) :
    Option (Σ cm : MorCell st.arr pairIdx, PLift (cm.raw = rawPair cz.raw cx.raw cy.raw cu.raw cv.raw)) :=
  match getMorCell st pairIdx with
  | none => none
  | some cm =>
    match cm.skel with
    | .fib x' y' s' z' f' g' u' v' p' =>
      match eqNat? x' xIdx, eqNat? y' yIdx, eqNat? z' zIdx, eqNat? u' uIdx, eqNat? v' vIdx,
            matchTopOb st s', expectBangMor st f' xIdx cx, expectBangMor st g' yIdx cy with
      | some _, some _, some _, some _, some _,
        some ⟨cs, ⟨hs⟩⟩, some ⟨cf, ⟨hf⟩⟩, some ⟨cg, ⟨hg⟩⟩ =>
        match getProofCell st p' with
        | none => none
        | some cp =>
          match matchCompMor st cp.lhsIdx, matchCompMor st cp.rhsIdx with
          | some ml, some mr =>
            match expectCompMor st cp.lhsIdx zIdx xIdx s' f' uIdx cz cx cs cf cu,
                  expectCompMor st cp.rhsIdx zIdx yIdx s' g' vIdx cz cy cs cg cv,
                  expectTermProof st p' zIdx cp.lhsIdx cp.rhsIdx cz ml.c mr.c,
                  expectFibMor st pairIdx xIdx yIdx s' zIdx f' g' uIdx vIdx p'
                    cx cy cs cz cf cg cu cv cp with
            | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩, some ⟨cp', ⟨hp⟩⟩, some ⟨cm', ⟨hFib⟩⟩ =>
              some ⟨cm', ⟨by
                have eL := mor_eq_of_getMorRaw ml.c.hGet cL.hGet
                have eR := mor_eq_of_getMorRaw mr.c.hGet cR.hGet
                rw [hFib, proofCell_eq cp cp' rfl, hp, eL, hl, eR, hr, hs, hf, hg]⟩⟩
            | _, _, _, _ => none
          | _, _ => none
      | _, _, _, _, _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectProdMapMor (st : CheckedDag)
    (mIdx p1Idx q1Idx p2Idx q2Idx uIdx vIdx : Nat)
    (cp1 : ObCell st.arr p1Idx) (cq1 : ObCell st.arr q1Idx)
    (cp2 : ObCell st.arr p2Idx) (cq2 : ObCell st.arr q2Idx)
    (cu : MorCell st.arr uIdx) (cv : MorCell st.arr vIdx) :
    Option (Σ cm : MorCell st.arr mIdx,
      PLift (cm.raw = rawProdMap cp1.raw cq1.raw cp2.raw cq2.raw cu.raw cv.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match cm.skel with
    | .fib _ _ _ zIdx _ _ uCompIdx vCompIdx _ =>
      match matchCompMor st uCompIdx, matchCompMor st vCompIdx with
      | some mu, some mv =>
        match mu.cg.skel, mv.cg.skel with
        | .pi1 _ _ s1 bf1 bg1, .pi2 _ _ s2 bf2 bg2 =>
          match matchTopOb st s1, matchTopOb st s2,
                expectBangMor st bf1 p1Idx cp1, expectBangMor st bg1 q1Idx cq1,
                expectBangMor st bf2 p1Idx cp1, expectBangMor st bg2 q1Idx cq1,
                expectProdOb st zIdx p1Idx q1Idx cp1 cq1 with
          | some ⟨cs1, ⟨hs1⟩⟩, some ⟨cs2, ⟨hs2⟩⟩,
            some ⟨cbf1, ⟨hbf1⟩⟩, some ⟨cbg1, ⟨hbg1⟩⟩,
            some ⟨cbf2, ⟨hbf2⟩⟩, some ⟨cbg2, ⟨hbg2⟩⟩,
            some ⟨cz, ⟨hz⟩⟩ =>
            match expectPi1Mor st mu.gIdx p1Idx q1Idx s1 bf1 bg1 cp1 cq1 cs1 cbf1 cbg1,
                  expectPi2Mor st mv.gIdx p1Idx q1Idx s2 bf2 bg2 cp1 cq1 cs2 cbf2 cbg2 with
            | some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
              match expectCompMor st uCompIdx zIdx p1Idx p2Idx uIdx mu.gIdx cz cp1 cp2 cu cpi1,
                    expectCompMor st vCompIdx zIdx q1Idx q2Idx vIdx mv.gIdx cz cq1 cq2 cv cpi2 with
              | some ⟨cuc, ⟨huc⟩⟩, some ⟨cvc, ⟨hvc⟩⟩ =>
                match expectPairMor st mIdx zIdx p2Idx q2Idx uCompIdx vCompIdx cz cp2 cq2 cuc cvc with
                | some ⟨cm', ⟨hPair⟩⟩ =>
                  some ⟨cm', ⟨by
                    rw [hPair, huc, hvc, hpi1, hpi2, hs1, hs2, hbf1, hbg1, hbf2, hbg2, hz]⟩⟩
                | none => none
              | _, _ => none
            | _, _ => none
          | _, _, _, _, _, _, _ => none
        | _, _ => none
      | _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectImCompOb (st : CheckedDag) (obIdx eIdx bIdx pIdx : Nat)
    (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx) (cp : MorCell st.arr pIdx) :
    Option (Σ co : ObCell st.arr obIdx, PLift (co.raw = rawImComp ce.raw cb.raw cp.raw)) :=
  match matchFibOb st obIdx with
  | none => none
  | some mf =>
    match matchTopOb st mf.yIdx, matchOmegaOb st mf.sIdx,
          expectImMor st mf.fIdx eIdx bIdx pIdx ce cb cp,
          matchTrueMor st mf.gIdx,
          eqNat? mf.xIdx bIdx with
    | some ⟨cy, ⟨hy⟩⟩, some ⟨cs, ⟨hs⟩⟩, some ⟨cf, ⟨hf⟩⟩, some ⟨cg, ⟨hg⟩⟩, some ⟨hx⟩ =>
      some ⟨mf.c, ⟨by
        have ex := obCell_eq mf.cx cb hx
        have ey := ob_eq_of_getObRaw mf.cy.hGet cy.hGet
        have es := ob_eq_of_getObRaw mf.cs.hGet cs.hGet
        have ef := mor_eq_of_getMorRaw mf.cf.hGet cf.hGet
        have eg := mor_eq_of_getMorRaw mf.cg.hGet cg.hGet
        rw [mf.hEq, ex, ey, hy, es, hs, ef, hf, eg, hg]⟩⟩
    | _, _, _, _, _ => none

private def expectImLiftMor (st : CheckedDag) (mIdx eIdx bIdx pIdx : Nat)
    (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx) (cp : MorCell st.arr pIdx) :
    Option (Σ cm : MorCell st.arr mIdx, PLift (cm.raw = rawImLift ce.raw cb.raw cp.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match cm.skel with
    | .fib x' y' s' z' f' g' u' v' q' =>
      match eqNat? x' bIdx, eqNat? z' eIdx, eqNat? u' pIdx,
            matchTopOb st y', matchOmegaOb st s',
            expectImMor st f' eIdx bIdx pIdx ce cb cp,
            matchTrueMor st g',
            expectBangMor st v' eIdx ce,
            expectImIntroProof st q' eIdx bIdx pIdx ce cb cp with
      | some _, some _, some _,
        some ⟨cy, ⟨hy⟩⟩, some ⟨cs, ⟨hs⟩⟩, some ⟨cf, ⟨hf⟩⟩, some ⟨cg, ⟨hg⟩⟩,
        some ⟨cv, ⟨hv⟩⟩, some ⟨cq, ⟨hq⟩⟩ =>
        match expectFibMor st mIdx bIdx y' s' eIdx f' g' pIdx v' q' cb cy cs ce cf cg cp cv cq with
        | some ⟨cm', ⟨hFib⟩⟩ =>
          some ⟨cm', ⟨by rw [hFib, hy, hs, hf, hg, hv, hq]⟩⟩
        | none => none
      | _, _, _, _, _, _, _, _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectImParamMapMor (st : CheckedDag) (mIdx pIdx eIdx bIdx prIdx : Nat)
    (cp : ObCell st.arr pIdx) (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx)
    (cpr : MorCell st.arr prIdx) :
    Option (Σ cm : MorCell st.arr mIdx,
      PLift (cm.raw = rawImParamMap cp.raw ce.raw cb.raw cpr.raw)) :=
  match getMorCell st mIdx with
  | none => none
  | some cm =>
    match cm.skel with
    | .fib x' iIdx _ zIdx _ _ uCompIdx vCompIdx _ =>
      match matchCompMor st uCompIdx, matchCompMor st vCompIdx with
      | some mu, some mv =>
        match mu.cg.skel, mv.cg.skel with
        | .pi1 _ _ s1 bf1 bg1, .pi2 _ _ s2 bf2 bg2 =>
          match eqNat? x' pIdx,
                matchTopOb st s1, matchTopOb st s2,
                expectBangMor st bf1 pIdx cp, expectBangMor st bg1 eIdx ce,
                expectBangMor st bf2 pIdx cp, expectBangMor st bg2 eIdx ce,
                expectProdOb st zIdx pIdx eIdx cp ce,
                expectImCompOb st iIdx eIdx bIdx prIdx ce cb cpr,
                expectIdMor st mu.fIdx pIdx cp,
                expectImLiftMor st mv.fIdx eIdx bIdx prIdx ce cb cpr with
          | some _, some ⟨cs1, ⟨hs1⟩⟩, some ⟨cs2, ⟨hs2⟩⟩,
            some ⟨cbf1, ⟨hbf1⟩⟩, some ⟨cbg1, ⟨hbg1⟩⟩,
            some ⟨cbf2, ⟨hbf2⟩⟩, some ⟨cbg2, ⟨hbg2⟩⟩,
            some ⟨cz, ⟨hz⟩⟩, some ⟨ci, ⟨hi⟩⟩, some ⟨cid, ⟨hid⟩⟩, some ⟨cq, ⟨hq⟩⟩ =>
            match expectPi1Mor st mu.gIdx pIdx eIdx s1 bf1 bg1 cp ce cs1 cbf1 cbg1,
                  expectPi2Mor st mv.gIdx pIdx eIdx s2 bf2 bg2 cp ce cs2 cbf2 cbg2 with
            | some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
              match expectCompMor st uCompIdx zIdx pIdx pIdx mu.fIdx mu.gIdx cz cp cp cid cpi1,
                    expectCompMor st vCompIdx zIdx eIdx iIdx mv.fIdx mv.gIdx cz ce ci cq cpi2 with
              | some ⟨cuc, ⟨huc⟩⟩, some ⟨cvc, ⟨hvc⟩⟩ =>
                match expectPairMor st mIdx zIdx pIdx iIdx uCompIdx vCompIdx cz cp ci cuc cvc with
                | some ⟨cm', ⟨hPair⟩⟩ =>
                  some ⟨cm', ⟨by
                    rw [hPair, huc, hvc, hid, hq, hpi1, hpi2, hs1, hs2, hbf1, hbg1, hbf2, hbg2, hz, hi]⟩⟩
                | none => none
              | _, _ => none
            | _, _ => none
          | _, _, _, _, _, _, _, _, _, _, _ => none
        | _, _ => none
      | _, _ => none
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

private def expectDiagMor (st : CheckedDag) (dIdx xIdx : Nat) (cx : ObCell st.arr xIdx) :
    Option (Σ cm : MorCell st.arr dIdx, PLift (cm.raw = rawDiag cx.raw)) :=
  match getMorCell st dIdx with
  | none => none
  | some cm =>
    match cm.skel with
    | .fib _ _ _ _ _ _ id1 _ _ =>
      match expectIdMor st id1 xIdx cx with
      | none => none
      | some ⟨cid, ⟨hid⟩⟩ =>
        match expectPairMor st dIdx xIdx xIdx xIdx id1 id1 cx cx cx cid cid with
        | none => none
        | some ⟨cm', ⟨hPair⟩⟩ =>
          some ⟨cm', ⟨by rw [hPair, hid]⟩⟩
    | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
    | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none

-- Shared compound shape verifiers used across multiple `DagMor` / `DagProofRule` cases

private def checkImDescParamHResp (st : CheckedDag)
    (pIdx eIdx bIdx zIdx prIdx fIdx hRespIdx : Nat)
    (cp : ObCell st.arr pIdx) (ce : ObCell st.arr eIdx) (cb : ObCell st.arr bIdx)
    (cz : ObCell st.arr zIdx) (cpr : MorCell st.arr prIdx) (cf : MorCell st.arr fIdx)
    (chResp : ProofCell st.arr hRespIdx) :
    Option (PLift (
      WfMor cpr.raw ce.raw cb.raw ∧
      WfMor cf.raw (rawProd cp.raw ce.raw) cz.raw ∧
      WfProof chResp.raw (rawProd cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw)) cz.raw
        (.comp (rawProd cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw)) (rawProd cp.raw ce.raw) cz.raw cf.raw
          (rawProdMap cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw) cp.raw ce.raw (.id cp.raw) (.pi1 ce.raw ce.raw cb.raw cpr.raw cpr.raw)))
        (.comp (rawProd cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw)) (rawProd cp.raw ce.raw) cz.raw cf.raw
          (rawProdMap cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw) cp.raw ce.raw (.id cp.raw) (.pi2 ce.raw ce.raw cb.raw cpr.raw cpr.raw))))) :=
  match eqNat? cpr.domIdx eIdx, eqNat? cpr.codIdx bIdx,
        expectProdOb st cf.domIdx pIdx eIdx cp ce, eqNat? cf.codIdx zIdx,
        matchCompMor st chResp.lhsIdx, matchCompMor st chResp.rhsIdx,
        matchFibOb st chResp.domIdx with
  | some ⟨hpd⟩, some ⟨hpc⟩, some ⟨cPE, ⟨hPE⟩⟩, some ⟨hfc⟩,
    some ml, some mr, some mfDom =>
    match matchFibOb st mfDom.yIdx with
    | none => none
    | some mfEE =>
      match eqNat? ml.yIdx cf.domIdx, eqNat? mr.yIdx cf.domIdx,
            eqNat? ml.zIdx zIdx, eqNat? mr.zIdx zIdx,
            eqNat? ml.fIdx fIdx, eqNat? mr.fIdx fIdx,
            eqNat? chResp.codIdx zIdx,
            expectFibOb st mfDom.yIdx eIdx eIdx bIdx prIdx prIdx ce ce cb cpr cpr,
            expectProdOb st chResp.domIdx pIdx mfDom.yIdx cp mfEE.c with
      | some ⟨hmly⟩, some ⟨hmry⟩, some ⟨hmlz⟩, some ⟨hmrz⟩,
        some ⟨hmlf⟩, some ⟨hmrf⟩, some ⟨hrc⟩,
        some ⟨cEE, ⟨hEE⟩⟩, some ⟨cPEE, ⟨hPEE⟩⟩ =>
        match ml.cg.skel, mr.cg.skel with
        | .fib _ _ _ _ _ _ ul vl _, .fib _ _ _ _ _ _ _ vr _ =>
          match matchCompMor st ul, matchCompMor st vl, matchCompMor st vr with
          | some mul, some mvl, some mvr =>
            let idPIdx := mul.fIdx
            let pi1Idx := mvl.fIdx
            let pi2Idx := mvr.fIdx
            match expectIdMor st idPIdx pIdx cp,
                  expectPi1Mor st pi1Idx eIdx eIdx bIdx prIdx prIdx ce ce cb cpr cpr,
                  expectPi2Mor st pi2Idx eIdx eIdx bIdx prIdx prIdx ce ce cb cpr cpr with
            | some ⟨cidP, ⟨hidP⟩⟩, some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
              match expectProdMapMor st ml.gIdx pIdx mfDom.yIdx pIdx eIdx idPIdx pi1Idx cp cEE cp ce cidP cpi1,
                    expectProdMapMor st mr.gIdx pIdx mfDom.yIdx pIdx eIdx idPIdx pi2Idx cp cEE cp ce cidP cpi2 with
              | some ⟨cmpm1, ⟨hpm1⟩⟩, some ⟨cmpm2, ⟨hpm2⟩⟩ =>
                match expectCompMor st chResp.lhsIdx chResp.domIdx cf.domIdx zIdx fIdx ml.gIdx cPEE cPE cz cf cmpm1,
                      expectCompMor st chResp.rhsIdx chResp.domIdx cf.domIdx zIdx fIdx mr.gIdx cPEE cPE cz cf cmpm2 with
                | some ⟨cmLhs, ⟨hl⟩⟩, some ⟨cmRhs, ⟨hr⟩⟩ =>
                  some ⟨⟨
                    wfMor_cast_endpoints (morDom_eq cpr ce hpd) (morCod_eq cpr cb hpc) cpr.hWf,
                    wfMor_cast_endpoints ((ob_eq_of_getObRaw cf.hDom cPE.hGet).trans hPE) (morCod_eq cf cz hfc) cf.hWf,
                    by
                      have hDomEq : chResp.dom = rawProd cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw) :=
                        (ob_eq_of_getObRaw chResp.hDom cPEE.hGet).trans (hPEE.trans (by
                          rw [ob_eq_of_getObRaw mfEE.c.hGet cEE.hGet, hEE]))
                      have hCodEq : chResp.cod = cz.raw := proofCod_eq chResp cz hrc
                      have hLhsEq : chResp.lhs = .comp (rawProd cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw))
                          (rawProd cp.raw ce.raw) cz.raw cf.raw
                          (rawProdMap cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw) cp.raw ce.raw (.id cp.raw)
                            (.pi1 ce.raw ce.raw cb.raw cpr.raw cpr.raw)) := by
                        rw [mor_eq_of_getMorRaw chResp.hLhs cmLhs.hGet, hl, hpm1, hidP, hpi1, hPEE,
                          ob_eq_of_getObRaw mfEE.c.hGet cEE.hGet, hEE, hPE]
                      have hRhsEq : chResp.rhs = .comp (rawProd cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw))
                          (rawProd cp.raw ce.raw) cz.raw cf.raw
                          (rawProdMap cp.raw (.fib ce.raw ce.raw cb.raw cpr.raw cpr.raw) cp.raw ce.raw (.id cp.raw)
                            (.pi2 ce.raw ce.raw cb.raw cpr.raw cpr.raw)) := by
                        rw [mor_eq_of_getMorRaw chResp.hRhs cmRhs.hGet, hr, hpm2, hidP, hpi2, hPEE,
                          ob_eq_of_getObRaw mfEE.c.hGet cEE.hGet, hEE, hPE]
                      exact wfProof_cast_endpoints hDomEq hCodEq hLhsEq hRhsEq chResp.hWf⟩⟩
                | _, _ => none
              | _, _ => none
            | _, _, _ => none
          | _, _, _ => none
        | _, _ => none
      | _, _, _, _, _, _, _, _, _ => none
  | _, _, _, _, _, _, _ => none

-- Shared check for `curryEval` and `curryUnique` beta-evaluation premise (`eval ∘ ⟨arrow ∘ pi1, pi2⟩`)
private def checkCurryAppShape (st : CheckedDag)
    (xIdx yIdx zIdx expYXIdx arrowIdx qIdx compEvalIdx : Nat)
    (cx : ObCell st.arr xIdx) (cy : ObCell st.arr yIdx) (cz : ObCell st.arr zIdx)
    (cexp : ObCell st.arr expYXIdx) (carrow : MorCell st.arr arrowIdx)
    (cq : ProofCell st.arr qIdx) (cEval : MorCell st.arr compEvalIdx)
    (hExpEq : cexp.raw = .exp cy.raw cx.raw) :
    Option (PLift (
      WfMor carrow.raw cz.raw (.exp cy.raw cx.raw) ∧
      WfProof cq.raw (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) .top
        (.comp (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) (.exp cy.raw cx.raw) .top
          (.bang (.exp cy.raw cx.raw))
          (.comp (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) cz.raw (.exp cy.raw cx.raw)
            carrow.raw (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))))
        (.comp (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) cx.raw .top
          (.bang cx.raw) (.pi2 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))) ∧
      cEval.raw =
        (.comp (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))
          (.fib (.exp cy.raw cx.raw) cx.raw .top (.bang (.exp cy.raw cx.raw)) (.bang cx.raw)) cy.raw
          (.eval cx.raw cy.raw)
          (.fib (.exp cy.raw cx.raw) cx.raw .top (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))
            (.bang (.exp cy.raw cx.raw)) (.bang cx.raw)
            (.comp (.fib cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) cz.raw (.exp cy.raw cx.raw)
              carrow.raw (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)))
            (.pi2 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))
            cq.raw)))) :=
  match eqNat? carrow.domIdx zIdx, eqNat? carrow.codIdx expYXIdx,
        matchCompMor st compEvalIdx, matchCompMor st cq.lhsIdx, matchCompMor st cq.rhsIdx with
  | some ⟨had⟩, some ⟨hac⟩, some mcEval, some mcQL, some mcQR =>
    let pZXIdx := cq.domIdx
    let pEXIdx := mcEval.yIdx
    match matchFibOb st pZXIdx, matchFibOb st pEXIdx,
          matchTopOb st cq.codIdx, matchTopOb st mcQL.zIdx, matchTopOb st mcQR.zIdx,
          matchCompMor st mcQL.gIdx with
    | some mfZX, some mfEX, some ⟨csQCod, ⟨hqCod⟩⟩, some ⟨csQL, ⟨hQLTop⟩⟩, some ⟨csQR, ⟨hQRTop⟩⟩,
      some mcArrPi1 =>
      match eqNat? mcEval.xIdx pZXIdx, eqNat? mcEval.zIdx yIdx,
            eqNat? mcQL.xIdx pZXIdx, eqNat? mcQL.yIdx expYXIdx,
            eqNat? mcQR.xIdx pZXIdx, eqNat? mcQR.yIdx xIdx,
            eqNat? mcArrPi1.xIdx pZXIdx, eqNat? mcArrPi1.yIdx zIdx, eqNat? mcArrPi1.zIdx expYXIdx,
            eqNat? mcArrPi1.fIdx arrowIdx,
            matchTopOb st mfZX.sIdx,
            expectBangMor st mfZX.fIdx zIdx cz, expectBangMor st mfZX.gIdx xIdx cx with
      | some ⟨hevx⟩, some ⟨hevz⟩, some ⟨hqlx⟩, some ⟨hqly⟩, some ⟨hqrx⟩, some ⟨hqry⟩,
        some ⟨hapx⟩, some ⟨hapy⟩, some ⟨hapz⟩, some ⟨hapf⟩,
        some ⟨csZX, ⟨hZXTop⟩⟩, some ⟨cbfZ, ⟨hbfZ⟩⟩, some ⟨cbfX, ⟨hbfX⟩⟩ =>
        match expectProdOb st pZXIdx zIdx xIdx cz cx,
              expectProdOb st pEXIdx expYXIdx xIdx cexp cx,
              expectEvalMor st mcEval.fIdx xIdx yIdx cx cy,
              expectPi1Mor st mcArrPi1.gIdx zIdx xIdx mfZX.sIdx mfZX.fIdx mfZX.gIdx cz cx csZX cbfZ cbfX,
              expectPi2Mor st mcQR.gIdx zIdx xIdx mfZX.sIdx mfZX.fIdx mfZX.gIdx cz cx csZX cbfZ cbfX,
              expectBangMor st mcQL.fIdx expYXIdx cexp,
              expectBangMor st mcQR.fIdx xIdx cx,
              matchTopOb st mfEX.sIdx,
              expectBangMor st mfEX.fIdx expYXIdx cexp,
              expectBangMor st mfEX.gIdx xIdx cx with
        | some ⟨cpZX, ⟨hpZX⟩⟩, some ⟨cpEX, ⟨hpEX⟩⟩, some ⟨ceval, ⟨heval⟩⟩,
          some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩, some ⟨cbExpQ, ⟨hbExpQ⟩⟩, some ⟨cbXQ, ⟨hbXQ⟩⟩,
          some ⟨csEX, ⟨hEXTop⟩⟩, some ⟨cbExpE, ⟨hbExpE⟩⟩, some ⟨cbXE, ⟨hbXE⟩⟩ =>
          match expectCompMor st mcQL.gIdx pZXIdx zIdx expYXIdx arrowIdx mcArrPi1.gIdx
                  cpZX cz cexp carrow cpi1,
                expectCompMor st cq.lhsIdx pZXIdx expYXIdx mcQL.zIdx mcQL.fIdx mcQL.gIdx
                  cpZX cexp csQL cbExpQ mcArrPi1.c,
                expectCompMor st cq.rhsIdx pZXIdx xIdx mcQR.zIdx mcQR.fIdx mcQR.gIdx
                  cpZX cx csQR cbXQ cpi2,
                expectFibMor st mcEval.gIdx expYXIdx xIdx mfEX.sIdx pZXIdx mfEX.fIdx mfEX.gIdx mcQL.gIdx mcQR.gIdx qIdx
                  cexp cx csEX cpZX cbExpE cbXE mcArrPi1.c cpi2 cq with
          | some ⟨carrPi1, ⟨hAP⟩⟩, some ⟨cmQL, ⟨hQL⟩⟩, some ⟨cmQR, ⟨hQR⟩⟩, some ⟨cfibArg, ⟨hFA⟩⟩ =>
            some ⟨⟨
              wfMor_cast_endpoints (morDom_eq carrow cz had) ((morCod_eq carrow cexp hac).trans hExpEq) carrow.hWf,
              by
                have hDomQ : cq.dom = rawProd cz.raw cx.raw :=
                  (ob_eq_of_getObRaw cq.hDom cpZX.hGet).trans hpZX
                have hCodQ : cq.cod = .top :=
                  (proofCod_eq cq csQCod rfl).trans hqCod
                have hAP' : mcArrPi1.c.raw = .comp (rawProd cz.raw cx.raw) cz.raw (.exp cy.raw cx.raw) carrow.raw
                    (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) := by
                  rw [mor_eq_of_getMorRaw mcArrPi1.c.hGet carrPi1.hGet, hAP, hpZX, hExpEq,
                    hpi1, hZXTop, hbfZ, hbfX]
                have hLhsQ : cq.lhs =
                    .comp (rawProd cz.raw cx.raw) (.exp cy.raw cx.raw) .top (.bang (.exp cy.raw cx.raw))
                      (.comp (rawProd cz.raw cx.raw) cz.raw (.exp cy.raw cx.raw) carrow.raw
                        (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))) := by
                  rw [mor_eq_of_getMorRaw cq.hLhs cmQL.hGet, hQL, hpZX, hQLTop, hbExpQ, hAP', hExpEq]
                have hRhsQ : cq.rhs =
                    .comp (rawProd cz.raw cx.raw) cx.raw .top (.bang cx.raw)
                      (.pi2 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) := by
                  rw [mor_eq_of_getMorRaw cq.hRhs cmQR.hGet, hQR, hpZX, hQRTop, hbXQ, hpi2,
                    hZXTop, hbfZ, hbfX]
                exact wfProof_cast_endpoints hDomQ hCodQ hLhsQ hRhsQ cq.hWf,
              by
                have hAP' : mcArrPi1.c.raw = .comp (rawProd cz.raw cx.raw) cz.raw (.exp cy.raw cx.raw) carrow.raw
                    (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) := by
                  rw [mor_eq_of_getMorRaw mcArrPi1.c.hGet carrPi1.hGet, hAP, hpZX, hExpEq,
                    hpi1, hZXTop, hbfZ, hbfX]
                have eX := obCell_eq mcEval.cx cpZX hevx
                have eY := ob_eq_of_getObRaw mcEval.cy.hGet cpEX.hGet
                have eZ := obCell_eq mcEval.cz cy hevz
                have eF := mor_eq_of_getMorRaw mcEval.cf.hGet ceval.hGet
                have eG := mor_eq_of_getMorRaw mcEval.cg.hGet cfibArg.hGet
                rw [mor_eq_of_getMorRaw cEval.hGet mcEval.c.hGet, mcEval.hEq, eX, eY, eZ, eF, eG,
                  heval, hFA, hEXTop, hbExpE, hbXE, hAP', hpi2,
                  hZXTop, hbfZ, hbfX, hpZX, hpEX, hExpEq]⟩⟩
          | _, _, _, _ => none
        | _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _, _, _, _, _, _, _, _ => none
    | _, _, _, _, _, _ => none
  | _, _, _, _, _ => none

-- ============================================================
-- Section 5: Single-Pass O(1)-Per-Entry DAG Verifier
-- ============================================================

private structure CheckedStep (st : CheckedDag) : Type where
  entry : CheckedEntry
  hCons : EntryConsistent st.arr entry

private def checkDagOb (st : CheckedDag) : DagOb → Option (CheckedStep st)
  | .top => some ⟨.ob .top .top .top rfl, rfl⟩
  | .nat => some ⟨.ob .nat .nat .nat rfl, rfl⟩
  | .omega => some ⟨.ob .omega .omega .omega rfl, rfl⟩
  | .exp yIdx xIdx =>
    match getObCell st yIdx, getObCell st xIdx with
    | some cy, some cx =>
      let raw := RawOb.exp cy.raw cx.raw
      let skel := DagOb.exp yIdx xIdx
      let hc : decodeDagOb st.arr skel = some raw := by
        dsimp only [skel, decodeDagOb]; rw [cy.hGet, cx.hGet]
      some ⟨.ob raw skel (.exp cy.hWf cx.hWf) (boolAnd cy.hPure cx.hPure), hc⟩
    | _, _ => none
  | .fib xIdx yIdx sIdx fIdx gIdx =>
    match getObCell st xIdx, getObCell st yIdx, getObCell st sIdx,
          getMorCell st fIdx, getMorCell st gIdx with
    | some cx, some cy, some cs, some cf, some cg =>
      match eqNat? cf.domIdx xIdx, eqNat? cf.codIdx sIdx,
            eqNat? cg.domIdx yIdx, eqNat? cg.codIdx sIdx with
      | some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩ =>
        let raw := RawOb.fib cx.raw cy.raw cs.raw cf.raw cg.raw
        let skel := DagOb.fib xIdx yIdx sIdx fIdx gIdx
        let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd) (morCod_eq cf cs hfc) cf.hWf
        let hWfG := wfMor_cast_endpoints (morDom_eq cg cy hgd) (morCod_eq cg cs hgc) cg.hWf
        let hWf := WfOb.fib cx.hWf cy.hWf cs.hWf hWfF hWfG
        let hP := b5 cx.hPure cy.hPure cs.hPure cf.hPure cg.hPure
        let hc : decodeDagOb st.arr skel = some raw := by
          dsimp only [skel, decodeDagOb]; rw [cx.hGet, cy.hGet, cs.hGet, cf.hGet, cg.hGet]
        some ⟨.ob raw skel hWf hP, hc⟩
      | _, _, _, _ => none
    | _, _, _, _, _ => none

private def mkMorEntry (st : CheckedDag) (domIdx codIdx : Nat)
    (cDom : ObCell st.arr domIdx) (cCod : ObCell st.arr codIdx)
    (raw : RawMor) (op : DagMor)
    (hWf : WfMor raw cDom.raw cCod.raw) (hPure : raw.isPure = true)
    (hDec : decodeDagMor st.arr op = some raw) : CheckedStep st :=
  let hc : EntryConsistent st.arr (.mor raw op domIdx codIdx cDom.raw cCod.raw hWf hPure) :=
    ⟨cDom.hGet, cCod.hGet, hDec⟩
  ⟨.mor raw op domIdx codIdx cDom.raw cCod.raw hWf hPure, hc⟩

private def checkDagMor (st : CheckedDag) (e : DagMorEntry) : Option (CheckedStep st) :=
  match getObCell st e.domIdx, getObCell st e.codIdx with
  | none, _ => none
  | _, none => none
  | some cDom, some cCod =>
    match e.op with
    | .id xIdx =>
      match eqNat? e.domIdx xIdx, eqNat? e.codIdx xIdx with
      | some ⟨hd⟩, some ⟨hc⟩ =>
        let raw := RawMor.id cDom.raw
        let hWf := wfMor_cast_endpoints rfl (obCell_eq cDom cCod (hd.trans hc.symm)) (WfMor.id cDom.hWf)
        let hDec : decodeDagMor st.arr (.id xIdx) = some raw := by
          dsimp only [decodeDagMor]
          have hx : getObRaw? st.arr xIdx = some cDom.raw := by rw [← hd]; exact cDom.hGet
          rw [hx]
        some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.id xIdx) hWf cDom.hPure hDec)
      | _, _ => none
    | .comp xIdx yIdx zIdx fIdx gIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st zIdx,
            getMorCell st fIdx, getMorCell st gIdx with
      | some cx, some cy, some cz, some cf, some cg =>
        match eqNat? e.domIdx xIdx, eqNat? e.codIdx zIdx,
              eqNat? cf.domIdx yIdx, eqNat? cf.codIdx zIdx,
              eqNat? cg.domIdx xIdx, eqNat? cg.codIdx yIdx with
        | some ⟨hed⟩, some ⟨hec⟩, some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩ =>
          let raw := RawMor.comp cx.raw cy.raw cz.raw cf.raw cg.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cy hfd) (morCod_eq cf cz hfc) cf.hWf
          let hWfG := wfMor_cast_endpoints (morDom_eq cg cx hgd) (morCod_eq cg cy hgc) cg.hWf
          let hWf := wfMor_cast_endpoints (obCell_eq cx cDom hed.symm) (obCell_eq cz cCod hec.symm)
            (WfMor.comp hWfF hWfG)
          let hP := b5 cx.hPure cy.hPure cz.hPure cf.hPure cg.hPure
          let hDec : decodeDagMor st.arr (.comp xIdx yIdx zIdx fIdx gIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cz.hGet, cf.hGet, cg.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.comp xIdx yIdx zIdx fIdx gIdx) hWf hP hDec)
        | _, _, _, _, _, _ => none
      | _, _, _, _, _ => none
    | .bang xIdx =>
      match eqNat? e.domIdx xIdx, matchTopOb st e.codIdx with
      | some ⟨hx⟩, some ⟨cTop, ⟨htop⟩⟩ =>
        let raw := RawMor.bang cDom.raw
        let hWf := wfMor_cast_endpoints rfl ((ob_eq_of_getObRaw cCod.hGet cTop.hGet).trans htop).symm
          (WfMor.bang cDom.hWf)
        let hDec : decodeDagMor st.arr (.bang xIdx) = some raw := by
          dsimp only [decodeDagMor]
          have hx' : getObRaw? st.arr xIdx = some cDom.raw := by rw [← hx]; exact cDom.hGet
          rw [hx']
        some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.bang xIdx) hWf cDom.hPure hDec)
      | _, _ => none
    | .pi1 xIdx yIdx sIdx fIdx gIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st sIdx,
            getMorCell st fIdx, getMorCell st gIdx with
      | some cx, some cy, some cs, some cf, some cg =>
        match expectFibOb st e.domIdx xIdx yIdx sIdx fIdx gIdx cx cy cs cf cg,
              eqNat? e.codIdx xIdx,
              eqNat? cf.domIdx xIdx, eqNat? cf.codIdx sIdx,
              eqNat? cg.domIdx yIdx, eqNat? cg.codIdx sIdx with
        | some ⟨cFib, ⟨hFib⟩⟩, some ⟨hc⟩, some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩ =>
          let raw := RawMor.pi1 cx.raw cy.raw cs.raw cf.raw cg.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd) (morCod_eq cf cs hfc) cf.hWf
          let hWfG := wfMor_cast_endpoints (morDom_eq cg cy hgd) (morCod_eq cg cs hgc) cg.hWf
          let hWf := wfMor_cast_endpoints ((ob_eq_of_getObRaw cDom.hGet cFib.hGet).trans hFib).symm
            (obCell_eq cx cCod hc.symm) (WfMor.pi1 hWfF hWfG)
          let hP := b5 cx.hPure cy.hPure cs.hPure cf.hPure cg.hPure
          let hDec : decodeDagMor st.arr (.pi1 xIdx yIdx sIdx fIdx gIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cs.hGet, cf.hGet, cg.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.pi1 xIdx yIdx sIdx fIdx gIdx) hWf hP hDec)
        | _, _, _, _, _, _ => none
      | _, _, _, _, _ => none
    | .pi2 xIdx yIdx sIdx fIdx gIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st sIdx,
            getMorCell st fIdx, getMorCell st gIdx with
      | some cx, some cy, some cs, some cf, some cg =>
        match expectFibOb st e.domIdx xIdx yIdx sIdx fIdx gIdx cx cy cs cf cg,
              eqNat? e.codIdx yIdx,
              eqNat? cf.domIdx xIdx, eqNat? cf.codIdx sIdx,
              eqNat? cg.domIdx yIdx, eqNat? cg.codIdx sIdx with
        | some ⟨cFib, ⟨hFib⟩⟩, some ⟨hc⟩, some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩ =>
          let raw := RawMor.pi2 cx.raw cy.raw cs.raw cf.raw cg.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd) (morCod_eq cf cs hfc) cf.hWf
          let hWfG := wfMor_cast_endpoints (morDom_eq cg cy hgd) (morCod_eq cg cs hgc) cg.hWf
          let hWf := wfMor_cast_endpoints ((ob_eq_of_getObRaw cDom.hGet cFib.hGet).trans hFib).symm
            (obCell_eq cy cCod hc.symm) (WfMor.pi2 hWfF hWfG)
          let hP := b5 cx.hPure cy.hPure cs.hPure cf.hPure cg.hPure
          let hDec : decodeDagMor st.arr (.pi2 xIdx yIdx sIdx fIdx gIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cs.hGet, cf.hGet, cg.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.pi2 xIdx yIdx sIdx fIdx gIdx) hWf hP hDec)
        | _, _, _, _, _, _ => none
      | _, _, _, _, _ => none
    | .fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st sIdx, getObCell st zIdx,
            getMorCell st fIdx, getMorCell st gIdx, getMorCell st uIdx, getMorCell st vIdx,
            getProofCell st pIdx with
      | some cx, some cy, some cs, some cz, some cf, some cg, some cu, some cv, some cp =>
        match eqNat? e.domIdx zIdx,
              expectFibOb st e.codIdx xIdx yIdx sIdx fIdx gIdx cx cy cs cf cg,
              eqNat? cf.domIdx xIdx, eqNat? cf.codIdx sIdx,
              eqNat? cg.domIdx yIdx, eqNat? cg.codIdx sIdx,
              eqNat? cu.domIdx zIdx, eqNat? cu.codIdx xIdx,
              eqNat? cv.domIdx zIdx, eqNat? cv.codIdx yIdx,
              eqNat? cp.domIdx zIdx, eqNat? cp.codIdx sIdx,
              expectCompMor st cp.lhsIdx zIdx xIdx sIdx fIdx uIdx cz cx cs cf cu,
              expectCompMor st cp.rhsIdx zIdx yIdx sIdx gIdx vIdx cz cy cs cg cv with
        | some ⟨hed⟩, some ⟨cFib, ⟨hFib⟩⟩,
          some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩,
          some ⟨hud⟩, some ⟨huc⟩, some ⟨hvd⟩, some ⟨hvc⟩,
          some ⟨hpd⟩, some ⟨hpc⟩, some ⟨cml, ⟨hml⟩⟩, some ⟨cmr, ⟨hmr⟩⟩ =>
          let raw := RawMor.fib cx.raw cy.raw cs.raw cz.raw cf.raw cg.raw cu.raw cv.raw cp.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd) (morCod_eq cf cs hfc) cf.hWf
          let hWfG := wfMor_cast_endpoints (morDom_eq cg cy hgd) (morCod_eq cg cs hgc) cg.hWf
          let hWfU := wfMor_cast_endpoints (morDom_eq cu cz hud) (morCod_eq cu cx huc) cu.hWf
          let hWfV := wfMor_cast_endpoints (morDom_eq cv cz hvd) (morCod_eq cv cy hvc) cv.hWf
          let hWfP := wfProof_cast_endpoints (proofDom_eq cp cz hpd) (proofCod_eq cp cs hpc)
            ((mor_eq_of_getMorRaw cp.hLhs cml.hGet).trans hml)
            ((mor_eq_of_getMorRaw cp.hRhs cmr.hGet).trans hmr) cp.hWf
          let hWf := wfMor_cast_endpoints (obCell_eq cz cDom hed.symm)
            ((ob_eq_of_getObRaw cCod.hGet cFib.hGet).trans hFib).symm
            (WfMor.fib hWfF hWfG hWfU hWfV hWfP)
          let hP := b9 cx.hPure cy.hPure cs.hPure cz.hPure cf.hPure cg.hPure cu.hPure cv.hPure cp.hPure
          let hDec : decodeDagMor st.arr (.fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cs.hGet, cz.hGet, cf.hGet, cg.hGet, cu.hGet, cv.hGet, cp.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx) hWf hP hDec)
        | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _, _, _, _ => none
    | .eval xIdx yIdx =>
      match getObCell st xIdx, getObCell st yIdx, matchFibOb st e.domIdx with
      | some cx, some cy, some mf =>
        match expectExpOb st mf.xIdx yIdx xIdx cy cx,
              expectProdOb st e.domIdx mf.xIdx xIdx mf.cx cx,
              eqNat? e.codIdx yIdx with
        | some ⟨cexp, ⟨hexp⟩⟩, some ⟨cprod, ⟨hprod⟩⟩, some ⟨hc⟩ =>
          let raw := RawMor.eval cx.raw cy.raw
          let hd : rawProd (.exp cy.raw cx.raw) cx.raw = cDom.raw := by
            have h1 := (ob_eq_of_getObRaw cDom.hGet cprod.hGet).trans hprod
            rw [ob_eq_of_getObRaw mf.cx.hGet cexp.hGet, hexp] at h1
            exact h1.symm
          let hWf := wfMor_cast_endpoints hd (obCell_eq cy cCod hc.symm) (WfMor.eval cx.hWf cy.hWf)
          let hP := boolAnd cx.hPure cy.hPure
          let hDec : decodeDagMor st.arr (.eval xIdx yIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.eval xIdx yIdx) hWf hP hDec)
        | _, _, _ => none
      | _, _, _ => none
    | .curry xIdx yIdx zIdx fIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st zIdx, getMorCell st fIdx with
      | some cx, some cy, some cz, some cf =>
        match eqNat? e.domIdx zIdx, expectExpOb st e.codIdx yIdx xIdx cy cx,
              expectProdOb st cf.domIdx zIdx xIdx cz cx, eqNat? cf.codIdx yIdx with
        | some ⟨hed⟩, some ⟨cexp, ⟨hexp⟩⟩, some ⟨cprod, ⟨hprod⟩⟩, some ⟨hfc⟩ =>
          let raw := RawMor.curry cx.raw cy.raw cz.raw cf.raw
          let hWfF := wfMor_cast_endpoints ((ob_eq_of_getObRaw cf.hDom cprod.hGet).trans hprod)
            (morCod_eq cf cy hfc) cf.hWf
          let hWf := wfMor_cast_endpoints (obCell_eq cz cDom hed.symm)
            ((ob_eq_of_getObRaw cCod.hGet cexp.hGet).trans hexp).symm
            (WfMor.curry cx.hWf cy.hWf cz.hWf hWfF)
          let hP := b4 cx.hPure cy.hPure cz.hPure cf.hPure
          let hDec : decodeDagMor st.arr (.curry xIdx yIdx zIdx fIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cz.hGet, cf.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.curry xIdx yIdx zIdx fIdx) hWf hP hDec)
        | _, _, _, _ => none
      | _, _, _, _ => none
    | .zero =>
      match matchTopOb st e.domIdx, matchNatOb st e.codIdx with
      | some ⟨cTop, ⟨hd⟩⟩, some ⟨cNat, ⟨hc⟩⟩ =>
        let hWf := wfMor_cast_endpoints
          ((ob_eq_of_getObRaw cDom.hGet cTop.hGet).trans hd).symm
          ((ob_eq_of_getObRaw cCod.hGet cNat.hGet).trans hc).symm WfMor.zero
        some (mkMorEntry st e.domIdx e.codIdx cDom cCod .zero .zero hWf rfl rfl)
      | _, _ => none
    | .suc =>
      match matchNatOb st e.domIdx, matchNatOb st e.codIdx with
      | some ⟨cN1, ⟨hd⟩⟩, some ⟨cN2, ⟨hc⟩⟩ =>
        let hWf := wfMor_cast_endpoints
          ((ob_eq_of_getObRaw cDom.hGet cN1.hGet).trans hd).symm
          ((ob_eq_of_getObRaw cCod.hGet cN2.hGet).trans hc).symm WfMor.suc
        some (mkMorEntry st e.domIdx e.codIdx cDom cCod .suc .suc hWf rfl rfl)
      | _, _ => none
    | .natRec xIdx zIdx sIdx =>
      match getObCell st xIdx, getMorCell st zIdx, getMorCell st sIdx,
            matchNatOb st e.domIdx with
      | some cx, some cz, some cs, some ⟨cNat, ⟨hd⟩⟩ =>
        match matchTopOb st cz.domIdx, eqNat? e.codIdx xIdx,
              eqNat? cz.codIdx xIdx, eqNat? cs.domIdx xIdx, eqNat? cs.codIdx xIdx with
        | some ⟨cTopZ, ⟨hzDom⟩⟩, some ⟨hec⟩, some ⟨hzc⟩, some ⟨hsd⟩, some ⟨hsc⟩ =>
          let raw := RawMor.natRec cx.raw cz.raw cs.raw
          let hWfZ := wfMor_cast_endpoints ((ob_eq_of_getObRaw cz.hDom cTopZ.hGet).trans hzDom)
            (morCod_eq cz cx hzc) cz.hWf
          let hWfS := wfMor_cast_endpoints (morDom_eq cs cx hsd) (morCod_eq cs cx hsc) cs.hWf
          let hWf := wfMor_cast_endpoints ((ob_eq_of_getObRaw cDom.hGet cNat.hGet).trans hd).symm
            (obCell_eq cx cCod hec.symm) (WfMor.natRec hWfZ hWfS)
          let hP := b3 cx.hPure cz.hPure cs.hPure
          let hDec : decodeDagMor st.arr (.natRec xIdx zIdx sIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cx.hGet, cz.hGet, cs.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.natRec xIdx zIdx sIdx) hWf hP hDec)
        | _, _, _, _, _ => none
      | _, _, _, _ => none
    | .true =>
      match matchTopOb st e.domIdx, matchOmegaOb st e.codIdx with
      | some ⟨cTop, ⟨hd⟩⟩, some ⟨cOm, ⟨hc⟩⟩ =>
        let hWf := wfMor_cast_endpoints
          ((ob_eq_of_getObRaw cDom.hGet cTop.hGet).trans hd).symm
          ((ob_eq_of_getObRaw cCod.hGet cOm.hGet).trans hc).symm WfMor.true
        some (mkMorEntry st e.domIdx e.codIdx cDom cCod .true .true hWf rfl rfl)
      | _, _ => none
    | .chi xIdx yIdx fIdx mIdx =>
      match getObCell st xIdx, getObCell st yIdx, getMorCell st fIdx, getProofCell st mIdx with
      | some cx, some cy, some cf, some cm =>
        match eqNat? e.domIdx yIdx, matchOmegaOb st e.codIdx,
              eqNat? cf.domIdx xIdx, eqNat? cf.codIdx yIdx,
              eqNat? cm.codIdx xIdx with
        | some ⟨hed⟩, some ⟨cOm, ⟨hec⟩⟩, some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hmc⟩ =>
          match expectFibOb st cm.domIdx xIdx xIdx yIdx fIdx fIdx cx cx cy cf cf,
                expectPi1Mor st cm.lhsIdx xIdx xIdx yIdx fIdx fIdx cx cx cy cf cf,
                expectPi2Mor st cm.rhsIdx xIdx xIdx yIdx fIdx fIdx cx cx cy cf cf with
          | some ⟨cFibM, ⟨hFibM⟩⟩, some ⟨cL, ⟨hL⟩⟩, some ⟨cR, ⟨hR⟩⟩ =>
            let raw := RawMor.chi cx.raw cy.raw cf.raw cm.raw
            let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd) (morCod_eq cf cy hfc) cf.hWf
            let hWfM := wfProof_cast_endpoints ((ob_eq_of_getObRaw cm.hDom cFibM.hGet).trans hFibM)
              (proofCod_eq cm cx hmc)
              ((mor_eq_of_getMorRaw cm.hLhs cL.hGet).trans hL)
              ((mor_eq_of_getMorRaw cm.hRhs cR.hGet).trans hR) cm.hWf
            let hWf := wfMor_cast_endpoints (obCell_eq cy cDom hed.symm)
              ((ob_eq_of_getObRaw cCod.hGet cOm.hGet).trans hec).symm (WfMor.chi hWfF hWfM)
            let hP := b4 cx.hPure cy.hPure cf.hPure cm.hPure
            let hDec : decodeDagMor st.arr (.chi xIdx yIdx fIdx mIdx) = some raw := by
              dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cf.hGet, cm.hGet]
            some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.chi xIdx yIdx fIdx mIdx) hWf hP hDec)
          | _, _, _ => none
        | _, _, _, _, _ => none
      | _, _, _, _ => none
    | .omega xIdx yIdx fIdx mIdx =>
      match getObCell st xIdx, getObCell st yIdx, getMorCell st fIdx, getProofCell st mIdx with
      | some cx, some cy, some cf, some cm =>
        match eqNat? e.codIdx xIdx, eqNat? cf.domIdx xIdx, eqNat? cf.codIdx yIdx,
              matchFibOb st e.domIdx, eqNat? cm.codIdx xIdx with
        | some ⟨hec⟩, some ⟨hfd⟩, some ⟨hfc⟩, some mfD, some ⟨hmc⟩ =>
          match matchTopOb st mfD.yIdx, matchOmegaOb st mfD.sIdx,
                expectChiMor st mfD.fIdx xIdx yIdx fIdx mIdx cx cy cf cm,
                matchTrueMor st mfD.gIdx,
                expectFibOb st cm.domIdx xIdx xIdx yIdx fIdx fIdx cx cx cy cf cf,
                expectPi1Mor st cm.lhsIdx xIdx xIdx yIdx fIdx fIdx cx cx cy cf cf,
                expectPi2Mor st cm.rhsIdx xIdx xIdx yIdx fIdx fIdx cx cx cy cf cf,
                eqNat? mfD.xIdx yIdx with
          | some ⟨cTopD, ⟨hTopD⟩⟩, some ⟨cOmD, ⟨hOmD⟩⟩, some ⟨cChiD, ⟨hChiD⟩⟩, some ⟨cTrueD, ⟨hTrueD⟩⟩,
            some ⟨cFibM, ⟨hFibM⟩⟩, some ⟨cL, ⟨hL⟩⟩, some ⟨cR, ⟨hR⟩⟩, some ⟨hdy⟩ =>
            let raw := RawMor.omega cx.raw cy.raw cf.raw cm.raw
            let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd) (morCod_eq cf cy hfc) cf.hWf
            let hWfM := wfProof_cast_endpoints ((ob_eq_of_getObRaw cm.hDom cFibM.hGet).trans hFibM)
              (proofCod_eq cm cx hmc)
              ((mor_eq_of_getMorRaw cm.hLhs cL.hGet).trans hL)
              ((mor_eq_of_getMorRaw cm.hRhs cR.hGet).trans hR) cm.hWf
            let hDomEq : cDom.raw = .fib cy.raw .top .omega (.chi cx.raw cy.raw cf.raw cm.raw) .true := by
              rw [ob_eq_of_getObRaw cDom.hGet mfD.c.hGet, mfD.hEq,
                obCell_eq mfD.cx cy hdy,
                ob_eq_of_getObRaw mfD.cy.hGet cTopD.hGet, hTopD,
                ob_eq_of_getObRaw mfD.cs.hGet cOmD.hGet, hOmD,
                mor_eq_of_getMorRaw mfD.cf.hGet cChiD.hGet, hChiD,
                mor_eq_of_getMorRaw mfD.cg.hGet cTrueD.hGet, hTrueD]
            let hWf := wfMor_cast_endpoints hDomEq.symm (obCell_eq cx cCod hec.symm)
              (WfMor.omega hWfF hWfM)
            let hP := b4 cx.hPure cy.hPure cf.hPure cm.hPure
            let hDec : decodeDagMor st.arr (.omega xIdx yIdx fIdx mIdx) = some raw := by
              dsimp only [decodeDagMor]; rw [cx.hGet, cy.hGet, cf.hGet, cm.hGet]
            some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.omega xIdx yIdx fIdx mIdx) hWf hP hDec)
          | _, _, _, _, _, _, _, _ => none
        | _, _, _, _, _ => none
      | _, _, _, _ => none
    | .im eIdx bIdx pIdx =>
      match getObCell st eIdx, getObCell st bIdx, getMorCell st pIdx with
      | some ce, some cb, some cp =>
        match eqNat? e.domIdx bIdx, matchOmegaOb st e.codIdx,
              eqNat? cp.domIdx eIdx, eqNat? cp.codIdx bIdx with
        | some ⟨hed⟩, some ⟨cOm, ⟨hec⟩⟩, some ⟨hpd⟩, some ⟨hpc⟩ =>
          let raw := RawMor.im ce.raw cb.raw cp.raw
          let hWfP := wfMor_cast_endpoints (morDom_eq cp ce hpd) (morCod_eq cp cb hpc) cp.hWf
          let hWf := wfMor_cast_endpoints (obCell_eq cb cDom hed.symm)
            ((ob_eq_of_getObRaw cCod.hGet cOm.hGet).trans hec).symm (WfMor.im hWfP)
          let hP := b3 ce.hPure cb.hPure cp.hPure
          let hDec : decodeDagMor st.arr (.im eIdx bIdx pIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [ce.hGet, cb.hGet, cp.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw (.im eIdx bIdx pIdx) hWf hP hDec)
        | _, _, _, _ => none
      | _, _, _ => none
    | .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx =>
      match getObCell st pIdx, getObCell st eIdx, getObCell st bIdx, getObCell st zIdx,
            getMorCell st prIdx, getMorCell st fIdx, getProofCell st hIdx, matchFibOb st e.domIdx with
      | some cp, some ce, some cb, some cz, some cpr, some cf, some ch, some mfDom =>
        match expectImCompOb st mfDom.yIdx eIdx bIdx prIdx ce cb cpr,
              expectProdOb st e.domIdx pIdx mfDom.yIdx cp mfDom.cy,
              eqNat? e.codIdx zIdx,
              checkImDescParamHResp st pIdx eIdx bIdx zIdx prIdx fIdx hIdx cp ce cb cz cpr cf ch with
        | some ⟨cim, ⟨him⟩⟩, some ⟨cprod, ⟨hprod⟩⟩, some ⟨hec⟩, some ⟨⟨hWfPr, hWfF, hWfH⟩⟩ =>
          let raw := RawMor.imDescParam cp.raw ce.raw cb.raw cz.raw cpr.raw cf.raw ch.raw
          let hDomEq : cDom.raw = rawProd cp.raw (rawImComp ce.raw cb.raw cpr.raw) :=
            (ob_eq_of_getObRaw cDom.hGet cprod.hGet).trans (hprod.trans (by
              rw [ob_eq_of_getObRaw mfDom.cy.hGet cim.hGet, him]))
          let hWf := wfMor_cast_endpoints hDomEq.symm (obCell_eq cz cCod hec.symm)
            (WfMor.imDescParam cp.hWf cz.hWf hWfPr hWfF hWfH)
          let hP := b7 cp.hPure ce.hPure cb.hPure cz.hPure cpr.hPure cf.hPure ch.hPure
          let hDec : decodeDagMor st.arr (.imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx) = some raw := by
            dsimp only [decodeDagMor]; rw [cp.hGet, ce.hGet, cb.hGet, cz.hGet, cpr.hGet, cf.hGet, ch.hGet]
          some (mkMorEntry st e.domIdx e.codIdx cDom cCod raw
            (.imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx) hWf hP hDec)
        | _, _, _, _ => none
      | _, _, _, _, _, _, _, _ => none

private def mkProofEntry (st : CheckedDag) (domIdx codIdx lhsIdx rhsIdx : Nat)
    (skel : DagProofSkel)
    (cDom : ObCell st.arr domIdx) (cCod : ObCell st.arr codIdx)
    (cLhs : MorCell st.arr lhsIdx) (cRhs : MorCell st.arr rhsIdx)
    (raw : RawProof)
    (hWf : WfProof raw cDom.raw cCod.raw cLhs.raw cRhs.raw)
    (hPure : raw.isPure = true)
    (hSkel : decodeDagProof st.arr skel = some raw) : CheckedStep st :=
  let hc : EntryConsistent st.arr (.proof raw skel domIdx codIdx lhsIdx rhsIdx
      cDom.raw cCod.raw cLhs.raw cRhs.raw hWf hPure) :=
    ⟨cDom.hGet, cCod.hGet, cLhs.hGet, cRhs.hGet, hSkel⟩
  ⟨.proof raw skel domIdx codIdx lhsIdx rhsIdx
    cDom.raw cCod.raw cLhs.raw cRhs.raw hWf hPure, hc⟩

private def checkDagProof (st : CheckedDag) (e : DagProofEntry) : Option (CheckedStep st) :=
  match getObCell st e.domIdx, getObCell st e.codIdx,
        getMorCell st e.lhsIdx, getMorCell st e.rhsIdx with
  | some cDom, some cCod, some cLhs, some cRhs =>
    match e.rule with
    | .refl fIdx =>
      match getMorCell st fIdx with
      | none => none
      | some cf =>
        match eqNat? e.domIdx cf.domIdx, eqNat? e.codIdx cf.codIdx,
              eqNat? e.lhsIdx fIdx, eqNat? e.rhsIdx fIdx with
        | some ⟨hd⟩, some ⟨hc⟩, some ⟨hl⟩, some ⟨hr⟩ =>
          let raw := RawProof.refl cDom.raw cCod.raw cf.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cDom hd.symm) (morCod_eq cf cCod hc.symm) cf.hWf
          let hWf := wfProof_cast_endpoints rfl rfl
            (morCell_eq cf cLhs hl.symm) (morCell_eq cf cRhs hr.symm) (WfProof.refl hWfF)
          some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.refl e.domIdx e.codIdx fIdx)
            cDom cCod cLhs cRhs raw hWf (b3 cDom.hPure cCod.hPure cf.hPure)
            (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cDom.hGet, cCod.hGet, cf.hGet]))
        | _, _, _, _ => none
    | .sym pIdx =>
      match getProofCell st pIdx with
      | none => none
      | some cp =>
        match eqNat? e.domIdx cp.domIdx, eqNat? e.codIdx cp.codIdx,
              eqNat? e.lhsIdx cp.rhsIdx, eqNat? e.rhsIdx cp.lhsIdx with
        | some ⟨hd⟩, some ⟨hc⟩, some ⟨hl⟩, some ⟨hr⟩ =>
          let raw := RawProof.sym cDom.raw cCod.raw cp.lhs cp.rhs cp.raw
          let hWfP := wfProof_cast_endpoints (proofDom_eq cp cDom hd.symm)
            (proofCod_eq cp cCod hc.symm) rfl rfl cp.hWf
          let hWf := wfProof_cast_endpoints rfl rfl
            (proofRhs_eq cp cLhs hl.symm) (proofLhs_eq cp cRhs hr.symm) (WfProof.sym hWfP)
          let hLP : cp.lhs.isPure = true := by rw [proofLhs_eq cp cRhs hr.symm]; exact cRhs.hPure
          let hRP : cp.rhs.isPure = true := by rw [proofRhs_eq cp cLhs hl.symm]; exact cLhs.hPure
          some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
            (.sym e.domIdx e.codIdx cp.lhsIdx cp.rhsIdx pIdx)
            cDom cCod cLhs cRhs raw hWf (b5 cDom.hPure cCod.hPure hLP hRP cp.hPure)
            (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                rw [cDom.hGet, cCod.hGet, cp.hLhs, cp.hRhs, cp.hGet]))
        | _, _, _, _ => none
    | .trans pIdx qIdx =>
      match getProofCell st pIdx, getProofCell st qIdx with
      | some cp, some cq =>
        match eqNat? e.domIdx cp.domIdx, eqNat? e.domIdx cq.domIdx,
              eqNat? e.codIdx cp.codIdx, eqNat? e.codIdx cq.codIdx,
              eqNat? e.lhsIdx cp.lhsIdx, eqNat? cp.rhsIdx cq.lhsIdx,
              eqNat? e.rhsIdx cq.rhsIdx, getMorCell st cp.rhsIdx with
        | some ⟨hd1⟩, some ⟨hd2⟩, some ⟨hc1⟩, some ⟨hc2⟩,
          some ⟨hl⟩, some ⟨hm⟩, some ⟨hr⟩, some cMid =>
          let raw := RawProof.trans cDom.raw cCod.raw cLhs.raw cMid.raw cRhs.raw cp.raw cq.raw
          let hWfP := wfProof_cast_endpoints (proofDom_eq cp cDom hd1.symm)
            (proofCod_eq cp cCod hc1.symm) (proofLhs_eq cp cLhs hl.symm) (proofRhs_eq cp cMid rfl) cp.hWf
          let hWfQ := wfProof_cast_endpoints (proofDom_eq cq cDom hd2.symm)
            (proofCod_eq cq cCod hc2.symm) (proofLhs_eq cq cMid hm.symm) (proofRhs_eq cq cRhs hr.symm) cq.hWf
          some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
            (.trans e.domIdx e.codIdx e.lhsIdx cp.rhsIdx e.rhsIdx pIdx qIdx)
            cDom cCod cLhs cRhs raw (WfProof.trans hWfP hWfQ)
            (b7 cDom.hPure cCod.hPure cLhs.hPure cMid.hPure cRhs.hPure cp.hPure cq.hPure)
            (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                rw [cDom.hGet, cCod.hGet, cLhs.hGet, cMid.hGet, cRhs.hGet, cp.hGet, cq.hGet]))
        | _, _, _, _, _, _, _, _ => none
      | _, _ => none
    | .cong pIdx qIdx =>
      match getProofCell st pIdx, getProofCell st qIdx with
      | some cp, some cq =>
        match eqNat? e.domIdx cq.domIdx, eqNat? cq.codIdx cp.domIdx, eqNat? e.codIdx cp.codIdx,
              getObCell st cq.codIdx,
              getMorCell st cp.lhsIdx, getMorCell st cp.rhsIdx,
              getMorCell st cq.lhsIdx, getMorCell st cq.rhsIdx with
        | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some cMid,
          some cf1, some cf2, some cg1, some cg2 =>
          match expectCompMor st e.lhsIdx e.domIdx cq.codIdx e.codIdx cp.lhsIdx cq.lhsIdx cDom cMid cCod cf1 cg1,
                expectCompMor st e.rhsIdx e.domIdx cq.codIdx e.codIdx cp.rhsIdx cq.rhsIdx cDom cMid cCod cf2 cg2 with
          | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
            let raw := RawProof.cong cDom.raw cMid.raw cCod.raw cf1.raw cf2.raw cg1.raw cg2.raw cp.raw cq.raw
            let hWfP := wfProof_cast_endpoints (proofDom_eq cp cMid hy.symm)
              (proofCod_eq cp cCod hz.symm) (proofLhs_eq cp cf1 rfl) (proofRhs_eq cp cf2 rfl) cp.hWf
            let hWfQ := wfProof_cast_endpoints (proofDom_eq cq cDom hx.symm)
              (proofCod_eq cq cMid rfl) (proofLhs_eq cq cg1 rfl) (proofRhs_eq cq cg2 rfl) cq.hWf
            let hWf := wfProof_cast_endpoints rfl rfl
              ((mor_eq_of_getMorRaw cLhs.hGet cL.hGet).trans hl).symm
              ((mor_eq_of_getMorRaw cRhs.hGet cR.hGet).trans hr).symm
              (WfProof.cong hWfP hWfQ)
            some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
              (.cong e.domIdx cq.codIdx e.codIdx cp.lhsIdx cp.rhsIdx cq.lhsIdx cq.rhsIdx pIdx qIdx)
              cDom cCod cLhs cRhs raw hWf
              (b9 cDom.hPure cMid.hPure cCod.hPure cf1.hPure cf2.hPure cg1.hPure cg2.hPure cp.hPure cq.hPure)
              (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                  rw [cDom.hGet, cMid.hGet, cCod.hGet, cf1.hGet, cf2.hGet, cg1.hGet, cg2.hGet, cp.hGet, cq.hGet]))
          | _, _ => none
        | _, _, _, _, _, _, _, _ => none
      | _, _ => none
    | .ass fIdx gIdx hIdx =>
      match getMorCell st fIdx, getMorCell st gIdx, getMorCell st hIdx with
      | some cf, some cg, some ch =>
        match eqNat? e.domIdx ch.domIdx, eqNat? ch.codIdx cg.domIdx,
              eqNat? cg.codIdx cf.domIdx, eqNat? e.codIdx cf.codIdx,
              getObCell st cg.domIdx, getObCell st cf.domIdx,
              matchCompMor st e.lhsIdx, matchCompMor st e.rhsIdx with
        | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hu⟩, some cY, some cZ, some ml, some mr =>
          match expectCompMor st ml.fIdx cg.domIdx cf.domIdx e.codIdx fIdx gIdx cY cZ cCod cf cg,
                expectCompMor st mr.gIdx e.domIdx cg.domIdx cf.domIdx gIdx hIdx cDom cY cZ cg ch with
          | some ⟨cfg, ⟨hfg⟩⟩, some ⟨cgh, ⟨hgh⟩⟩ =>
            match expectCompMor st e.lhsIdx e.domIdx cg.domIdx e.codIdx ml.fIdx hIdx cDom cY cCod cfg ch,
                  expectCompMor st e.rhsIdx e.domIdx cf.domIdx e.codIdx fIdx mr.gIdx cDom cZ cCod cf cgh with
            | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
              let raw := RawProof.ass cDom.raw cY.raw cZ.raw cCod.raw cf.raw cg.raw ch.raw
              let hWfF := wfMor_cast_endpoints (morDom_eq cf cZ rfl) (morCod_eq cf cCod hu.symm) cf.hWf
              let hWfG := wfMor_cast_endpoints (morDom_eq cg cY rfl) (morCod_eq cg cZ hz) cg.hWf
              let hWfH := wfMor_cast_endpoints (morDom_eq ch cDom hx.symm) (morCod_eq ch cY hy) ch.hWf
              let hLhsEq : cLhs.raw = .comp cDom.raw cY.raw cCod.raw
                  (.comp cY.raw cZ.raw cCod.raw cf.raw cg.raw) ch.raw := by
                rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hfg]
              let hRhsEq : cRhs.raw = .comp cDom.raw cZ.raw cCod.raw
                  cf.raw (.comp cDom.raw cY.raw cZ.raw cg.raw ch.raw) := by
                rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hr, hgh]
              let hWf := wfProof_cast_endpoints rfl rfl hLhsEq.symm hRhsEq.symm
                (WfProof.ass hWfF hWfG hWfH)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.ass e.domIdx cg.domIdx cf.domIdx e.codIdx fIdx gIdx hIdx)
                cDom cCod cLhs cRhs raw hWf
                (b7 cDom.hPure cY.hPure cZ.hPure cCod.hPure cf.hPure cg.hPure ch.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [cDom.hGet, cY.hGet, cZ.hGet, cCod.hGet, cf.hGet, cg.hGet, ch.hGet]))
            | _, _ => none
          | _, _ => none
        | _, _, _, _, _, _, _, _ => none
      | _, _, _ => none
    | .leftId fIdx =>
      match getMorCell st fIdx, matchCompMor st e.lhsIdx with
      | some cf, some ml =>
        match eqNat? e.domIdx cf.domIdx, eqNat? e.codIdx cf.codIdx,
              eqNat? e.rhsIdx fIdx, expectIdMor st ml.fIdx e.codIdx cCod,
              expectCompMor st e.lhsIdx e.domIdx e.codIdx e.codIdx ml.fIdx fIdx cDom cCod cCod ml.cf cf with
        | some ⟨hd⟩, some ⟨hc⟩, some ⟨hr⟩, some ⟨cid, ⟨hid⟩⟩, some ⟨cL, ⟨hl⟩⟩ =>
          let raw := RawProof.leftId cDom.raw cCod.raw cf.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cDom hd.symm) (morCod_eq cf cCod hc.symm) cf.hWf
          let hEqL : cLhs.raw = .comp cDom.raw cCod.raw cCod.raw (.id cCod.raw) cf.raw := by
            rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, mor_eq_of_getMorRaw ml.cf.hGet cid.hGet, hid]
          let hWf := wfProof_cast_endpoints rfl rfl hEqL.symm (morCell_eq cf cRhs hr.symm)
            (WfProof.leftId hWfF)
          some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.leftId e.domIdx e.codIdx fIdx)
            cDom cCod cLhs cRhs raw hWf (b3 cDom.hPure cCod.hPure cf.hPure)
            (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cDom.hGet, cCod.hGet, cf.hGet]))
        | _, _, _, _, _ => none
      | _, _ => none
    | .rightId fIdx =>
      match getMorCell st fIdx, matchCompMor st e.lhsIdx with
      | some cf, some ml =>
        match eqNat? e.domIdx cf.domIdx, eqNat? e.codIdx cf.codIdx,
              eqNat? e.rhsIdx fIdx, expectIdMor st ml.gIdx e.domIdx cDom,
              expectCompMor st e.lhsIdx e.domIdx e.domIdx e.codIdx fIdx ml.gIdx cDom cDom cCod cf ml.cg with
        | some ⟨hd⟩, some ⟨hc⟩, some ⟨hr⟩, some ⟨cid, ⟨hid⟩⟩, some ⟨cL, ⟨hl⟩⟩ =>
          let raw := RawProof.rightId cDom.raw cCod.raw cf.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cDom hd.symm) (morCod_eq cf cCod hc.symm) cf.hWf
          let hEqL : cLhs.raw = .comp cDom.raw cDom.raw cCod.raw cf.raw (.id cDom.raw) := by
            rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, mor_eq_of_getMorRaw ml.cg.hGet cid.hGet, hid]
          let hWf := wfProof_cast_endpoints rfl rfl hEqL.symm (morCell_eq cf cRhs hr.symm)
            (WfProof.rightId hWfF)
          some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.rightId e.domIdx e.codIdx fIdx)
            cDom cCod cLhs cRhs raw hWf (b3 cDom.hPure cCod.hPure cf.hPure)
            (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cDom.hGet, cCod.hGet, cf.hGet]))
        | _, _, _, _, _ => none
      | _, _ => none
    | .term xIdx fIdx gIdx =>
      match getObCell st xIdx, getMorCell st fIdx, getMorCell st gIdx with
      | some cx, some cf, some cg =>
        match eqNat? e.domIdx xIdx, matchTopOb st e.codIdx,
              eqNat? e.lhsIdx fIdx, eqNat? e.rhsIdx gIdx,
              eqNat? cf.domIdx xIdx, matchTopOb st cf.codIdx,
              eqNat? cg.domIdx xIdx, matchTopOb st cg.codIdx with
        | some ⟨hd⟩, some ⟨cTopE, ⟨htop⟩⟩, some ⟨hl⟩, some ⟨hr⟩,
          some ⟨hfd⟩, some ⟨cTopF, ⟨hfc⟩⟩, some ⟨hgd⟩, some ⟨cTopG, ⟨hgc⟩⟩ =>
          let raw := RawProof.term cx.raw cf.raw cg.raw
          let hWfF := wfMor_cast_endpoints (morDom_eq cf cx hfd)
            ((ob_eq_of_getObRaw cf.hCod cTopF.hGet).trans hfc) cf.hWf
          let hWfG := wfMor_cast_endpoints (morDom_eq cg cx hgd)
            ((ob_eq_of_getObRaw cg.hCod cTopG.hGet).trans hgc) cg.hWf
          let hWf := wfProof_cast_endpoints (obCell_eq cx cDom hd.symm)
            ((ob_eq_of_getObRaw cCod.hGet cTopE.hGet).trans htop).symm
            (morCell_eq cf cLhs hl.symm) (morCell_eq cg cRhs hr.symm) (WfProof.term hWfF hWfG)
          some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.term xIdx fIdx gIdx)
            cDom cCod cLhs cRhs raw hWf (b3 cx.hPure cf.hPure cg.hPure)
            (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cx.hGet, cf.hGet, cg.hGet]))
        | _, _, _, _, _, _, _, _ => none
      | _, _, _ => none
    | .pi1Pi2 fIdx gIdx =>
      match getMorCell st fIdx, getMorCell st gIdx, matchFibOb st e.domIdx with
      | some cf, some cg, some mf =>
        match eqNat? cf.domIdx mf.xIdx, eqNat? cf.codIdx e.codIdx,
              eqNat? cg.domIdx mf.yIdx, eqNat? cg.codIdx e.codIdx,
              expectFibOb st e.domIdx mf.xIdx mf.yIdx e.codIdx fIdx gIdx mf.cx mf.cy cCod cf cg,
              matchCompMor st e.lhsIdx, matchCompMor st e.rhsIdx with
        | some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩, some ⟨cFib, ⟨hFib⟩⟩, some ml, some mr =>
          match expectPi1Mor st ml.gIdx mf.xIdx mf.yIdx e.codIdx fIdx gIdx mf.cx mf.cy cCod cf cg,
                expectPi2Mor st mr.gIdx mf.xIdx mf.yIdx e.codIdx fIdx gIdx mf.cx mf.cy cCod cf cg with
          | some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
            match expectCompMor st e.lhsIdx e.domIdx mf.xIdx e.codIdx fIdx ml.gIdx cDom mf.cx cCod cf cpi1,
                  expectCompMor st e.rhsIdx e.domIdx mf.yIdx e.codIdx gIdx mr.gIdx cDom mf.cy cCod cg cpi2 with
            | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
              let raw := RawProof.pi1Pi2 mf.cx.raw mf.cy.raw cCod.raw cf.raw cg.raw
              let hWfF := wfMor_cast_endpoints (morDom_eq cf mf.cx hfd) (morCod_eq cf cCod hfc) cf.hWf
              let hWfG := wfMor_cast_endpoints (morDom_eq cg mf.cy hgd) (morCod_eq cg cCod hgc) cg.hWf
              let hDomEq : cDom.raw = .fib mf.cx.raw mf.cy.raw cCod.raw cf.raw cg.raw :=
                (ob_eq_of_getObRaw cDom.hGet cFib.hGet).trans hFib
              let hEqL : cLhs.raw = .comp (.fib mf.cx.raw mf.cy.raw cCod.raw cf.raw cg.raw) mf.cx.raw cCod.raw
                  cf.raw (.pi1 mf.cx.raw mf.cy.raw cCod.raw cf.raw cg.raw) := by
                rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hDomEq, hpi1]
              let hEqR : cRhs.raw = .comp (.fib mf.cx.raw mf.cy.raw cCod.raw cf.raw cg.raw) mf.cy.raw cCod.raw
                  cg.raw (.pi2 mf.cx.raw mf.cy.raw cCod.raw cf.raw cg.raw) := by
                rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hr, hDomEq, hpi2]
              let hWf := wfProof_cast_endpoints hDomEq.symm rfl hEqL.symm hEqR.symm
                (WfProof.pi1Pi2 hWfF hWfG)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.pi1Pi2 mf.xIdx mf.yIdx e.codIdx fIdx gIdx)
                cDom cCod cLhs cRhs raw hWf
                (b5 mf.cx.hPure mf.cy.hPure cCod.hPure cf.hPure cg.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [mf.cx.hGet, mf.cy.hGet, cCod.hGet, cf.hGet, cg.hGet]))
            | _, _ => none
          | _, _ => none
        | _, _, _, _, _, _, _ => none
      | _, _, _ => none
    | .fib1 pIdx =>
      match getProofCell st pIdx with
      | none => none
      | some cp =>
        match matchCompMor st cp.lhsIdx, matchCompMor st cp.rhsIdx, matchCompMor st e.lhsIdx with
        | some mpl, some mpr, some ml =>
          match eqNat? e.domIdx cp.domIdx, eqNat? e.codIdx mpl.yIdx, eqNat? e.rhsIdx mpl.gIdx,
                eqNat? mpl.xIdx cp.domIdx, eqNat? mpl.zIdx cp.codIdx,
                eqNat? mpr.xIdx cp.domIdx, eqNat? mpr.zIdx cp.codIdx,
                expectPi1Mor st ml.fIdx mpl.yIdx mpr.yIdx mpl.zIdx mpl.fIdx mpr.fIdx
                  mpl.cy mpr.cy mpl.cz mpl.cf mpr.cf,
                expectFibMor st ml.gIdx mpl.yIdx mpr.yIdx mpl.zIdx mpl.xIdx
                  mpl.fIdx mpr.fIdx mpl.gIdx mpr.gIdx pIdx
                  mpl.cy mpr.cy mpl.cz mpl.cx mpl.cf mpr.cf mpl.cg mpr.cg cp,
                expectFibOb st ml.yIdx mpl.yIdx mpr.yIdx mpl.zIdx mpl.fIdx mpr.fIdx
                  mpl.cy mpr.cy mpl.cz mpl.cf mpr.cf with
          | some ⟨hd⟩, some ⟨hc⟩, some ⟨hr⟩, some ⟨hlx⟩, some ⟨hlz⟩, some ⟨hrx⟩, some ⟨hrz⟩,
            some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cfib, ⟨hfib⟩⟩, some ⟨cFibOb, ⟨hFibOb⟩⟩ =>
            match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx ml.fIdx ml.gIdx
                    cDom cFibOb cCod cpi1 cfib with
            | none => none
            | some ⟨cL, ⟨hL⟩⟩ =>
              let raw := RawProof.fib1 mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cx.raw
                mpl.cf.raw mpr.cf.raw mpl.cg.raw mpr.cg.raw cp.raw
              let mplComp := wfMor_comp_endpoints (wfMor_cast_raw mpl.hEq mpl.c.hWf)
              let mprComp := wfMor_comp_endpoints (wfMor_cast_raw mpr.hEq mpr.c.hWf)
              let hWfF := mplComp.2.2.1
              let hWfG := wfMor_cast_endpoints rfl (obCell_eq mpr.cz mpl.cz (hrz.trans hlz.symm))
                mprComp.2.2.1
              let hWfU := mplComp.2.2.2
              let hWfV := wfMor_cast_endpoints (obCell_eq mpr.cx mpl.cx (hrx.trans hlx.symm)) rfl
                mprComp.2.2.2
              let hWfP := wfProof_cast_endpoints
                (proofDom_eq cp mpl.cx hlx.symm)
                (proofCod_eq cp mpl.cz hlz.symm)
                ((mor_eq_of_getMorRaw cp.hLhs mpl.c.hGet).trans mpl.hEq)
                ((mor_eq_of_getMorRaw cp.hRhs mpr.c.hGet).trans (by
                  rw [mpr.hEq, obCell_eq mpr.cx mpl.cx (hrx.trans hlx.symm),
                    obCell_eq mpr.cz mpl.cz (hrz.trans hlz.symm)]))
                cp.hWf
              let hEqL : cLhs.raw = .comp mpl.cx.raw
                  (.fib mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cf.raw mpr.cf.raw) mpl.cy.raw
                  (.pi1 mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cf.raw mpr.cf.raw)
                  (.fib mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cx.raw
                    mpl.cf.raw mpr.cf.raw mpl.cg.raw mpr.cg.raw cp.raw) := by
                rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hL,
                  obCell_eq cDom mpl.cx (hd.trans hlx.symm),
                  obCell_eq cCod mpl.cy hc, hFibOb, hpi1, hfib]
              let hWf := wfProof_cast_endpoints
                (obCell_eq mpl.cx cDom (hlx.trans hd.symm))
                (obCell_eq mpl.cy cCod hc.symm)
                hEqL.symm (morCell_eq mpl.cg cRhs hr.symm)
                (WfProof.fib1 hWfF hWfG hWfU hWfV hWfP)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.fib1 mpl.yIdx mpr.yIdx mpl.zIdx mpl.xIdx mpl.fIdx mpr.fIdx mpl.gIdx mpr.gIdx pIdx)
                cDom cCod cLhs cRhs raw hWf
                (b9 mpl.cy.hPure mpr.cy.hPure mpl.cz.hPure mpl.cx.hPure
                  mpl.cf.hPure mpr.cf.hPure mpl.cg.hPure mpr.cg.hPure cp.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [mpl.cy.hGet, mpr.cy.hGet, mpl.cz.hGet, mpl.cx.hGet,
                      mpl.cf.hGet, mpr.cf.hGet, mpl.cg.hGet, mpr.cg.hGet, cp.hGet]))
          | _, _, _, _, _, _, _, _, _, _ => none
        | _, _, _ => none
    | .fib2 pIdx =>
      match getProofCell st pIdx with
      | none => none
      | some cp =>
        match matchCompMor st cp.lhsIdx, matchCompMor st cp.rhsIdx, matchCompMor st e.lhsIdx with
        | some mpl, some mpr, some ml =>
          match eqNat? e.domIdx cp.domIdx, eqNat? e.codIdx mpr.yIdx, eqNat? e.rhsIdx mpr.gIdx,
                eqNat? mpl.xIdx cp.domIdx, eqNat? mpl.zIdx cp.codIdx,
                eqNat? mpr.xIdx cp.domIdx, eqNat? mpr.zIdx cp.codIdx,
                expectPi2Mor st ml.fIdx mpl.yIdx mpr.yIdx mpl.zIdx mpl.fIdx mpr.fIdx
                  mpl.cy mpr.cy mpl.cz mpl.cf mpr.cf,
                expectFibMor st ml.gIdx mpl.yIdx mpr.yIdx mpl.zIdx mpl.xIdx
                  mpl.fIdx mpr.fIdx mpl.gIdx mpr.gIdx pIdx
                  mpl.cy mpr.cy mpl.cz mpl.cx mpl.cf mpr.cf mpl.cg mpr.cg cp,
                expectFibOb st ml.yIdx mpl.yIdx mpr.yIdx mpl.zIdx mpl.fIdx mpr.fIdx
                  mpl.cy mpr.cy mpl.cz mpl.cf mpr.cf with
          | some ⟨hd⟩, some ⟨hc⟩, some ⟨hr⟩, some ⟨hlx⟩, some ⟨hlz⟩, some ⟨hrx⟩, some ⟨hrz⟩,
            some ⟨cpi2, ⟨hpi2⟩⟩, some ⟨cfib, ⟨hfib⟩⟩, some ⟨cFibOb, ⟨hFibOb⟩⟩ =>
            match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx ml.fIdx ml.gIdx
                    cDom cFibOb cCod cpi2 cfib with
            | none => none
            | some ⟨cL, ⟨hL⟩⟩ =>
              let raw := RawProof.fib2 mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cx.raw
                mpl.cf.raw mpr.cf.raw mpl.cg.raw mpr.cg.raw cp.raw
              let mplComp := wfMor_comp_endpoints (wfMor_cast_raw mpl.hEq mpl.c.hWf)
              let mprComp := wfMor_comp_endpoints (wfMor_cast_raw mpr.hEq mpr.c.hWf)
              let hWfF := mplComp.2.2.1
              let hWfG := wfMor_cast_endpoints rfl (obCell_eq mpr.cz mpl.cz (hrz.trans hlz.symm))
                mprComp.2.2.1
              let hWfU := mplComp.2.2.2
              let hWfV := wfMor_cast_endpoints (obCell_eq mpr.cx mpl.cx (hrx.trans hlx.symm)) rfl
                mprComp.2.2.2
              let hWfP := wfProof_cast_endpoints
                (proofDom_eq cp mpl.cx hlx.symm)
                (proofCod_eq cp mpl.cz hlz.symm)
                ((mor_eq_of_getMorRaw cp.hLhs mpl.c.hGet).trans mpl.hEq)
                ((mor_eq_of_getMorRaw cp.hRhs mpr.c.hGet).trans (by
                  rw [mpr.hEq, obCell_eq mpr.cx mpl.cx (hrx.trans hlx.symm),
                    obCell_eq mpr.cz mpl.cz (hrz.trans hlz.symm)]))
                cp.hWf
              let hEqL : cLhs.raw = .comp mpl.cx.raw
                  (.fib mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cf.raw mpr.cf.raw) mpr.cy.raw
                  (.pi2 mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cf.raw mpr.cf.raw)
                  (.fib mpl.cy.raw mpr.cy.raw mpl.cz.raw mpl.cx.raw
                    mpl.cf.raw mpr.cf.raw mpl.cg.raw mpr.cg.raw cp.raw) := by
                rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hL,
                  obCell_eq cDom mpl.cx (hd.trans hlx.symm),
                  obCell_eq cCod mpr.cy hc, hFibOb, hpi2, hfib]
              let hWf := wfProof_cast_endpoints
                (obCell_eq mpl.cx cDom (hlx.trans hd.symm))
                (obCell_eq mpr.cy cCod hc.symm)
                hEqL.symm (morCell_eq mpr.cg cRhs hr.symm)
                (WfProof.fib2 hWfF hWfG hWfU hWfV hWfP)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.fib2 mpl.yIdx mpr.yIdx mpl.zIdx mpl.xIdx mpl.fIdx mpr.fIdx mpl.gIdx mpr.gIdx pIdx)
                cDom cCod cLhs cRhs raw hWf
                (b9 mpl.cy.hPure mpr.cy.hPure mpl.cz.hPure mpl.cx.hPure
                  mpl.cf.hPure mpr.cf.hPure mpl.cg.hPure mpr.cg.hPure cp.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [mpl.cy.hGet, mpr.cy.hGet, mpl.cz.hGet, mpl.cx.hGet,
                      mpl.cf.hGet, mpr.cf.hGet, mpl.cg.hGet, mpr.cg.hGet, cp.hGet]))
          | _, _, _, _, _, _, _, _, _, _ => none
        | _, _, _ => none
    | .fibUnique fIdx gIdx aIdx bIdx p1Idx p2Idx =>
      match getMorCell st fIdx, getMorCell st gIdx, getMorCell st aIdx, getMorCell st bIdx,
            getProofCell st p1Idx, getProofCell st p2Idx, matchFibOb st e.codIdx with
      | some cf, some cg, some ca, some cb, some cp1, some cp2, some mf =>
        match eqNat? e.lhsIdx aIdx, eqNat? e.rhsIdx bIdx,
              eqNat? cf.domIdx mf.xIdx, eqNat? cf.codIdx mf.sIdx,
              eqNat? cg.domIdx mf.yIdx, eqNat? cg.codIdx mf.sIdx,
              expectFibOb st e.codIdx mf.xIdx mf.yIdx mf.sIdx fIdx gIdx mf.cx mf.cy mf.cs cf cg,
              eqNat? cp1.domIdx e.domIdx, eqNat? cp1.codIdx mf.xIdx,
              eqNat? cp2.domIdx e.domIdx, eqNat? cp2.codIdx mf.yIdx,
              matchCompMor st cp1.lhsIdx, matchCompMor st cp2.lhsIdx with
        | some ⟨hla⟩, some ⟨hrb⟩, some ⟨hfd⟩, some ⟨hfc⟩, some ⟨hgd⟩, some ⟨hgc⟩,
          some ⟨cFib, ⟨hFib⟩⟩, some ⟨hp1d⟩, some ⟨hp1c⟩, some ⟨hp2d⟩, some ⟨hp2c⟩,
          some mc1L, some mc2L =>
          match expectPi1Mor st mc1L.fIdx mf.xIdx mf.yIdx mf.sIdx fIdx gIdx mf.cx mf.cy mf.cs cf cg,
                expectPi2Mor st mc2L.fIdx mf.xIdx mf.yIdx mf.sIdx fIdx gIdx mf.cx mf.cy mf.cs cf cg with
          | some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
            match expectCompMor st cp1.lhsIdx e.domIdx e.codIdx mf.xIdx mc1L.fIdx aIdx cDom cFib mf.cx cpi1 ca,
                  expectCompMor st cp1.rhsIdx e.domIdx e.codIdx mf.xIdx mc1L.fIdx bIdx cDom cFib mf.cx cpi1 cb,
                  expectCompMor st cp2.lhsIdx e.domIdx e.codIdx mf.yIdx mc2L.fIdx aIdx cDom cFib mf.cy cpi2 ca,
                  expectCompMor st cp2.rhsIdx e.domIdx e.codIdx mf.yIdx mc2L.fIdx bIdx cDom cFib mf.cy cpi2 cb,
                  eqNat? ca.domIdx e.domIdx, eqNat? ca.codIdx e.codIdx,
                  eqNat? cb.domIdx e.domIdx, eqNat? cb.codIdx e.codIdx with
            | some ⟨c1L, ⟨h1L⟩⟩, some ⟨c1R, ⟨h1R⟩⟩, some ⟨c2L, ⟨h2L⟩⟩, some ⟨c2R, ⟨h2R⟩⟩,
              some ⟨had⟩, some ⟨hac⟩, some ⟨hbd⟩, some ⟨hbc⟩ =>
              let raw := RawProof.fibUnique mf.cx.raw mf.cy.raw mf.cs.raw cDom.raw
                cf.raw cg.raw ca.raw cb.raw cp1.raw cp2.raw
              let hCodEq : cCod.raw = .fib mf.cx.raw mf.cy.raw mf.cs.raw cf.raw cg.raw :=
                (ob_eq_of_getObRaw cCod.hGet cFib.hGet).trans hFib
              let hWfF := wfMor_cast_endpoints (morDom_eq cf mf.cx hfd) (morCod_eq cf mf.cs hfc) cf.hWf
              let hWfG := wfMor_cast_endpoints (morDom_eq cg mf.cy hgd) (morCod_eq cg mf.cs hgc) cg.hWf
              let hWfA := wfMor_cast_endpoints (morDom_eq ca cDom had)
                ((morCod_eq ca cCod hac).trans hCodEq) ca.hWf
              let hWfB := wfMor_cast_endpoints (morDom_eq cb cDom hbd)
                ((morCod_eq cb cCod hbc).trans hCodEq) cb.hWf
              let hWfP1 := wfProof_cast_endpoints
                (proofDom_eq cp1 cDom hp1d) (proofCod_eq cp1 mf.cx hp1c)
                (by rw [mor_eq_of_getMorRaw cp1.hLhs c1L.hGet, h1L,
                  ob_eq_of_getObRaw cFib.hGet cCod.hGet, hCodEq, hpi1])
                (by rw [mor_eq_of_getMorRaw cp1.hRhs c1R.hGet, h1R,
                  ob_eq_of_getObRaw cFib.hGet cCod.hGet, hCodEq, hpi1])
                cp1.hWf
              let hWfP2 := wfProof_cast_endpoints
                (proofDom_eq cp2 cDom hp2d) (proofCod_eq cp2 mf.cy hp2c)
                (by rw [mor_eq_of_getMorRaw cp2.hLhs c2L.hGet, h2L,
                  ob_eq_of_getObRaw cFib.hGet cCod.hGet, hCodEq, hpi2])
                (by rw [mor_eq_of_getMorRaw cp2.hRhs c2R.hGet, h2R,
                  ob_eq_of_getObRaw cFib.hGet cCod.hGet, hCodEq, hpi2])
                cp2.hWf
              let hWf := wfProof_cast_endpoints rfl hCodEq.symm
                (morCell_eq ca cLhs hla.symm) (morCell_eq cb cRhs hrb.symm)
                (WfProof.fibUnique hWfF hWfG hWfA hWfB hWfP1 hWfP2)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.fibUnique mf.xIdx mf.yIdx mf.sIdx e.domIdx fIdx gIdx aIdx bIdx p1Idx p2Idx)
                cDom cCod cLhs cRhs raw hWf
                (b10 mf.cx.hPure mf.cy.hPure mf.cs.hPure cDom.hPure
                  cf.hPure cg.hPure ca.hPure cb.hPure cp1.hPure cp2.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [mf.cx.hGet, mf.cy.hGet, mf.cs.hGet, cDom.hGet,
                      cf.hGet, cg.hGet, ca.hGet, cb.hGet, cp1.hGet, cp2.hGet]))
            | _, _, _, _, _, _, _, _ => none
          | _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _, _ => none
    | .curryEval xIdx yIdx zIdx fIdx qIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st zIdx,
            getMorCell st fIdx, getProofCell st qIdx, matchCompMor st e.lhsIdx with
      | some cx, some cy, some cz, some cf, some cq, some mcL =>
        match mcL.cg.skel with
        | .fib expYXIdx _ _ _ _ _ uArrPi1Idx _ _ =>
          match matchCompMor st uArrPi1Idx with
          | none => none
          | some mcAP =>
            let curryIdx := mcAP.fIdx
            match expectProdOb st e.domIdx zIdx xIdx cz cx,
                  eqNat? e.codIdx yIdx, eqNat? e.rhsIdx fIdx,
                  eqNat? cf.domIdx e.domIdx, eqNat? cf.codIdx yIdx,
                  expectExpOb st expYXIdx yIdx xIdx cy cx,
                  expectCurryMor st curryIdx xIdx yIdx zIdx fIdx cx cy cz cf with
            | some ⟨cpZX, ⟨hpZX⟩⟩, some ⟨hcod⟩, some ⟨hrhs⟩, some ⟨hfd⟩, some ⟨hfc⟩,
              some ⟨cexp, ⟨hexp⟩⟩, some ⟨ccurry, ⟨hcurry⟩⟩ =>
              match checkCurryAppShape st xIdx yIdx zIdx expYXIdx curryIdx qIdx e.lhsIdx
                      cx cy cz cexp ccurry cq cLhs hexp with
              | none => none
              | some ⟨⟨_, hWfQ, hEvalEq⟩⟩ =>
                let raw := RawProof.curryEval cx.raw cy.raw cz.raw cf.raw cq.raw
                let hDomEq : cDom.raw = rawProd cz.raw cx.raw :=
                  (ob_eq_of_getObRaw cDom.hGet cpZX.hGet).trans hpZX
                let hCfDom : cf.dom = cpZX.raw :=
                  ob_eq_of_getObRaw (by rw [← hfd]; exact cf.hDom) cpZX.hGet
                let hWfF := wfMor_cast_endpoints (hCfDom.trans hpZX) (morCod_eq cf cy hfc) cf.hWf
                let hLhsEq : cLhs.raw =
                    .comp (rawProd cz.raw cx.raw)
                      (.fib (.exp cy.raw cx.raw) cx.raw .top (.bang (.exp cy.raw cx.raw)) (.bang cx.raw)) cy.raw
                      (.eval cx.raw cy.raw)
                      (.fib (.exp cy.raw cx.raw) cx.raw .top (rawProd cz.raw cx.raw)
                        (.bang (.exp cy.raw cx.raw)) (.bang cx.raw)
                        (.comp (rawProd cz.raw cx.raw) cz.raw (.exp cy.raw cx.raw)
                          (.curry cx.raw cy.raw cz.raw cf.raw) (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)))
                        (.pi2 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw)) cq.raw) := by
                  rw [hEvalEq, hcurry]
                let hQ' : WfProof cq.raw (rawProd cz.raw cx.raw) .top
                    (.comp (rawProd cz.raw cx.raw) (.exp cy.raw cx.raw) .top
                      (.bang (.exp cy.raw cx.raw))
                      (.comp (rawProd cz.raw cx.raw) cz.raw (.exp cy.raw cx.raw)
                        (.curry cx.raw cy.raw cz.raw cf.raw) (.pi1 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))))
                    (.comp (rawProd cz.raw cx.raw) cx.raw .top
                      (.bang cx.raw) (.pi2 cz.raw cx.raw .top (.bang cz.raw) (.bang cx.raw))) := by
                  rw [← hcurry]; exact hWfQ
                let hWf := wfProof_cast_endpoints hDomEq.symm (obCell_eq cy cCod hcod.symm)
                  hLhsEq.symm (morCell_eq cf cRhs hrhs.symm)
                  (WfProof.curryEval cx.hWf cy.hWf cz.hWf hWfF hQ')
                some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                  (.curryEval xIdx yIdx zIdx fIdx qIdx)
                  cDom cCod cLhs cRhs raw hWf
                  (b5 cx.hPure cy.hPure cz.hPure cf.hPure cq.hPure)
                  (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                      rw [cx.hGet, cy.hGet, cz.hGet, cf.hGet, cq.hGet]))
            | _, _, _, _, _, _, _ => none
        | .id .. | .comp .. | .bang .. | .pi1 .. | .pi2 .. | .eval .. | .curry ..
        | .zero | .suc | .natRec .. | .true | .chi .. | .omega .. | .im .. | .imDescParam .. => none
      | _, _, _, _, _, _ => none
    | .curryUnique xIdx yIdx zIdx fIdx gIdx qIdx pIdx =>
      match getObCell st xIdx, getObCell st yIdx, getObCell st zIdx,
            getMorCell st fIdx, getMorCell st gIdx, getProofCell st qIdx, getProofCell st pIdx with
      | some cx, some cy, some cz, some cf, some cg, some cq, some cp =>
        match eqNat? e.domIdx zIdx, expectExpOb st e.codIdx yIdx xIdx cy cx,
              eqNat? e.lhsIdx gIdx,
              expectCurryMor st e.rhsIdx xIdx yIdx zIdx fIdx cx cy cz cf,
              expectProdOb st cp.domIdx zIdx xIdx cz cx, eqNat? cp.codIdx yIdx,
              eqNat? cp.rhsIdx fIdx, eqNat? cf.domIdx cp.domIdx, eqNat? cf.codIdx yIdx,
              getMorCell st cp.lhsIdx with
        | some ⟨hdom⟩, some ⟨cexp, ⟨hexp⟩⟩, some ⟨hlhs⟩, some ⟨ccurry, ⟨hcurry⟩⟩,
          some ⟨cpZX, ⟨hpZX⟩⟩, some ⟨hpc⟩, some ⟨hpr⟩, some ⟨hfd⟩, some ⟨hfc⟩, some cCpLhs =>
          match checkCurryAppShape st xIdx yIdx zIdx e.codIdx gIdx qIdx cp.lhsIdx
                  cx cy cz cexp cg cq cCpLhs hexp with
          | none => none
          | some ⟨⟨hWfG, hWfQ, hEvalEq⟩⟩ =>
            let raw := RawProof.curryUnique cx.raw cy.raw cz.raw cf.raw cg.raw cq.raw cp.raw
            let hCodEq : cCod.raw = .exp cy.raw cx.raw :=
              (ob_eq_of_getObRaw cCod.hGet cexp.hGet).trans hexp
            let hCfDom : cf.dom = cpZX.raw :=
              ob_eq_of_getObRaw (by rw [← hfd]; exact cf.hDom) cpZX.hGet
            let hWfF := wfMor_cast_endpoints (hCfDom.trans hpZX) (morCod_eq cf cy hfc) cf.hWf
            let hWfP := wfProof_cast_endpoints
              ((ob_eq_of_getObRaw cp.hDom cpZX.hGet).trans hpZX)
              (proofCod_eq cp cy hpc)
              ((mor_eq_of_getMorRaw cp.hLhs cCpLhs.hGet).trans hEvalEq)
              (proofRhs_eq cp cf hpr) cp.hWf
            let hWf := wfProof_cast_endpoints (obCell_eq cz cDom hdom.symm) hCodEq.symm
              (morCell_eq cg cLhs hlhs.symm)
              ((mor_eq_of_getMorRaw cRhs.hGet ccurry.hGet).trans hcurry).symm
              (WfProof.curryUnique cx.hWf cy.hWf cz.hWf hWfF hWfG hWfQ hWfP)
            some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
              (.curryUnique xIdx yIdx zIdx fIdx gIdx qIdx pIdx)
              cDom cCod cLhs cRhs raw hWf
              (b7 cx.hPure cy.hPure cz.hPure cf.hPure cg.hPure cq.hPure cp.hPure)
              (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                  rw [cx.hGet, cy.hGet, cz.hGet, cf.hGet, cg.hGet, cq.hGet, cp.hGet]))
        | _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _, _ => none
    | .recZ xIdx zIdx sIdx =>
      match getObCell st xIdx, getMorCell st zIdx, getMorCell st sIdx,
            matchTopOb st e.domIdx, matchCompMor st e.lhsIdx with
      | some cx, some cz, some cs, some ⟨cDomTop, ⟨hdom⟩⟩, some ml =>
        match eqNat? e.codIdx xIdx, eqNat? e.rhsIdx zIdx,
              matchNatOb st ml.yIdx, matchTopOb st cz.domIdx, eqNat? cz.codIdx xIdx,
              eqNat? cs.domIdx xIdx, eqNat? cs.codIdx xIdx,
              expectNatRecMor st ml.fIdx xIdx zIdx sIdx cx cz cs,
              matchZeroMor st ml.gIdx with
        | some ⟨hc⟩, some ⟨hr⟩, some ⟨cNat, ⟨hnat⟩⟩, some ⟨cTopZ, ⟨hzd⟩⟩, some ⟨hzc⟩,
          some ⟨hsd⟩, some ⟨hsc⟩, some ⟨cnr, ⟨hnr⟩⟩, some ⟨czero, ⟨hzero⟩⟩ =>
          match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx ml.fIdx ml.gIdx
                  cDom cNat cCod cnr czero with
          | none => none
          | some ⟨cL, ⟨hl⟩⟩ =>
            let raw := RawProof.recZ cx.raw cz.raw cs.raw
            let hWfZ := wfMor_cast_endpoints ((ob_eq_of_getObRaw cz.hDom cTopZ.hGet).trans hzd)
              (morCod_eq cz cx hzc) cz.hWf
            let hWfS := wfMor_cast_endpoints (morDom_eq cs cx hsd) (morCod_eq cs cx hsc) cs.hWf
            let hDomEq : cDom.raw = .top := (ob_eq_of_getObRaw cDom.hGet cDomTop.hGet).trans hdom
            let hLhsEq : cLhs.raw = .comp .top .nat cx.raw (.natRec cx.raw cz.raw cs.raw) .zero := by
              rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hDomEq, hnat, obCell_eq cCod cx hc, hnr, hzero]
            let hWf := wfProof_cast_endpoints hDomEq.symm (obCell_eq cx cCod hc.symm)
              hLhsEq.symm (morCell_eq cz cRhs hr.symm) (WfProof.recZ hWfZ hWfS)
            some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.recZ xIdx zIdx sIdx)
              cDom cCod cLhs cRhs raw hWf (b3 cx.hPure cz.hPure cs.hPure)
              (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cx.hGet, cz.hGet, cs.hGet]))
        | _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _ => none
    | .recS xIdx zIdx sIdx =>
      match getObCell st xIdx, getMorCell st zIdx, getMorCell st sIdx,
            matchNatOb st e.domIdx, matchCompMor st e.lhsIdx, matchCompMor st e.rhsIdx with
      | some cx, some cz, some cs, some ⟨cDomNat, ⟨hdom⟩⟩, some ml, some mr =>
        match eqNat? e.codIdx xIdx, matchTopOb st cz.domIdx, eqNat? cz.codIdx xIdx,
              eqNat? cs.domIdx xIdx, eqNat? cs.codIdx xIdx,
              matchNatOb st ml.yIdx, eqNat? mr.yIdx xIdx, eqNat? mr.fIdx sIdx,
              eqNat? mr.gIdx ml.fIdx,
              expectNatRecMor st ml.fIdx xIdx zIdx sIdx cx cz cs,
              matchSucMor st ml.gIdx with
        | some ⟨hc⟩, some ⟨cTopZ, ⟨hzd⟩⟩, some ⟨hzc⟩, some ⟨hsd⟩, some ⟨hsc⟩,
          some ⟨cNat, ⟨hnat⟩⟩, some ⟨hry⟩, some ⟨hmrf⟩, some ⟨hmrg⟩,
          some ⟨cnr, ⟨hnr⟩⟩, some ⟨csuc, ⟨hsuc⟩⟩ =>
          match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx ml.fIdx ml.gIdx cDom cNat cCod cnr csuc,
                expectCompMor st e.rhsIdx e.domIdx xIdx e.codIdx sIdx ml.fIdx cDom cx cCod cs cnr with
          | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
            let raw := RawProof.recS cx.raw cz.raw cs.raw
            let hWfZ := wfMor_cast_endpoints ((ob_eq_of_getObRaw cz.hDom cTopZ.hGet).trans hzd)
              (morCod_eq cz cx hzc) cz.hWf
            let hWfS := wfMor_cast_endpoints (morDom_eq cs cx hsd) (morCod_eq cs cx hsc) cs.hWf
            let hDomEq : cDom.raw = .nat := (ob_eq_of_getObRaw cDom.hGet cDomNat.hGet).trans hdom
            let hLhsEq : cLhs.raw = .comp .nat .nat cx.raw (.natRec cx.raw cz.raw cs.raw) .suc := by
              rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hDomEq, hnat, obCell_eq cCod cx hc, hnr, hsuc]
            let hRhsEq : cRhs.raw = .comp .nat cx.raw cx.raw cs.raw (.natRec cx.raw cz.raw cs.raw) := by
              rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hr, hDomEq, obCell_eq cCod cx hc, hnr]
            let _ := hry; let _ := hmrf; let _ := hmrg
            let hWf := wfProof_cast_endpoints hDomEq.symm (obCell_eq cx cCod hc.symm)
              hLhsEq.symm hRhsEq.symm (WfProof.recS hWfZ hWfS)
            some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.recS xIdx zIdx sIdx)
              cDom cCod cLhs cRhs raw hWf (b3 cx.hPure cz.hPure cs.hPure)
              (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cx.hGet, cz.hGet, cs.hGet]))
          | _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _ => none
    | .recUnique xIdx zIdx sIdx fIdx pzIdx psIdx =>
      match getObCell st xIdx, getMorCell st zIdx, getMorCell st sIdx,
            getMorCell st fIdx, getProofCell st pzIdx, getProofCell st psIdx with
      | some cx, some cz, some cs, some cf, some cpz, some cps =>
        match matchNatOb st e.domIdx, eqNat? e.codIdx xIdx, eqNat? e.lhsIdx fIdx,
              expectNatRecMor st e.rhsIdx xIdx zIdx sIdx cx cz cs,
              matchTopOb st cz.domIdx, eqNat? cz.codIdx xIdx,
              eqNat? cs.domIdx xIdx, eqNat? cs.codIdx xIdx,
              matchNatOb st cf.domIdx, eqNat? cf.codIdx xIdx,
              matchTopOb st cpz.domIdx, eqNat? cpz.codIdx xIdx, eqNat? cpz.rhsIdx zIdx,
              matchCompMor st cpz.lhsIdx,
              matchNatOb st cps.domIdx, eqNat? cps.codIdx xIdx,
              matchCompMor st cps.lhsIdx, matchCompMor st cps.rhsIdx with
        | some ⟨cDomNat, ⟨hdom⟩⟩, some ⟨hc⟩, some ⟨hlhs⟩, some ⟨cnr, ⟨hnr⟩⟩,
          some ⟨cTopZ, ⟨hzd⟩⟩, some ⟨hzc⟩, some ⟨hsd⟩, some ⟨hsc⟩,
          some ⟨cNatF, ⟨hfd⟩⟩, some ⟨hfc⟩,
          some ⟨cTop, ⟨hpzd⟩⟩, some ⟨hpzc⟩, some ⟨hpzr⟩, some mpzl,
          some ⟨cNat, ⟨hpsd⟩⟩, some ⟨hpsc⟩, some mpsl, some mpsr =>
          match matchNatOb st mpzl.yIdx, matchZeroMor st mpzl.gIdx,
                matchNatOb st mpsl.yIdx, matchSucMor st mpsl.gIdx with
          | some ⟨cN1, ⟨hn1⟩⟩, some ⟨czero, ⟨hzero⟩⟩, some ⟨cN2, ⟨hn2⟩⟩, some ⟨csuc, ⟨hsuc⟩⟩ =>
            match expectCompMor st cpz.lhsIdx cpz.domIdx mpzl.yIdx xIdx fIdx mpzl.gIdx cTop cN1 cx cf czero,
                  expectCompMor st cps.lhsIdx cps.domIdx mpsl.yIdx xIdx fIdx mpsl.gIdx cNat cN2 cx cf csuc,
                  expectCompMor st cps.rhsIdx cps.domIdx xIdx xIdx sIdx fIdx cNat cx cx cs cf with
            | some ⟨cpzL, ⟨hpzL⟩⟩, some ⟨cpsL, ⟨hpsL⟩⟩, some ⟨cpsR, ⟨hpsR⟩⟩ =>
              let raw := RawProof.recUnique cx.raw cz.raw cs.raw cf.raw cpz.raw cps.raw
              let hWfZ := wfMor_cast_endpoints ((ob_eq_of_getObRaw cz.hDom cTopZ.hGet).trans hzd)
                (morCod_eq cz cx hzc) cz.hWf
              let hWfS := wfMor_cast_endpoints (morDom_eq cs cx hsd) (morCod_eq cs cx hsc) cs.hWf
              let hWfF := wfMor_cast_endpoints ((ob_eq_of_getObRaw cf.hDom cNatF.hGet).trans hfd)
                (morCod_eq cf cx hfc) cf.hWf
              let hWfPz := wfProof_cast_endpoints
                ((ob_eq_of_getObRaw cpz.hDom cTop.hGet).trans hpzd)
                (proofCod_eq cpz cx hpzc)
                (by rw [mor_eq_of_getMorRaw cpz.hLhs cpzL.hGet, hpzL, hpzd, hn1, hzero])
                (proofRhs_eq cpz cz hpzr) cpz.hWf
              let hWfPs := wfProof_cast_endpoints
                ((ob_eq_of_getObRaw cps.hDom cNat.hGet).trans hpsd)
                (proofCod_eq cps cx hpsc)
                (by rw [mor_eq_of_getMorRaw cps.hLhs cpsL.hGet, hpsL, hpsd, hn2, hsuc])
                (by rw [mor_eq_of_getMorRaw cps.hRhs cpsR.hGet, hpsR, hpsd])
                cps.hWf
              let hWf := wfProof_cast_endpoints
                ((ob_eq_of_getObRaw cDom.hGet cDomNat.hGet).trans hdom).symm
                (obCell_eq cx cCod hc.symm)
                (morCell_eq cf cLhs hlhs.symm)
                ((mor_eq_of_getMorRaw cRhs.hGet cnr.hGet).trans hnr).symm
                (WfProof.recUnique hWfZ hWfS hWfF hWfPz hWfPs)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.recUnique xIdx zIdx sIdx fIdx pzIdx psIdx)
                cDom cCod cLhs cRhs raw hWf
                (b6 cx.hPure cz.hPure cs.hPure cf.hPure cpz.hPure cps.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [cx.hGet, cz.hGet, cs.hGet, cf.hGet, cpz.hGet, cps.hGet]))
            | _, _, _ => none
          | _, _, _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _ => none
    | .chiComm fIdx mIdx =>
      match getMorCell st fIdx, getProofCell st mIdx,
            matchCompMor st e.lhsIdx, matchCompMor st e.rhsIdx with
      | some cf, some cm, some ml, some mr =>
        match eqNat? cf.domIdx e.domIdx, eqNat? cf.codIdx ml.yIdx, matchOmegaOb st e.codIdx,
              matchTopOb st mr.yIdx,
              expectChiMor st ml.fIdx e.domIdx ml.yIdx fIdx mIdx cDom ml.cy cf cm,
              matchTrueMor st mr.fIdx, expectBangMor st mr.gIdx e.domIdx cDom,
              expectFibOb st cm.domIdx e.domIdx e.domIdx ml.yIdx fIdx fIdx cDom cDom ml.cy cf cf,
              eqNat? cm.codIdx e.domIdx,
              expectPi1Mor st cm.lhsIdx e.domIdx e.domIdx ml.yIdx fIdx fIdx cDom cDom ml.cy cf cf,
              expectPi2Mor st cm.rhsIdx e.domIdx e.domIdx ml.yIdx fIdx fIdx cDom cDom ml.cy cf cf with
        | some ⟨hfd⟩, some ⟨hfc⟩, some ⟨cOmE, ⟨hcod⟩⟩, some ⟨cTop, ⟨htop⟩⟩,
          some ⟨cchi, ⟨hchi⟩⟩, some ⟨ctrue, ⟨htrue⟩⟩, some ⟨cbang, ⟨hbang⟩⟩,
          some ⟨cfib, ⟨hfib⟩⟩, some ⟨hmc⟩, some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
          match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx ml.fIdx fIdx cDom ml.cy cCod cchi cf,
                expectCompMor st e.rhsIdx e.domIdx mr.yIdx e.codIdx mr.fIdx mr.gIdx cDom cTop cCod ctrue cbang with
          | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
            let raw := RawProof.chiComm cDom.raw ml.cy.raw cf.raw cm.raw
            let hWfF := wfMor_cast_endpoints (morDom_eq cf cDom hfd) (morCod_eq cf ml.cy hfc) cf.hWf
            let hWfM := wfProof_cast_endpoints ((ob_eq_of_getObRaw cm.hDom cfib.hGet).trans hfib)
              (proofCod_eq cm cDom hmc)
              ((mor_eq_of_getMorRaw cm.hLhs cpi1.hGet).trans hpi1)
              ((mor_eq_of_getMorRaw cm.hRhs cpi2.hGet).trans hpi2) cm.hWf
            let hCodEq : cCod.raw = .omega := (ob_eq_of_getObRaw cCod.hGet cOmE.hGet).trans hcod
            let hLhsEq : cLhs.raw = .comp cDom.raw ml.cy.raw .omega
                (.chi cDom.raw ml.cy.raw cf.raw cm.raw) cf.raw := by
              rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hCodEq, hchi]
            let hRhsEq : cRhs.raw = .comp cDom.raw .top .omega .true (.bang cDom.raw) := by
              rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hr, htop, hCodEq, htrue, hbang]
            let hWf := wfProof_cast_endpoints rfl hCodEq.symm hLhsEq.symm hRhsEq.symm
              (WfProof.chiComm hWfF hWfM)
            some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.chiComm e.domIdx ml.yIdx fIdx mIdx)
              cDom cCod cLhs cRhs raw hWf (b4 cDom.hPure ml.cy.hPure cf.hPure cm.hPure)
              (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                  rw [cDom.hGet, ml.cy.hGet, cf.hGet, cm.hGet]))
          | _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _ => none
    | .omegaFactor fIdx mIdx =>
      match getMorCell st fIdx, getProofCell st mIdx,
            matchCompMor st e.lhsIdx, matchFibOb st e.domIdx with
      | some cf, some cm, some ml, some mfD =>
        match eqNat? e.codIdx mfD.xIdx, eqNat? cf.domIdx ml.yIdx, eqNat? cf.codIdx e.codIdx,
              matchTopOb st mfD.yIdx, matchOmegaOb st mfD.sIdx,
              expectChiMor st mfD.fIdx ml.yIdx e.codIdx fIdx mIdx ml.cy cCod cf cm,
              matchTrueMor st mfD.gIdx,
              expectOmegaMor st ml.gIdx ml.yIdx e.codIdx fIdx mIdx ml.cy cCod cf cm,
              expectFibOb st cm.domIdx ml.yIdx ml.yIdx e.codIdx fIdx fIdx ml.cy ml.cy cCod cf cf,
              eqNat? cm.codIdx ml.yIdx,
              expectPi1Mor st cm.lhsIdx ml.yIdx ml.yIdx e.codIdx fIdx fIdx ml.cy ml.cy cCod cf cf,
              expectPi2Mor st cm.rhsIdx ml.yIdx ml.yIdx e.codIdx fIdx fIdx ml.cy ml.cy cCod cf cf with
        | some ⟨hcod⟩, some ⟨hfd⟩, some ⟨hfc⟩,
          some ⟨cTop, ⟨htop⟩⟩, some ⟨cOm, ⟨hom⟩⟩, some ⟨cchi, ⟨hchi⟩⟩, some ⟨ctrue, ⟨htrue⟩⟩,
          some ⟨com, ⟨homeg⟩⟩, some ⟨cfibM, ⟨hfibM⟩⟩, some ⟨hmc⟩, some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cpi2, ⟨hpi2⟩⟩ =>
          match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx fIdx ml.gIdx cDom ml.cy cCod cf com,
                expectPi1Mor st e.rhsIdx mfD.xIdx mfD.yIdx mfD.sIdx mfD.fIdx mfD.gIdx
                  mfD.cx mfD.cy mfD.cs mfD.cf mfD.cg with
          | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
            let raw := RawProof.omegaFactor ml.cy.raw cCod.raw cf.raw cm.raw
            let hWfF := wfMor_cast_endpoints (morDom_eq cf ml.cy hfd) (morCod_eq cf cCod hfc) cf.hWf
            let hWfM := wfProof_cast_endpoints ((ob_eq_of_getObRaw cm.hDom cfibM.hGet).trans hfibM)
              (proofCod_eq cm ml.cy hmc)
              ((mor_eq_of_getMorRaw cm.hLhs cpi1.hGet).trans hpi1)
              ((mor_eq_of_getMorRaw cm.hRhs cpi2.hGet).trans hpi2) cm.hWf
            let hDomEq : cDom.raw = .fib cCod.raw .top .omega (.chi ml.cy.raw cCod.raw cf.raw cm.raw) .true := by
              rw [ob_eq_of_getObRaw cDom.hGet mfD.c.hGet, mfD.hEq,
                obCell_eq mfD.cx cCod hcod.symm,
                ob_eq_of_getObRaw mfD.cy.hGet cTop.hGet, htop,
                ob_eq_of_getObRaw mfD.cs.hGet cOm.hGet, hom,
                mor_eq_of_getMorRaw mfD.cf.hGet cchi.hGet, hchi,
                mor_eq_of_getMorRaw mfD.cg.hGet ctrue.hGet, htrue]
            let hLhsEq : cLhs.raw = .comp (.fib cCod.raw .top .omega (.chi ml.cy.raw cCod.raw cf.raw cm.raw) .true)
                ml.cy.raw cCod.raw cf.raw (.omega ml.cy.raw cCod.raw cf.raw cm.raw) := by
              rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hDomEq, homeg]
            let hRhsEq : cRhs.raw = .pi1 cCod.raw .top .omega (.chi ml.cy.raw cCod.raw cf.raw cm.raw) .true := by
              rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hr,
                obCell_eq mfD.cx cCod hcod.symm,
                ob_eq_of_getObRaw mfD.cy.hGet cTop.hGet, htop,
                ob_eq_of_getObRaw mfD.cs.hGet cOm.hGet, hom,
                mor_eq_of_getMorRaw mfD.cf.hGet cchi.hGet, hchi,
                mor_eq_of_getMorRaw mfD.cg.hGet ctrue.hGet, htrue]
            let hWf := wfProof_cast_endpoints hDomEq.symm rfl hLhsEq.symm hRhsEq.symm
              (WfProof.omegaFactor hWfF hWfM)
            some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.omegaFactor ml.yIdx e.codIdx fIdx mIdx)
              cDom cCod cLhs cRhs raw hWf (b4 ml.cy.hPure cCod.hPure cf.hPure cm.hPure)
              (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                  rw [ml.cy.hGet, cCod.hGet, cf.hGet, cm.hGet]))
          | _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _ => none
    | .chiUnique yIdx fIdx gIdx uIdx vIdx p1Idx p2Idx =>
      match getObCell st yIdx, getMorCell st fIdx, getMorCell st gIdx,
            getMorCell st uIdx, getMorCell st vIdx,
            getProofCell st p1Idx, getProofCell st p2Idx with
      | some cy, some cf, some cg, some cu, some cv, some cp1, some cp2 =>
        match eqNat? e.domIdx yIdx, matchOmegaOb st e.codIdx,
              eqNat? e.lhsIdx fIdx, eqNat? e.rhsIdx gIdx,
              eqNat? cf.domIdx yIdx, matchOmegaOb st cf.codIdx,
              eqNat? cg.domIdx yIdx, matchOmegaOb st cg.codIdx,
              matchFibOb st cu.domIdx, matchFibOb st cu.codIdx,
              eqNat? cv.domIdx cu.codIdx, eqNat? cv.codIdx cu.domIdx,
              eqNat? cp1.domIdx cu.domIdx, eqNat? cp1.codIdx yIdx,
              eqNat? cp2.domIdx cu.codIdx, eqNat? cp2.codIdx yIdx,
              matchCompMor st cp1.lhsIdx, matchCompMor st cp2.lhsIdx with
        | some ⟨hdom⟩, some ⟨cCodOm, ⟨hcod⟩⟩, some ⟨hlhs⟩, some ⟨hrhs⟩,
          some ⟨hfd⟩, some ⟨cfCodOm, ⟨hfc⟩⟩, some ⟨hgd⟩, some ⟨cgCodOm, ⟨hgc⟩⟩,
          some mfF, some mfG, some ⟨hvd⟩, some ⟨hvc⟩,
          some ⟨hp1d⟩, some ⟨hp1c⟩, some ⟨hp2d⟩, some ⟨hp2c⟩,
          some mp1L, some mp2L =>
          match matchTopOb st mfF.yIdx, matchOmegaOb st mfF.sIdx, eqNat? mfF.xIdx yIdx,
                eqNat? mfF.fIdx fIdx, matchTrueMor st mfF.gIdx,
                matchTopOb st mfG.yIdx, matchOmegaOb st mfG.sIdx, eqNat? mfG.xIdx yIdx,
                eqNat? mfG.fIdx gIdx, matchTrueMor st mfG.gIdx with
          | some ⟨cTopF, ⟨htopF⟩⟩, some ⟨cOmF, ⟨homF⟩⟩, some ⟨hfx⟩, some ⟨hff⟩, some ⟨ctrueF, ⟨htrueF⟩⟩,
            some ⟨cTopG, ⟨htopG⟩⟩, some ⟨cOmG, ⟨homG⟩⟩, some ⟨hgx⟩, some ⟨hgf⟩, some ⟨ctrueG, ⟨htrueG⟩⟩ =>
            match expectPi1Mor st mp1L.fIdx yIdx mfG.yIdx mfG.sIdx mfG.fIdx mfG.gIdx cy cTopG cOmG mfG.cf ctrueG,
                  expectPi1Mor st cp1.rhsIdx yIdx mfF.yIdx mfF.sIdx mfF.fIdx mfF.gIdx cy cTopF cOmF mfF.cf ctrueF,
                  expectPi1Mor st mp2L.fIdx yIdx mfF.yIdx mfF.sIdx mfF.fIdx mfF.gIdx cy cTopF cOmF mfF.cf ctrueF,
                  expectPi1Mor st cp2.rhsIdx yIdx mfG.yIdx mfG.sIdx mfG.fIdx mfG.gIdx cy cTopG cOmG mfG.cf ctrueG,
                  expectCompMor st cp1.lhsIdx cu.domIdx cu.codIdx yIdx mp1L.fIdx uIdx mfF.c mfG.c cy mp1L.cf cu,
                  expectCompMor st cp2.lhsIdx cu.codIdx cu.domIdx yIdx mp2L.fIdx vIdx mfG.c mfF.c cy mp2L.cf cv with
            | some ⟨c1pG, ⟨h1pG⟩⟩, some ⟨c1pF, ⟨h1pF⟩⟩, some ⟨c2pF, ⟨h2pF⟩⟩, some ⟨c2pG, ⟨h2pG⟩⟩,
              some ⟨c1L, ⟨h1L⟩⟩, some ⟨c2L, ⟨h2L⟩⟩ =>
              let raw := RawProof.chiUnique cy.raw cf.raw cg.raw cu.raw cv.raw cp1.raw cp2.raw
              let hWfF := wfMor_cast_endpoints (morDom_eq cf cy hfd)
                ((ob_eq_of_getObRaw cf.hCod cfCodOm.hGet).trans hfc) cf.hWf
              let hWfG := wfMor_cast_endpoints (morDom_eq cg cy hgd)
                ((ob_eq_of_getObRaw cg.hCod cgCodOm.hGet).trans hgc) cg.hWf
              let hFibFEq : mfF.c.raw = .fib cy.raw .top .omega cf.raw .true := by
                rw [mfF.hEq, obCell_eq mfF.cx cy hfx, ob_eq_of_getObRaw mfF.cy.hGet cTopF.hGet, htopF,
                  ob_eq_of_getObRaw mfF.cs.hGet cOmF.hGet, homF,
                  morCell_eq mfF.cf cf hff, mor_eq_of_getMorRaw mfF.cg.hGet ctrueF.hGet, htrueF]
              let hFibGEq : mfG.c.raw = .fib cy.raw .top .omega cg.raw .true := by
                rw [mfG.hEq, obCell_eq mfG.cx cy hgx, ob_eq_of_getObRaw mfG.cy.hGet cTopG.hGet, htopG,
                  ob_eq_of_getObRaw mfG.cs.hGet cOmG.hGet, homG,
                  morCell_eq mfG.cf cg hgf, mor_eq_of_getMorRaw mfG.cg.hGet ctrueG.hGet, htrueG]
              let hWfU := wfMor_cast_endpoints
                ((ob_eq_of_getObRaw cu.hDom mfF.c.hGet).trans hFibFEq)
                ((ob_eq_of_getObRaw cu.hCod mfG.c.hGet).trans hFibGEq) cu.hWf
              let hWfV := wfMor_cast_endpoints
                ((ob_eq_of_getObRaw (by rw [← hvd]; exact cv.hDom) mfG.c.hGet).trans hFibGEq)
                ((ob_eq_of_getObRaw (by rw [← hvc]; exact cv.hCod) mfF.c.hGet).trans hFibFEq) cv.hWf
              let hWfP1 := wfProof_cast_endpoints
                ((ob_eq_of_getObRaw (by rw [← hp1d]; exact cp1.hDom) mfF.c.hGet).trans hFibFEq)
                (proofCod_eq cp1 cy hp1c)
                (by rw [mor_eq_of_getMorRaw cp1.hLhs c1L.hGet, h1L, hFibFEq, hFibGEq,
                  mor_eq_of_getMorRaw mp1L.cf.hGet c1pG.hGet, h1pG, htopG, homG,
                  morCell_eq mfG.cf cg hgf, htrueG])
                (by rw [mor_eq_of_getMorRaw cp1.hRhs c1pF.hGet, h1pF, htopF, homF,
                  morCell_eq mfF.cf cf hff, htrueF])
                cp1.hWf
              let hWfP2 := wfProof_cast_endpoints
                ((ob_eq_of_getObRaw (by rw [← hp2d]; exact cp2.hDom) mfG.c.hGet).trans hFibGEq)
                (proofCod_eq cp2 cy hp2c)
                (by rw [mor_eq_of_getMorRaw cp2.hLhs c2L.hGet, h2L, hFibGEq, hFibFEq,
                  mor_eq_of_getMorRaw mp2L.cf.hGet c2pF.hGet, h2pF, htopF, homF,
                  morCell_eq mfF.cf cf hff, htrueF])
                (by rw [mor_eq_of_getMorRaw cp2.hRhs c2pG.hGet, h2pG, htopG, homG,
                  morCell_eq mfG.cf cg hgf, htrueG])
                cp2.hWf
              let hWf := wfProof_cast_endpoints
                (obCell_eq cy cDom hdom.symm)
                ((ob_eq_of_getObRaw cCod.hGet cCodOm.hGet).trans hcod).symm
                (morCell_eq cf cLhs hlhs.symm) (morCell_eq cg cRhs hrhs.symm)
                (WfProof.chiUnique hWfF hWfG hWfU hWfV hWfP1 hWfP2)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.chiUnique yIdx fIdx gIdx uIdx vIdx p1Idx p2Idx)
                cDom cCod cLhs cRhs raw hWf
                (b7 cy.hPure cf.hPure cg.hPure cu.hPure cv.hPure cp1.hPure cp2.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [cy.hGet, cf.hGet, cg.hGet, cu.hGet, cv.hGet, cp1.hGet, cp2.hGet]))
            | _, _, _, _, _, _ => none
          | _, _, _, _, _, _, _, _, _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _, _ => none
    | .imIntro pIdx =>
      match getMorCell st pIdx, matchCompMor st e.lhsIdx, matchCompMor st e.rhsIdx with
      | some cp, some ml, some mr =>
        match eqNat? e.domIdx cp.domIdx, matchOmegaOb st e.codIdx,
              getObCell st cp.codIdx, matchTopOb st mr.yIdx with
        | some ⟨hdom⟩, some ⟨cOmE, ⟨hcod⟩⟩, some cB, some ⟨cTop, ⟨htop⟩⟩ =>
          match expectImMor st ml.fIdx e.domIdx cp.codIdx pIdx cDom cB cp,
                matchTrueMor st mr.fIdx,
                expectBangMor st mr.gIdx e.domIdx cDom with
          | some ⟨cim, ⟨him⟩⟩, some ⟨ctrue, ⟨htrue⟩⟩, some ⟨cbang, ⟨hbang⟩⟩ =>
            match expectCompMor st e.lhsIdx e.domIdx cp.codIdx e.codIdx ml.fIdx pIdx cDom cB cCod cim cp,
                  expectCompMor st e.rhsIdx e.domIdx mr.yIdx e.codIdx mr.fIdx mr.gIdx cDom cTop cCod ctrue cbang with
            | some ⟨cL, ⟨hl⟩⟩, some ⟨cR, ⟨hr⟩⟩ =>
              let raw := RawProof.imIntro cDom.raw cB.raw cp.raw
              let hWfP := wfMor_cast_endpoints (morDom_eq cp cDom hdom.symm)
                (ob_eq_of_getObRaw cp.hCod cB.hGet) cp.hWf
              let hCodEq : cCod.raw = .omega := (ob_eq_of_getObRaw cCod.hGet cOmE.hGet).trans hcod
              let hLhsEq : cLhs.raw = .comp cDom.raw cB.raw .omega (.im cDom.raw cB.raw cp.raw) cp.raw := by
                rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hl, hCodEq, him]
              let hRhsEq : cRhs.raw = .comp cDom.raw .top .omega .true (.bang cDom.raw) := by
                rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hr, htop, hCodEq, htrue, hbang]
              let hWf := wfProof_cast_endpoints rfl hCodEq.symm hLhsEq.symm hRhsEq.symm
                (WfProof.imIntro hWfP)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx (.imIntro e.domIdx cp.codIdx pIdx)
                cDom cCod cLhs cRhs raw hWf (b3 cDom.hPure cB.hPure cp.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]; rw [cDom.hGet, cB.hGet, cp.hGet]))
            | _, _ => none
          | _, _, _ => none
        | _, _, _, _ => none
      | _, _, _ => none
    | .imElim pIdx psiIdx hIdx =>
      match getMorCell st pIdx, getMorCell st psiIdx, getProofCell st hIdx,
            matchFibOb st e.domIdx, matchCompMor st e.lhsIdx, matchCompMor st e.rhsIdx with
      | some cp, some cpsi, some ch, some mfD, some ml, some mr =>
        match getObCell st cp.domIdx, getObCell st cp.codIdx with
        | some cE, some cB =>
          match matchOmegaOb st e.codIdx, eqNat? cpsi.domIdx cp.codIdx, matchOmegaOb st cpsi.codIdx,
                eqNat? ch.domIdx cp.domIdx, matchOmegaOb st ch.codIdx,
                expectImCompOb st e.domIdx cp.domIdx cp.codIdx pIdx cE cB cp,
                matchCompMor st ch.lhsIdx, matchCompMor st ch.rhsIdx,
                matchTopOb st mr.yIdx with
          | some ⟨cOmE, ⟨hcod⟩⟩, some ⟨hpsid⟩, some ⟨cPsiOm, ⟨hpsic⟩⟩,
            some ⟨chd⟩, some ⟨cOmH, ⟨chc⟩⟩, some ⟨cIm, ⟨hIm⟩⟩, some _, some mhr, some ⟨cTopE, ⟨htopE⟩⟩ =>
            match matchTopOb st mhr.yIdx with
            | none => none
            | some ⟨cTopH, ⟨htopH⟩⟩ =>
              match matchTrueMor st mhr.fIdx, expectBangMor st mhr.gIdx cp.domIdx cE,
                    matchTopOb st mfD.yIdx, matchOmegaOb st mfD.sIdx,
                    expectImMor st mfD.fIdx cp.domIdx cp.codIdx pIdx cE cB cp,
                    matchTrueMor st mfD.gIdx,
                    matchTrueMor st mr.fIdx, expectBangMor st mr.gIdx e.domIdx cDom with
              | some ⟨ctrH, ⟨htrH⟩⟩, some ⟨cbgH, ⟨hbgH⟩⟩,
                some ⟨cTopD, ⟨htopD⟩⟩, some ⟨cOmD, ⟨homD⟩⟩, some ⟨cimD, ⟨himD⟩⟩, some ⟨ctrueD, ⟨htrueD⟩⟩,
                some ⟨ctrE, ⟨htrE⟩⟩, some ⟨cbgE, ⟨hbgE⟩⟩ =>
                match expectPi1Mor st ml.gIdx cp.codIdx mfD.yIdx mfD.sIdx mfD.fIdx mfD.gIdx
                        cB cTopD cOmD cimD ctrueD,
                      expectCompMor st ch.lhsIdx cp.domIdx cp.codIdx ch.codIdx psiIdx pIdx cE cB cOmH cpsi cp,
                      expectCompMor st ch.rhsIdx cp.domIdx mhr.yIdx ch.codIdx mhr.fIdx mhr.gIdx cE cTopH cOmH ctrH cbgH with
                | some ⟨cpi1, ⟨hpi1⟩⟩, some ⟨cHhL, ⟨hhL⟩⟩, some ⟨cHhR, ⟨hhR⟩⟩ =>
                  match expectCompMor st e.lhsIdx e.domIdx cp.codIdx e.codIdx psiIdx ml.gIdx cDom cB cOmE cpsi cpi1,
                        expectCompMor st e.rhsIdx e.domIdx mr.yIdx e.codIdx mr.fIdx mr.gIdx cDom cTopE cOmE ctrE cbgE with
                  | some ⟨cL, ⟨hL⟩⟩, some ⟨cR, ⟨hR⟩⟩ =>
                    let raw := RawProof.imElim cE.raw cB.raw cp.raw cpsi.raw ch.raw
                    let hWfP := wfMor_cast_endpoints (morDom_eq cp cE rfl) (morCod_eq cp cB rfl) cp.hWf
                    let hWfPsi := wfMor_cast_endpoints (morDom_eq cpsi cB hpsid)
                      ((ob_eq_of_getObRaw cpsi.hCod cPsiOm.hGet).trans hpsic) cpsi.hWf
                    let hOmHEq : cOmH.raw = .omega := chc
                    let hWfH := wfProof_cast_endpoints (proofDom_eq ch cE chd)
                      ((ob_eq_of_getObRaw ch.hCod cOmH.hGet).trans hOmHEq)
                      (by rw [mor_eq_of_getMorRaw ch.hLhs cHhL.hGet, hhL, hOmHEq])
                      (by rw [mor_eq_of_getMorRaw ch.hRhs cHhR.hGet, hhR, htopH, hOmHEq, htrH, hbgH])
                      ch.hWf
                    let hDomEq : cDom.raw = .fib cB.raw .top .omega (.im cE.raw cB.raw cp.raw) .true :=
                      (ob_eq_of_getObRaw cDom.hGet cIm.hGet).trans hIm
                    let hCodEq : cCod.raw = .omega := (ob_eq_of_getObRaw cCod.hGet cOmE.hGet).trans hcod
                    let hLhsEq : cLhs.raw = .comp (.fib cB.raw .top .omega (.im cE.raw cB.raw cp.raw) .true)
                        cB.raw .omega cpsi.raw (.pi1 cB.raw .top .omega (.im cE.raw cB.raw cp.raw) .true) := by
                      rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hL, hDomEq, hcod, hpi1, htopD, homD, himD, htrueD]
                    let hRhsEq : cRhs.raw = .comp (.fib cB.raw .top .omega (.im cE.raw cB.raw cp.raw) .true)
                        .top .omega .true (.bang (.fib cB.raw .top .omega (.im cE.raw cB.raw cp.raw) .true)) := by
                      rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hR, htopE, hcod, htrE, hbgE, hDomEq]
                    let hWf := wfProof_cast_endpoints hDomEq.symm hCodEq.symm hLhsEq.symm hRhsEq.symm
                      (WfProof.imElim hWfP hWfPsi hWfH)
                    some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                      (.imElim cp.domIdx cp.codIdx pIdx psiIdx hIdx)
                      cDom cCod cLhs cRhs raw hWf
                      (b5 cE.hPure cB.hPure cp.hPure cpsi.hPure ch.hPure)
                      (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                          rw [cE.hGet, cB.hGet, cp.hGet, cpsi.hGet, ch.hGet]))
                  | _, _ => none
                | _, _, _ => none
              | _, _, _, _, _, _, _, _ => none
          | _, _, _, _, _, _, _, _, _ => none
        | _, _ => none
      | _, _, _, _, _, _ => none
    | .imElimParam PIdx pIdx rhoIdx hIdx =>
      match getObCell st PIdx, getMorCell st pIdx, getMorCell st rhoIdx, getProofCell st hIdx,
            matchFibOb st e.domIdx, matchCompMor st e.rhsIdx with
      | some cP, some cp, some crho, some ch, some mfD, some mr =>
        match getObCell st cp.domIdx, getObCell st cp.codIdx with
        | some cE, some cB =>
          match expectImCompOb st mfD.yIdx cp.domIdx cp.codIdx pIdx cE cB cp,
                expectProdOb st e.domIdx PIdx mfD.yIdx cP mfD.cy,
                matchOmegaOb st e.codIdx, eqNat? e.lhsIdx rhoIdx,
                eqNat? crho.domIdx e.domIdx, matchOmegaOb st crho.codIdx,
                expectProdOb st ch.domIdx PIdx cp.domIdx cP cE,
                matchOmegaOb st ch.codIdx,
                matchCompMor st ch.lhsIdx, matchCompMor st ch.rhsIdx,
                matchTopOb st mr.yIdx with
          | some ⟨cim, ⟨him⟩⟩, some ⟨cPI, ⟨hPI⟩⟩, some ⟨cOmE, ⟨hcod⟩⟩, some ⟨hlhs⟩,
            some ⟨hrd⟩, some ⟨cRhoOm, ⟨hrc⟩⟩, some ⟨cPE, ⟨hPE⟩⟩, some ⟨cOmH, ⟨chc⟩⟩,
            some mhl, some mhr, some ⟨cTopE, ⟨htopE⟩⟩ =>
            match matchTopOb st mhr.yIdx, matchTrueMor st mhr.fIdx,
                  expectBangMor st mhr.gIdx ch.domIdx cPE,
                  expectImParamMapMor st mhl.gIdx PIdx cp.domIdx cp.codIdx pIdx cP cE cB cp,
                  matchTrueMor st mr.fIdx, expectBangMor st mr.gIdx e.domIdx cDom with
            | some ⟨cTopH, ⟨htopH⟩⟩, some ⟨ctrH, ⟨htrH⟩⟩, some ⟨cbgH, ⟨hbgH⟩⟩,
              some ⟨cpm, ⟨hpm⟩⟩, some ⟨ctrE, ⟨htrE⟩⟩, some ⟨cbgE, ⟨hbgE⟩⟩ =>
              match expectCompMor st ch.lhsIdx ch.domIdx e.domIdx ch.codIdx rhoIdx mhl.gIdx
                      cPE cPI cOmH crho cpm,
                    expectCompMor st ch.rhsIdx ch.domIdx mhr.yIdx ch.codIdx mhr.fIdx mhr.gIdx
                      cPE cTopH cOmH ctrH cbgH,
                    expectCompMor st e.rhsIdx e.domIdx mr.yIdx e.codIdx mr.fIdx mr.gIdx
                      cDom cTopE cOmE ctrE cbgE with
              | some ⟨cHhL, ⟨hhL⟩⟩, some ⟨cHhR, ⟨hhR⟩⟩, some ⟨cR, ⟨hR⟩⟩ =>
                let raw := RawProof.imElimParam cP.raw cE.raw cB.raw cp.raw crho.raw ch.raw
                let hDomEq : cDom.raw = rawProd cP.raw (rawImComp cE.raw cB.raw cp.raw) :=
                  (ob_eq_of_getObRaw cDom.hGet cPI.hGet).trans (hPI.trans (by
                    rw [ob_eq_of_getObRaw mfD.cy.hGet cim.hGet, him]))
                let hPIEq : cPI.raw = rawProd cP.raw (rawImComp cE.raw cB.raw cp.raw) :=
                  (ob_eq_of_getObRaw cPI.hGet cDom.hGet).trans hDomEq
                let hWfP := wfMor_cast_endpoints (morDom_eq cp cE rfl) (morCod_eq cp cB rfl) cp.hWf
                let hWfRho := wfMor_cast_endpoints
                  ((ob_eq_of_getObRaw (by rw [← hrd]; exact crho.hDom) cDom.hGet).trans hDomEq)
                  ((ob_eq_of_getObRaw crho.hCod cRhoOm.hGet).trans hrc) crho.hWf
                let hOmHEq : cOmH.raw = .omega := chc
                let hWfH := wfProof_cast_endpoints
                  ((ob_eq_of_getObRaw ch.hDom cPE.hGet).trans hPE)
                  ((ob_eq_of_getObRaw ch.hCod cOmH.hGet).trans hOmHEq)
                  (by rw [mor_eq_of_getMorRaw ch.hLhs cHhL.hGet, hhL, hPE, hPIEq, hOmHEq, hpm])
                  (by rw [mor_eq_of_getMorRaw ch.hRhs cHhR.hGet, hhR, htopH, hOmHEq, htrH, hbgH, hPE])
                  ch.hWf
                let hCodEq : cCod.raw = .omega := (ob_eq_of_getObRaw cCod.hGet cOmE.hGet).trans hcod
                let hRhsEq : cRhs.raw = .comp (rawProd cP.raw (rawImComp cE.raw cB.raw cp.raw))
                    .top .omega .true (.bang (rawProd cP.raw (rawImComp cE.raw cB.raw cp.raw))) := by
                  rw [mor_eq_of_getMorRaw cRhs.hGet cR.hGet, hR, htopE, hcod, htrE, hbgE, hDomEq]
                let hWf := wfProof_cast_endpoints hDomEq.symm hCodEq.symm
                  (morCell_eq crho cLhs hlhs.symm) hRhsEq.symm
                  (WfProof.imElimParam cP.hWf hWfP hWfRho hWfH)
                some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                  (.imElimParam PIdx cp.domIdx cp.codIdx pIdx rhoIdx hIdx)
                  cDom cCod cLhs cRhs raw hWf
                  (b6 cP.hPure cE.hPure cB.hPure cp.hPure crho.hPure ch.hPure)
                  (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                      rw [cP.hGet, cE.hGet, cB.hGet, cp.hGet, crho.hGet, ch.hGet]))
              | _, _, _ => none
            | _, _, _, _, _, _ => none
          | _, _, _, _, _, _, _, _, _, _, _ => none
        | _, _ => none
      | _, _, _, _, _, _ => none
    | .imDescParamBeta PIdx ZIdx pIdx fIdx hRespIdx =>
      match getObCell st PIdx, getObCell st ZIdx, getMorCell st pIdx,
            getMorCell st fIdx, getProofCell st hRespIdx, matchCompMor st e.lhsIdx with
      | some cP, some cZ, some cp, some cf, some chResp, some ml =>
        match getObCell st cp.domIdx, getObCell st cp.codIdx, matchFibOb st ml.yIdx with
        | some cE, some cB, some mfPI =>
          match expectProdOb st e.domIdx PIdx cp.domIdx cP cE,
                eqNat? e.codIdx ZIdx, eqNat? e.rhsIdx fIdx,
                expectImCompOb st mfPI.yIdx cp.domIdx cp.codIdx pIdx cE cB cp,
                expectProdOb st ml.yIdx PIdx mfPI.yIdx cP mfPI.cy,
                expectImDescParamMor st ml.fIdx PIdx cp.domIdx cp.codIdx ZIdx pIdx fIdx hRespIdx
                  cP cE cB cZ cp cf chResp,
                expectImParamMapMor st ml.gIdx PIdx cp.domIdx cp.codIdx pIdx cP cE cB cp,
                checkImDescParamHResp st PIdx cp.domIdx cp.codIdx ZIdx pIdx fIdx hRespIdx
                  cP cE cB cZ cp cf chResp with
          | some ⟨cPE, ⟨hPE⟩⟩, some ⟨hcod⟩, some ⟨hrhs⟩,
            some ⟨cIm, ⟨hIm⟩⟩, some ⟨cPI, ⟨hPI⟩⟩,
            some ⟨cd, ⟨hd⟩⟩, some ⟨cpm, ⟨hpm⟩⟩, some ⟨⟨hWfP, hWfF, hWfH⟩⟩ =>
            match expectCompMor st e.lhsIdx e.domIdx ml.yIdx e.codIdx ml.fIdx ml.gIdx
                    cDom cPI cCod cd cpm with
            | none => none
            | some ⟨cL, ⟨hL⟩⟩ =>
              let raw := RawProof.imDescParamBeta cP.raw cE.raw cB.raw cZ.raw cp.raw cf.raw chResp.raw
              let hDomEq : cDom.raw = rawProd cP.raw cE.raw :=
                (ob_eq_of_getObRaw cDom.hGet cPE.hGet).trans hPE
              let hPIEq : cPI.raw = rawProd cP.raw (rawImComp cE.raw cB.raw cp.raw) :=
                hPI.trans (by rw [ob_eq_of_getObRaw mfPI.cy.hGet cIm.hGet, hIm])
              let hLhsEq : cLhs.raw = .comp (rawProd cP.raw cE.raw)
                  (rawProd cP.raw (rawImComp cE.raw cB.raw cp.raw)) cZ.raw
                  (.imDescParam cP.raw cE.raw cB.raw cZ.raw cp.raw cf.raw chResp.raw)
                  (rawImParamMap cP.raw cE.raw cB.raw cp.raw) := by
                rw [mor_eq_of_getMorRaw cLhs.hGet cL.hGet, hL, hDomEq, hPIEq,
                  obCell_eq cCod cZ hcod, hd, hpm]
              let hWf := wfProof_cast_endpoints hDomEq.symm (obCell_eq cZ cCod hcod.symm)
                hLhsEq.symm (morCell_eq cf cRhs hrhs.symm)
                (WfProof.imDescParamBeta cP.hWf cZ.hWf hWfP hWfF hWfH)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.imDescParamBeta PIdx cp.domIdx cp.codIdx ZIdx pIdx fIdx hRespIdx)
                cDom cCod cLhs cRhs raw hWf
                (b7 cP.hPure cE.hPure cB.hPure cZ.hPure cp.hPure cf.hPure chResp.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [cP.hGet, cE.hGet, cB.hGet, cZ.hGet, cp.hGet, cf.hGet, chResp.hGet]))
          | _, _, _, _, _, _, _, _ => none
        | _, _, _ => none
      | _, _, _, _, _, _ => none
    | .diagElim GIdx XIdx mIdx tIdx uIdx hIdx =>
      match getObCell st GIdx, getObCell st XIdx, getProofCell st mIdx,
            getMorCell st tIdx, getMorCell st uIdx, getProofCell st hIdx with
      | some cG, some cX, some cm, some ct, some cu, some ch =>
        match eqNat? e.domIdx GIdx, eqNat? e.codIdx XIdx,
              eqNat? e.lhsIdx tIdx, eqNat? e.rhsIdx uIdx,
              eqNat? ct.domIdx GIdx, eqNat? ct.codIdx XIdx,
              eqNat? cu.domIdx GIdx, eqNat? cu.codIdx XIdx,
              matchFibOb st cm.domIdx, eqNat? cm.codIdx XIdx,
              eqNat? ch.domIdx GIdx, matchOmegaOb st ch.codIdx,
              matchCompMor st ch.lhsIdx, matchCompMor st ch.rhsIdx with
        | some ⟨hdom⟩, some ⟨hcod⟩, some ⟨hlhs⟩, some ⟨hrhs⟩,
          some ⟨htd⟩, some ⟨htc⟩, some ⟨hud⟩, some ⟨huc⟩,
          some mfM, some ⟨hmc⟩, some ⟨chd⟩, some ⟨cOm, ⟨chc⟩⟩,
          some mhl, some mhr =>
          match expectProdOb st mfM.sIdx XIdx XIdx cX cX,
                expectDiagMor st mfM.fIdx XIdx cX,
                expectFibOb st cm.domIdx XIdx XIdx mfM.sIdx mfM.fIdx mfM.fIdx cX cX mfM.cs mfM.cf mfM.cf,
                expectPi1Mor st cm.lhsIdx XIdx XIdx mfM.sIdx mfM.fIdx mfM.fIdx cX cX mfM.cs mfM.cf mfM.cf,
                expectPi2Mor st cm.rhsIdx XIdx XIdx mfM.sIdx mfM.fIdx mfM.fIdx cX cX mfM.cs mfM.cf mfM.cf,
                expectChiMor st mhl.fIdx XIdx mfM.sIdx mfM.fIdx mIdx cX mfM.cs mfM.cf cm,
                expectPairMor st mhl.gIdx GIdx XIdx XIdx tIdx uIdx cG cX cX ct cu,
                matchTopOb st mhr.yIdx, matchTrueMor st mhr.fIdx, expectBangMor st mhr.gIdx GIdx cG with
          | some ⟨cXX, ⟨hXX⟩⟩, some ⟨cdg, ⟨hdg⟩⟩,
            some ⟨cFibM, ⟨hFibM⟩⟩, some ⟨cmL, ⟨hmL⟩⟩, some ⟨cmR, ⟨hmR⟩⟩,
            some ⟨cchi, ⟨hchi⟩⟩, some ⟨cpair, ⟨hpair⟩⟩,
            some ⟨cTop, ⟨htop⟩⟩, some ⟨ctrue, ⟨htrue⟩⟩, some ⟨cbang, ⟨hbang⟩⟩ =>
            match expectCompMor st ch.lhsIdx GIdx mfM.sIdx ch.codIdx mhl.fIdx mhl.gIdx cG mfM.cs cOm cchi cpair,
                  expectCompMor st ch.rhsIdx GIdx mhr.yIdx ch.codIdx mhr.fIdx mhr.gIdx cG cTop cOm ctrue cbang with
            | some ⟨cHhL, ⟨hhL⟩⟩, some ⟨cHhR, ⟨hhR⟩⟩ =>
              let raw := RawProof.diagElim cG.raw cX.raw cm.raw ct.raw cu.raw ch.raw
              let hXXEq : mfM.cs.raw = rawProd cX.raw cX.raw :=
                (ob_eq_of_getObRaw mfM.cs.hGet cXX.hGet).trans hXX
              let hDgEq : mfM.cf.raw = rawDiag cX.raw :=
                (mor_eq_of_getMorRaw mfM.cf.hGet cdg.hGet).trans hdg
              let hWfM := wfProof_cast_endpoints
                ((ob_eq_of_getObRaw cm.hDom cFibM.hGet).trans (hFibM.trans (by rw [hXXEq, hDgEq])))
                (proofCod_eq cm cX hmc)
                (by rw [mor_eq_of_getMorRaw cm.hLhs cmL.hGet, hmL, hXXEq, hDgEq])
                (by rw [mor_eq_of_getMorRaw cm.hRhs cmR.hGet, hmR, hXXEq, hDgEq])
                cm.hWf
              let hWfT := wfMor_cast_endpoints (morDom_eq ct cG htd) (morCod_eq ct cX htc) ct.hWf
              let hWfU := wfMor_cast_endpoints (morDom_eq cu cG hud) (morCod_eq cu cX huc) cu.hWf
              let hOmEq : cOm.raw = .omega := chc
              let hWfH := wfProof_cast_endpoints
                (proofDom_eq ch cG chd)
                ((ob_eq_of_getObRaw ch.hCod cOm.hGet).trans hOmEq)
                (by rw [mor_eq_of_getMorRaw ch.hLhs cHhL.hGet, hhL, hchi, hXXEq, hOmEq, hpair, hDgEq])
                (by rw [mor_eq_of_getMorRaw ch.hRhs cHhR.hGet, hhR, htop, hOmEq, htrue, hbang])
                ch.hWf
              let hWf := wfProof_cast_endpoints
                (obCell_eq cG cDom hdom.symm) (obCell_eq cX cCod hcod.symm)
                (morCell_eq ct cLhs hlhs.symm) (morCell_eq cu cRhs hrhs.symm)
                (WfProof.diagElim cG.hWf cX.hWf hWfM hWfT hWfU hWfH)
              some (mkProofEntry st e.domIdx e.codIdx e.lhsIdx e.rhsIdx
                (.diagElim GIdx XIdx mIdx tIdx uIdx hIdx)
                cDom cCod cLhs cRhs raw hWf
                (b6 cG.hPure cX.hPure cm.hPure ct.hPure cu.hPure ch.hPure)
                (by dsimp only [decodeDagProof, decodeProofWith, bOpt]
                    rw [cG.hGet, cX.hGet, cm.hGet, ct.hGet, cu.hGet, ch.hGet]))
            | _, _ => none
          | _, _, _, _, _, _, _, _, _, _ => none
        | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _, _, _, _, _, _ => none
  | _, _, _, _ => none

private def checkDagEntry (st : CheckedDag) : DagEntry → Option (CheckedStep st)
  | .ob e => checkDagOb st e
  | .mor e => checkDagMor st e
  | .proof e => checkDagProof st e

private def checkEntriesLoop (entries : Array DagEntry) :
    Nat → Nat → CheckedDag → Option CheckedDag
  | 0, _, st => some st
  | fuel + 1, i, st =>
    match arrGet? entries i with
    | none => none
    | some entry =>
      match checkDagEntry st entry with
      | none => none
      | some step => checkEntriesLoop entries fuel (i + 1) (st.push step.entry step.hCons)

private theorem arrGet?_empty (i : Nat) (e : CheckedEntry) (h : arrGet? #[] i = some e) :
    EntryConsistent #[] e := by
  unfold arrGet? at h
  change (if _ : i < 0 then _ else none) = some e at h
  split at h
  · exact False.elim (Nat.not_lt_zero i ‹_›)
  · cases h

-- ============================================================
-- Section 5b: Zero-Axiom Non-Redundant Bidirectional Typed Equality
-- ============================================================

private theorem wfOb_prod {A B : RawOb} (hA : WfOb A) (hB : WfOb B) :
    WfOb (rawProd A B) :=
  .fib hA hB .top (.bang hA) (.bang hB)

private theorem wfOb_prod_inv {A B : RawOb} (h : WfOb (rawProd A B)) :
    WfOb A ∧ WfOb B := by
  cases h with | fib hA hB _ _ _ => exact ⟨hA, hB⟩

private theorem wfOb_of_wfMor : ∀ {f : RawMor} {X Y : RawOb}, WfMor f X Y → WfOb X ∧ WfOb Y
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
    let hIm := WfOb.fib hB .top .omega (.im hp) .true
    ⟨.fib hP hIm .top (.bang hP) (.bang hIm), hZ⟩

private theorem wfMor_rawImParamMap {P E B : RawOb} {p : RawMor}
    (hP : WfOb P) (hp : WfMor p E B) :
    WfMor (rawImParamMap P E B p) (rawProd P E) (rawProd P (rawImComp E B p)) :=
  let ⟨hE, hB⟩ := wfOb_of_wfMor hp
  let hI : WfOb (rawImComp E B p) := .fib hB .top .omega (.im hp) .true
  let u := RawMor.comp (rawProd P E) P P (.id P) (.pi1 P E .top (.bang P) (.bang E))
  let hu : WfMor u (rawProd P E) P := .comp (.id hP) (.pi1 (.bang hP) (.bang hE))
  let q := rawImLift E B p
  let hq : WfMor q E (rawImComp E B p) := .fib (.im hp) .true hp (.bang hE) (.imIntro hp)
  let v := RawMor.comp (rawProd P E) E (rawImComp E B p) q (.pi2 P E .top (.bang P) (.bang E))
  let hv : WfMor v (rawProd P E) (rawImComp E B p) := .comp hq (.pi2 (.bang hP) (.bang hE))
  .fib (.bang hP) (.bang hI) hu hv
    (.term (.comp (.bang hP) hu) (.comp (.bang hI) hv))

private theorem wfMor_rawSecProj {E Γ : RawOb} {p : RawMor}
    (hE : WfOb E) (hΓ : WfOb Γ) (hp : WfMor p E (rawProd Γ .nat)) :
    WfMor (rawSecProj E Γ p) (rawSecOb E Γ p) Γ :=
  let hGN := wfOb_prod hΓ .nat
  let hEN : WfOb (.exp E .nat) := .exp hE .nat
  let hLhs : WfMor (rawSecLhs E Γ p) (.exp E .nat) (.exp (rawProd Γ .nat) .nat) :=
    .curry .nat hGN hEN (.comp hp (.eval .nat hE))
  let hRhs : WfMor (rawSecRhs Γ) Γ (.exp (rawProd Γ .nat) .nat) :=
    .curry .nat hGN hΓ (.id hGN)
  .pi2 hLhs hRhs

private theorem wfProof_endpoints : ∀ {p : RawProof} {X Y : RawOb} {l r : RawMor},
    WfProof p X Y l r → WfMor l X Y ∧ WfMor r X Y
  | _, _, _, _, _, .refl hf => ⟨hf, hf⟩
  | _, _, _, _, _, .sym hp =>
    let ⟨hl, hr⟩ := wfProof_endpoints hp
    ⟨hr, hl⟩
  | _, _, _, _, _, .trans hp hq =>
    ⟨(wfProof_endpoints hp).1, (wfProof_endpoints hq).2⟩
  | _, _, _, _, _, .cong hp hq =>
    let ⟨fp1, fp2⟩ := wfProof_endpoints hp
    let ⟨gq1, gq2⟩ := wfProof_endpoints hq
    ⟨.comp fp1 gq1, .comp fp2 gq2⟩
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
  | _, _, _, _, _, .chiComm hf hm =>
    ⟨.comp (.chi hf hm) hf, .comp .true (.bang (wfOb_of_wfMor hf).1)⟩
  | _, _, _, _, _, .omegaFactor hf hm => ⟨.comp hf (.omega hf hm), .pi1 (.chi hf hm) .true⟩
  | _, _, _, _, _, .chiUnique hf hg _ _ _ _ => ⟨hf, hg⟩
  | _, _, _, _, _, .imIntro hp => ⟨.comp (.im hp) hp, .comp .true (.bang (wfOb_of_wfMor hp).1)⟩
  | _, _, _, _, _, .imElim hp hψ _ =>
    let hB := (wfOb_of_wfMor hp).2
    ⟨.comp hψ (.pi1 (.im hp) .true),
     .comp .true (.bang (.fib hB .top .omega (.im hp) .true))⟩
  | _, _, _, _, _, .imElimParam hP hp hρ _ =>
    let hI : WfOb (rawImComp _ _ _) := .fib (wfOb_of_wfMor hp).2 .top .omega (.im hp) .true
    ⟨hρ, .comp .true (.bang (wfOb_prod hP hI))⟩
  | _, _, _, _, _, .imDescParamBeta hP hZ hp hf hhResp =>
    ⟨.comp (.imDescParam hP hZ hp hf hhResp) (wfMor_rawImParamMap hP hp), hf⟩
  | _, _, _, _, _, .diagElim _ _ _ ht hu _ => ⟨ht, hu⟩
  | _, _, _, _, _, .acNat hp _ =>
    let ⟨hE, hGN⟩ := wfOb_of_wfMor hp
    let ⟨hΓ, _⟩ := wfOb_prod_inv hGN
    ⟨.im (wfMor_rawSecProj hE hΓ hp), .comp .true (.bang hΓ)⟩

private theorem wfMor_unique {f : RawMor} {X₁ Y₁ X₂ Y₂ : RawOb}
    (h₁ : WfMor f X₁ Y₁) (h₂ : WfMor f X₂ Y₂) : X₁ = X₂ ∧ Y₁ = Y₂ := by
  cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl⟩

private theorem wfProof_unique {p : RawProof} {X₁ Y₁ X₂ Y₂ : RawOb} {l₁ r₁ l₂ r₂ : RawMor}
    (h₁ : WfProof p X₁ Y₁ l₁ r₁) (h₂ : WfProof p X₂ Y₂ l₂ r₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem wfOb_fib_inv {X Y S : RawOb} {f g : RawMor} (h : WfOb (.fib X Y S f g)) :
    WfMor f X S ∧ WfMor g Y S := by
  cases h with | fib _ _ _ hf hg => exact ⟨hf, hg⟩

private theorem wfOb_exp_inv {Y X : RawOb} (h : WfOb (.exp Y X)) :
    WfOb Y ∧ WfOb X := by
  cases h with | exp hY hX => exact ⟨hY, hX⟩

private theorem wfMor_id_inv {X D C : RawOb} (h : WfMor (.id X) D C) : WfOb X := by
  cases h with | id hX => exact hX

private theorem wfMor_comp_inv {X Y Z D C : RawOb} {f g : RawMor}
    (h : WfMor (.comp X Y Z f g) D C) : WfMor f Y Z ∧ WfMor g X Y := by
  cases h with | comp hf hg => exact ⟨hf, hg⟩

private theorem wfMor_bang_inv {X D C : RawOb} (h : WfMor (.bang X) D C) : WfOb X := by
  cases h with | bang hX => exact hX

private theorem wfMor_pi1_inv {X Y S D C : RawOb} {f g : RawMor}
    (h : WfMor (.pi1 X Y S f g) D C) : WfMor f X S ∧ WfMor g Y S := by
  cases h with | pi1 hf hg => exact ⟨hf, hg⟩

private theorem wfMor_pi2_inv {X Y S D C : RawOb} {f g : RawMor}
    (h : WfMor (.pi2 X Y S f g) D C) : WfMor f X S ∧ WfMor g Y S := by
  cases h with | pi2 hf hg => exact ⟨hf, hg⟩

private theorem wfMor_fib_inv {X Y S Z D C : RawOb} {f g u v : RawMor} {p : RawProof}
    (h : WfMor (.fib X Y S Z f g u v p) D C) :
    WfMor f X S ∧ WfMor g Y S ∧ WfMor u Z X ∧ WfMor v Z Y ∧
      WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) := by
  cases h with | fib hf hg hu hv hp => exact ⟨hf, hg, hu, hv, hp⟩

private theorem wfMor_eval_inv {X Y D C : RawOb} (h : WfMor (.eval X Y) D C) :
    WfOb X ∧ WfOb Y := by
  cases h with | eval hX hY => exact ⟨hX, hY⟩

private theorem wfMor_curry_inv {X Y Z D C : RawOb} {f : RawMor}
    (h : WfMor (.curry X Y Z f) D C) : WfMor f (rawProd Z X) Y := by
  cases h with | curry _ _ _ hf => exact hf

private theorem wfMor_natRec_inv {X D C : RawOb} {z s : RawMor}
    (h : WfMor (.natRec X z s) D C) : WfMor z .top X ∧ WfMor s X X := by
  cases h with | natRec hz hs => exact ⟨hz, hs⟩

private theorem wfMor_chi_inv {X Y D C : RawOb} {f : RawMor} {m : RawProof}
    (h : WfMor (.chi X Y f m) D C) :
    WfMor f X Y ∧ WfProof m (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) := by
  cases h with | chi hf hm => exact ⟨hf, hm⟩

private theorem wfMor_omega_inv {X Y D C : RawOb} {f : RawMor} {m : RawProof}
    (h : WfMor (.omega X Y f m) D C) :
    WfMor f X Y ∧ WfProof m (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) := by
  cases h with | omega hf hm => exact ⟨hf, hm⟩

private theorem wfMor_im_inv {E B D C : RawOb} {p : RawMor}
    (h : WfMor (.im E B p) D C) : WfMor p E B := by
  cases h with | im hp => exact hp

private theorem wfMor_imDescParam_inv {P E B Z D C : RawOb} {p f : RawMor} {hResp : RawProof}
    (h : WfMor (.imDescParam P E B Z p f hResp) D C) :
    WfOb P ∧ WfOb Z ∧ WfMor p E B ∧ WfMor f (rawProd P E) Z ∧
      WfProof hResp (rawProd P (.fib E E B p p)) Z
        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))) := by
  cases h with | imDescParam hP hZ hp hf hh => exact ⟨hP, hZ, hp, hf, hh⟩

private theorem wfProof_refl_inv {X Y D C : RawOb} {f l r : RawMor}
    (h : WfProof (.refl X Y f) D C l r) : l = f ∧ r = f ∧ WfMor f X Y := by
  cases h with | refl hf => exact ⟨rfl, rfl, hf⟩

private theorem wfProof_sym_inv {X Y D C : RawOb} {f g l r : RawMor} {p : RawProof}
    (h : WfProof (.sym X Y f g p) D C l r) :
    l = g ∧ r = f ∧ WfProof p X Y r l := by
  cases h with | sym hp => exact ⟨rfl, rfl, hp⟩

private theorem wfProof_trans_inv {X Y D C : RawOb} {f g hM l r : RawMor} {p q : RawProof}
    (h : WfProof (.trans X Y f g hM p q) D C l r) :
    l = f ∧ r = hM ∧ WfProof p X Y l g ∧ WfProof q X Y g r := by
  cases h with | trans hp hq => exact ⟨rfl, rfl, hp, hq⟩

private theorem wfProof_cong_inv {X Y Z D C : RawOb} {f₁ f₂ g₁ g₂ l r : RawMor} {p q : RawProof}
    (h : WfProof (.cong X Y Z f₁ f₂ g₁ g₂ p q) D C l r) :
    l = .comp X Y Z f₁ g₁ ∧ r = .comp X Y Z f₂ g₂ ∧ WfProof p Y Z f₁ f₂ ∧ WfProof q X Y g₁ g₂ := by
  cases h with | cong hp hq => exact ⟨rfl, rfl, hp, hq⟩

private theorem wfProof_ass_inv {X Y Z U D C : RawOb} {f g hM l r : RawMor}
    (h : WfProof (.ass X Y Z U f g hM) D C l r) :
    l = .comp X Y U (.comp Y Z U f g) hM ∧ r = .comp X Z U f (.comp X Y Z g hM) ∧
      WfMor f Z U ∧ WfMor g Y Z ∧ WfMor hM X Y := by
  cases h with | ass hf hg hh => exact ⟨rfl, rfl, hf, hg, hh⟩

private theorem wfProof_leftId_inv {X Y D C : RawOb} {f l r : RawMor}
    (h : WfProof (.leftId X Y f) D C l r) :
    l = .comp X Y Y (.id Y) f ∧ r = f ∧ WfMor f X Y := by
  cases h with | leftId hf => exact ⟨rfl, rfl, hf⟩

private theorem wfProof_rightId_inv {X Y D C : RawOb} {f l r : RawMor}
    (h : WfProof (.rightId X Y f) D C l r) :
    l = .comp X X Y f (.id X) ∧ r = f ∧ WfMor f X Y := by
  cases h with | rightId hf => exact ⟨rfl, rfl, hf⟩

private theorem wfProof_term_inv {X D C : RawOb} {f g l r : RawMor}
    (h : WfProof (.term X f g) D C l r) :
    X = D ∧ l = f ∧ r = g ∧ WfMor f D .top ∧ WfMor g D .top := by
  cases h with | term hf hg => exact ⟨rfl, rfl, rfl, hf, hg⟩

private theorem wfProof_pi1Pi2_inv {X Y S D C : RawOb} {f g l r : RawMor}
    (h : WfProof (.pi1Pi2 X Y S f g) D C l r) :
    l = .comp (.fib X Y S f g) X S f (.pi1 X Y S f g) ∧
      r = .comp (.fib X Y S f g) Y S g (.pi2 X Y S f g) ∧
      WfMor f X S ∧ WfMor g Y S := by
  cases h with | pi1Pi2 hf hg => exact ⟨rfl, rfl, hf, hg⟩

private theorem wfProof_fib1_inv {X Y S Z D C : RawOb} {f g u v l r : RawMor} {p : RawProof}
    (h : WfProof (.fib1 X Y S Z f g u v p) D C l r) :
    l = .comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p) ∧
      r = u ∧ WfMor f X S ∧ WfMor g Y S ∧ WfMor u Z X ∧ WfMor v Z Y ∧
      WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) := by
  cases h with | fib1 hf hg hu hv hp => exact ⟨rfl, rfl, hf, hg, hu, hv, hp⟩

private theorem wfProof_fib2_inv {X Y S Z D C : RawOb} {f g u v l r : RawMor} {p : RawProof}
    (h : WfProof (.fib2 X Y S Z f g u v p) D C l r) :
    l = .comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p) ∧
      r = v ∧ WfMor f X S ∧ WfMor g Y S ∧ WfMor u Z X ∧ WfMor v Z Y ∧
      WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) := by
  cases h with | fib2 hf hg hu hv hp => exact ⟨rfl, rfl, hf, hg, hu, hv, hp⟩

private theorem wfProof_fibUnique_inv {X Y S Z D C : RawOb} {f g a b l r : RawMor} {p₁ p₂ : RawProof}
    (h : WfProof (.fibUnique X Y S Z f g a b p₁ p₂) D C l r) :
    l = a ∧ r = b ∧ WfMor f X S ∧ WfMor g Y S ∧ WfMor a Z (.fib X Y S f g) ∧ WfMor b Z (.fib X Y S f g) ∧
      WfProof p₁ Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a) (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b) ∧
      WfProof p₂ Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a) (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b) := by
  cases h with | fibUnique hf hg ha hb hp1 hp2 => exact ⟨rfl, rfl, hf, hg, ha, hb, hp1, hp2⟩

private theorem wfProof_curryEval_inv {X Y Z D C : RawOb} {f l r : RawMor} {q : RawProof}
    (h : WfProof (.curryEval X Y Z f q) D C l r) :
    l = .comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q) ∧
      r = f ∧ WfOb X ∧ WfOb Y ∧ WfOb Z ∧ WfMor f (rawProd Z X) Y ∧
      WfProof q (rawProd Z X) .top
        (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
          (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
        (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) := by
  cases h with | curryEval hX hY hZ hf hq => exact ⟨rfl, rfl, hX, hY, hZ, hf, hq⟩

private theorem wfProof_curryUnique_inv {X Y Z D C : RawOb} {f g l r : RawMor} {q p : RawProof}
    (h : WfProof (.curryUnique X Y Z f g q p) D C l r) :
    l = g ∧ r = .curry X Y Z f ∧ WfOb X ∧ WfOb Y ∧ WfOb Z ∧ WfMor f (rawProd Z X) Y ∧
      WfMor g Z (.exp Y X) ∧
      WfProof q (rawProd Z X) .top
        (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
          (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X))))
        (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) ∧
      WfProof p (rawProd Z X) Y
        (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
          (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
            (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
            (.pi2 Z X .top (.bang Z) (.bang X)) q))
        f := by
  cases h with | curryUnique hX hY hZ hf hg hq hp => exact ⟨rfl, rfl, hX, hY, hZ, hf, hg, hq, hp⟩

private theorem wfProof_recZ_inv {X D C : RawOb} {z s l r : RawMor}
    (h : WfProof (.recZ X z s) D C l r) :
    l = .comp .top .nat X (.natRec X z s) .zero ∧ r = z ∧ WfMor z .top X ∧ WfMor s X X := by
  cases h with | recZ hz hs => exact ⟨rfl, rfl, hz, hs⟩

private theorem wfProof_recS_inv {X D C : RawOb} {z s l r : RawMor}
    (h : WfProof (.recS X z s) D C l r) :
    l = .comp .nat .nat X (.natRec X z s) .suc ∧ r = .comp .nat X X s (.natRec X z s) ∧
      WfMor z .top X ∧ WfMor s X X := by
  cases h with | recS hz hs => exact ⟨rfl, rfl, hz, hs⟩

private theorem wfProof_recUnique_inv {X D C : RawOb} {z s f l r : RawMor} {pz ps : RawProof}
    (h : WfProof (.recUnique X z s f pz ps) D C l r) :
    l = f ∧ r = .natRec X z s ∧ WfMor z .top X ∧ WfMor s X X ∧ WfMor f .nat X ∧
      WfProof pz .top X (.comp .top .nat X f .zero) z ∧
      WfProof ps .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f) := by
  cases h with | recUnique hz hs hf hpz hps => exact ⟨rfl, rfl, hz, hs, hf, hpz, hps⟩

private theorem wfProof_chiComm_inv {X Y D C : RawOb} {f l r : RawMor} {m : RawProof}
    (h : WfProof (.chiComm X Y f m) D C l r) :
    l = .comp X Y .omega (.chi X Y f m) f ∧ WfMor f X Y ∧
      WfProof m (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) := by
  cases h with | chiComm hf hm => exact ⟨rfl, hf, hm⟩

private theorem wfProof_omegaFactor_inv {X Y D C : RawOb} {f l r : RawMor} {m : RawProof}
    (h : WfProof (.omegaFactor X Y f m) D C l r) :
    l = .comp (.fib Y .top .omega (.chi X Y f m) .true) X Y f (.omega X Y f m) ∧
      r = .pi1 Y .top .omega (.chi X Y f m) .true ∧
      WfMor f X Y ∧ WfProof m (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) := by
  cases h with | omegaFactor hf hm => exact ⟨rfl, rfl, hf, hm⟩

private theorem wfProof_chiUnique_inv {Y D C : RawOb} {f g u v l r : RawMor} {p₁ p₂ : RawProof}
    (h : WfProof (.chiUnique Y f g u v p₁ p₂) D C l r) :
    l = f ∧ r = g ∧ WfMor f Y .omega ∧ WfMor g Y .omega ∧
      WfMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) ∧
      WfMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) ∧
      WfProof p₁ (.fib Y .top .omega f .true) Y
        (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y (.pi1 Y .top .omega g .true) u)
        (.pi1 Y .top .omega f .true) ∧
      WfProof p₂ (.fib Y .top .omega g .true) Y
        (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y (.pi1 Y .top .omega f .true) v)
        (.pi1 Y .top .omega g .true) := by
  cases h with | chiUnique hf hg hu hv hp1 hp2 => exact ⟨rfl, rfl, hf, hg, hu, hv, hp1, hp2⟩

private theorem wfProof_imIntro_inv {E B D C : RawOb} {p l r : RawMor}
    (h : WfProof (.imIntro E B p) D C l r) :
    l = .comp E B .omega (.im E B p) p ∧ WfMor p E B := by
  cases h with | imIntro hp => exact ⟨rfl, hp⟩

private theorem wfProof_imElim_inv {E B D C : RawOb} {p ψ l r : RawMor} {hP : RawProof}
    (h : WfProof (.imElim E B p ψ hP) D C l r) :
    l = .comp (rawImComp E B p) B .omega ψ (.pi1 B .top .omega (.im E B p) .true) ∧
      WfMor p E B ∧ WfMor ψ B .omega ∧
      WfProof hP E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E)) := by
  cases h with | imElim hp hψ hh => exact ⟨rfl, hp, hψ, hh⟩

private theorem wfProof_imElimParam_inv {P E B D C : RawOb} {p ρ l r : RawMor} {hP : RawProof}
    (h : WfProof (.imElimParam P E B p ρ hP) D C l r) :
    l = ρ ∧ WfOb P ∧ WfMor p E B ∧ WfMor ρ (rawProd P (rawImComp E B p)) .omega ∧
      WfProof hP (rawProd P E) .omega
        (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
        (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))) := by
  cases h with | imElimParam hP0 hp hρ hh => exact ⟨rfl, hP0, hp, hρ, hh⟩

private theorem wfProof_imDescParamBeta_inv {P E B Z D C : RawOb} {p f l r : RawMor} {hResp : RawProof}
    (h : WfProof (.imDescParamBeta P E B Z p f hResp) D C l r) :
    l = .comp (rawProd P E) (rawProd P (rawImComp E B p)) Z (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p) ∧
      r = f ∧ WfOb P ∧ WfOb Z ∧ WfMor p E B ∧ WfMor f (rawProd P E) Z ∧
      WfProof hResp (rawProd P (.fib E E B p p)) Z
        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
        (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
          (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))) := by
  cases h with | imDescParamBeta hP hZ hp hf hh => exact ⟨rfl, rfl, hP, hZ, hp, hf, hh⟩

private theorem wfProof_diagElim_inv {Γ X D C : RawOb} {m : RawProof} {t u l r : RawMor} {hP : RawProof}
    (h : WfProof (.diagElim Γ X m t u hP) D C l r) :
    l = t ∧ r = u ∧ WfOb Γ ∧ WfOb X ∧
      WfProof m (.fib X X (rawProd X X) (rawDiag X) (rawDiag X)) X
        (.pi1 X X (rawProd X X) (rawDiag X) (rawDiag X))
        (.pi2 X X (rawProd X X) (rawDiag X) (rawDiag X)) ∧
      WfMor t Γ X ∧ WfMor u Γ X ∧
      WfProof hP Γ .omega
        (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) m) (rawPair Γ X X t u))
        (.comp Γ .top .omega .true (.bang Γ)) := by
  cases h with | diagElim hΓ hX hm ht hu hh => exact ⟨rfl, rfl, hΓ, hX, hm, ht, hu, hh⟩

private theorem wfProof_acNat_inv {E Γ D C : RawOb} {p l r : RawMor} {hSurj : RawProof}
    (h : WfProof (.acNat E Γ p hSurj) D C l r) :
    WfMor p E (rawProd Γ .nat) ∧
      WfProof hSurj (rawProd Γ .nat) .omega (.im E (rawProd Γ .nat) p)
        (.comp (rawProd Γ .nat) .top .omega .true (.bang (rawProd Γ .nat))) := by
  cases h with | acNat hp hh => exact ⟨hp, hh⟩

private theorem rawMor_comp_inj {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : RawOb} {f₁ g₁ f₂ g₂ : RawMor}
    (h : RawMor.comp X₁ Y₁ Z₁ f₁ g₁ = RawMor.comp X₂ Y₂ Z₂ f₂ g₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ Z₁ = Z₂ ∧ f₁ = f₂ ∧ g₁ = g₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem rawOb_fib_inj {X₁ Y₁ S₁ X₂ Y₂ S₂ : RawOb} {f₁ g₁ f₂ g₂ : RawMor}
    (h : RawOb.fib X₁ Y₁ S₁ f₁ g₁ = RawOb.fib X₂ Y₂ S₂ f₂ g₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ S₁ = S₂ ∧ f₁ = f₂ ∧ g₁ = g₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem rawProd_inj {A₁ B₁ A₂ B₂ : RawOb}
    (h : rawProd A₁ B₁ = rawProd A₂ B₂) : A₁ = A₂ ∧ B₁ = B₂ :=
  have h' := rawOb_fib_inj h
  ⟨h'.1, h'.2.1⟩

private theorem rawMor_pi1_inj {X₁ Y₁ S₁ X₂ Y₂ S₂ : RawOb} {f₁ g₁ f₂ g₂ : RawMor}
    (h : RawMor.pi1 X₁ Y₁ S₁ f₁ g₁ = RawMor.pi1 X₂ Y₂ S₂ f₂ g₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ S₁ = S₂ ∧ f₁ = f₂ ∧ g₁ = g₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem rawMor_pi2_inj {X₁ Y₁ S₁ X₂ Y₂ S₂ : RawOb} {f₁ g₁ f₂ g₂ : RawMor}
    (h : RawMor.pi2 X₁ Y₁ S₁ f₁ g₁ = RawMor.pi2 X₂ Y₂ S₂ f₂ g₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ S₁ = S₂ ∧ f₁ = f₂ ∧ g₁ = g₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem rawMor_fib_inj {X₁ Y₁ S₁ Z₁ X₂ Y₂ S₂ Z₂ : RawOb}
    {f₁ g₁ u₁ v₁ f₂ g₂ u₂ v₂ : RawMor} {p₁ p₂ : RawProof}
    (h : RawMor.fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁ = RawMor.fib X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ S₁ = S₂ ∧ Z₁ = Z₂ ∧
      f₁ = f₂ ∧ g₁ = g₂ ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ p₁ = p₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rawMor_curry_inj {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : RawOb} {f₁ f₂ : RawMor}
    (h : RawMor.curry X₁ Y₁ Z₁ f₁ = RawMor.curry X₂ Y₂ Z₂ f₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ Z₁ = Z₂ ∧ f₁ = f₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem rawMor_natRec_inj {X₁ X₂ : RawOb} {z₁ s₁ z₂ s₂ : RawMor}
    (h : RawMor.natRec X₁ z₁ s₁ = RawMor.natRec X₂ z₂ s₂) :
    X₁ = X₂ ∧ z₁ = z₂ ∧ s₁ = s₂ := by
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem rawMor_chi_inj {X₁ Y₁ X₂ Y₂ : RawOb} {f₁ f₂ : RawMor} {m₁ m₂ : RawProof}
    (h : RawMor.chi X₁ Y₁ f₁ m₁ = RawMor.chi X₂ Y₂ f₂ m₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ f₁ = f₂ ∧ m₁ = m₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem rawMor_omega_inj {X₁ Y₁ X₂ Y₂ : RawOb} {f₁ f₂ : RawMor} {m₁ m₂ : RawProof}
    (h : RawMor.omega X₁ Y₁ f₁ m₁ = RawMor.omega X₂ Y₂ f₂ m₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ f₁ = f₂ ∧ m₁ = m₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem rawMor_im_inj {E₁ B₁ E₂ B₂ : RawOb} {p₁ p₂ : RawMor}
    (h : RawMor.im E₁ B₁ p₁ = RawMor.im E₂ B₂ p₂) :
    E₁ = E₂ ∧ B₁ = B₂ ∧ p₁ = p₂ := by
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem rawMor_imDescParam_inj {P₁ E₁ B₁ Z₁ P₂ E₂ B₂ Z₂ : RawOb}
    {p₁ f₁ p₂ f₂ : RawMor} {h₁ h₂ : RawProof}
    (h : RawMor.imDescParam P₁ E₁ B₁ Z₁ p₁ f₁ h₁ = RawMor.imDescParam P₂ E₂ B₂ Z₂ p₂ f₂ h₂) :
    P₁ = P₂ ∧ E₁ = E₂ ∧ B₁ = B₂ ∧ Z₁ = Z₂ ∧ p₁ = p₂ ∧ f₁ = f₂ ∧ h₁ = h₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def splitCompPair? {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : RawOb} {f₁ g₁ f₂ g₂ l₁ l₂ : RawMor}
    (h₁ : l₁ = .comp X₁ Y₁ Z₁ f₁ g₁) (h₂ : l₂ = .comp X₂ Y₂ Z₂ f₂ g₂)
    (hl? : Option (PLift (l₁ = l₂))) :
    Option (PLift (f₁ = f₂)) × Option (PLift (g₁ = g₂)) :=
  match hl? with
  | none => (none, none)
  | some ⟨hl⟩ =>
    have hc : RawMor.comp X₁ Y₁ Z₁ f₁ g₁ = .comp X₂ Y₂ Z₂ f₂ g₂ := h₁ ▸ h₂ ▸ hl
    have ⟨_, _, _, hf, hg⟩ := rawMor_comp_inj hc
    (some ⟨hf⟩, some ⟨hg⟩)

private def castHintEq? {a₁ a₂ b₁ b₂ : RawMor} (ha : a₁ = b₁) (hb : a₂ = b₂)
    (h? : Option (PLift (a₁ = a₂))) : Option (PLift (b₁ = b₂)) :=
  match h? with
  | none => none
  | some ⟨h⟩ => some ⟨ha ▸ hb ▸ h⟩

private def termProofFast? {Zt₁ Zt₂ Z₁ S₁ Z₂ S₂ : RawOb} {lu₁ rv₁ lu₂ rv₂ f₁ g₁ f₂ g₂ : RawMor}
    (hp₁ : WfProof (.term Zt₁ lu₁ rv₁) Z₁ S₁ f₁ g₁)
    (hp₂ : WfProof (.term Zt₂ lu₂ rv₂) Z₂ S₂ f₂ g₂)
    (hZ : Z₁ = Z₂) (hf : f₁ = f₂) (hg : g₁ = g₂) :
    PLift (RawProof.term Zt₁ lu₁ rv₁ = RawProof.term Zt₂ lu₂ rv₂) :=
  ⟨by
    have ⟨hz1, hl1, hr1, _, _⟩ := wfProof_term_inv hp₁
    have ⟨hz2, hl2, hr2, _, _⟩ := wfProof_term_inv hp₂
    have hZt : Zt₁ = Zt₂ := hz1.trans (hZ.trans hz2.symm)
    have hL : lu₁ = lu₂ := hl1.symm.trans (hf.trans hl2)
    have hR : rv₁ = rv₂ := hr1.symm.trans (hg.trans hr2)
    cases hZt; cases hL; cases hR; rfl⟩

private def isTermProof? : (p : RawProof) → Option (Σ Z l r, PLift (p = .term Z l r))
  | .term Z l r => some ⟨Z, l, r, ⟨rfl⟩⟩
  | _ => none

private structure WfEqRec : Type where
  eqOb    : ∀ {a b : RawOb}, WfOb a → WfOb b → Option (PLift (a = b))
  eqMor   : ∀ {X₁ Y₁ X₂ Y₂ : RawOb} {f g : RawMor},
              WfMor f X₁ Y₁ → WfMor g X₂ Y₂ → Option (PLift (f = g))
  eqProof : ∀ {X₁ Y₁ X₂ Y₂ : RawOb} {l₁ r₁ l₂ r₂ : RawMor} {p q : RawProof},
              WfProof p X₁ Y₁ l₁ r₁ → WfProof q X₂ Y₂ l₂ r₂ →
              Option (PLift (l₁ = l₂)) → Option (PLift (r₁ = r₂)) →
              Option (PLift (p = q))

private def wfEqObStep (r : WfEqRec) {a b : RawOb} (ha : WfOb a) (hb : WfOb b) :
    Option (PLift (a = b)) :=
  match a with
  | .top =>
    match b with
    | .top => some ⟨rfl⟩
    | _ => none
  | .nat =>
    match b with
    | .nat => some ⟨rfl⟩
    | _ => none
  | .omega =>
    match b with
    | .omega => some ⟨rfl⟩
    | _ => none
  | .exp Y₁ X₁ =>
    match b with
    | .exp Y₂ X₂ =>
      have ⟨hY₁, hX₁⟩ := wfOb_exp_inv ha
      have ⟨hY₂, hX₂⟩ := wfOb_exp_inv hb
      match r.eqOb hY₁ hY₂ with
      | none => none
      | some ⟨hY⟩ =>
        match r.eqOb hX₁ hX₂ with
        | none => none
        | some ⟨hX⟩ => some ⟨by rw [hY, hX]⟩
    | _ => none
  | .fib X₁ Y₁ S₁ f₁ g₁ =>
    match b with
    | .fib X₂ Y₂ S₂ f₂ g₂ =>
      have ⟨hf₁, hg₁⟩ := wfOb_fib_inv ha
      have ⟨hf₂, hg₂⟩ := wfOb_fib_inv hb
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hf⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hg⟩ =>
          some ⟨by
            have ⟨hX, hS⟩ := wfMor_unique (hf ▸ hf₁) hf₂
            have ⟨hY, _⟩ := wfMor_unique (hg ▸ hg₁) hg₂
            rw [hX, hY, hS, hf, hg]⟩
    | _ => none

private def wfEqMor_fib (r : WfEqRec) {X₁ Y₁ S₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ u₁ v₁ g : RawMor} {p₁ : RawProof}
    (hf : WfMor (.fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁) D₁ C₁) (hg : WfMor g D₂ C₂) :
    Option (PLift (RawMor.fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁ = g)) :=
  match g with
  | .fib X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
    have ⟨hf₁, hg₁, hu₁, hv₁, hp₁⟩ := wfMor_fib_inv hf
    have ⟨hf₂, hg₂, hu₂, hv₂, hp₂⟩ := wfMor_fib_inv hg
    match r.eqMor hf₁ hf₂ with
    | none => none
    | some ⟨hF⟩ =>
      match r.eqMor hg₁ hg₂ with
      | none => none
      | some ⟨hG⟩ =>
        match r.eqMor hu₁ hu₂ with
        | none => none
        | some ⟨hU⟩ =>
          match r.eqMor hv₁ hv₂ with
          | none => none
          | some ⟨hV⟩ =>
            have hX : X₁ = X₂ := (wfMor_unique (hF ▸ hf₁) hf₂).1
            have hY : Y₁ = Y₂ := (wfMor_unique (hG ▸ hg₁) hg₂).1
            have hS : S₁ = S₂ := (wfMor_unique (hF ▸ hf₁) hf₂).2
            have hZ : Z₁ = Z₂ := (wfMor_unique (hU ▸ hu₁) hu₂).1
            have hCompL : RawMor.comp Z₁ X₁ S₁ f₁ u₁ = .comp Z₂ X₂ S₂ f₂ u₂ := by
              rw [hX, hS, hZ, hF, hU]
            have hCompR : RawMor.comp Z₁ Y₁ S₁ g₁ v₁ = .comp Z₂ Y₂ S₂ g₂ v₂ := by
              rw [hY, hS, hZ, hG, hV]
            let pEq? : Option (PLift (p₁ = p₂)) :=
              match isTermProof? p₁ with
              | some ⟨_, _, _, ⟨hp1Eq⟩⟩ =>
                match isTermProof? p₂ with
                | some ⟨_, _, _, ⟨hp2Eq⟩⟩ =>
                  let ⟨hpEq⟩ := termProofFast? (hp1Eq ▸ hp₁) (hp2Eq ▸ hp₂) hZ hCompL hCompR
                  some ⟨hp1Eq.trans (hpEq.trans hp2Eq.symm)⟩
                | none => r.eqProof hp₁ hp₂ (some ⟨hCompL⟩) (some ⟨hCompR⟩)
              | none => r.eqProof hp₁ hp₂ (some ⟨hCompL⟩) (some ⟨hCompR⟩)
            match pEq? with
            | none => none
            | some ⟨hpEq⟩ =>
              some ⟨by rw [hX, hY, hS, hZ, hF, hG, hU, hV, hpEq]⟩
  | _ => none

private def wfEqMor_imDescParam (r : WfEqRec) {P₁ E₁ B₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {p₁ f₁ g : RawMor} {hResp₁ : RawProof}
    (hf : WfMor (.imDescParam P₁ E₁ B₁ Z₁ p₁ f₁ hResp₁) D₁ C₁) (hg : WfMor g D₂ C₂) :
    Option (PLift (RawMor.imDescParam P₁ E₁ B₁ Z₁ p₁ f₁ hResp₁ = g)) :=
  match g with
  | .imDescParam P₂ E₂ B₂ Z₂ p₂ f₂ hResp₂ =>
    have ⟨_, _, hp₁, hf₁, hh₁⟩ := wfMor_imDescParam_inv hf
    have ⟨_, _, hp₂, hf₂, hh₂⟩ := wfMor_imDescParam_inv hg
    match r.eqMor hp₁ hp₂ with
    | none => none
    | some ⟨hPr⟩ =>
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        have ⟨hProd, hZ⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have ⟨hE, hB⟩ := wfMor_unique (hPr ▸ hp₁) hp₂
        have hP : P₁ = P₂ := (rawProd_inj hProd).1
        have hL : RawMor.comp (rawProd P₁ (.fib E₁ E₁ B₁ p₁ p₁)) (rawProd P₁ E₁) Z₁ f₁
            (rawProdMap P₁ (.fib E₁ E₁ B₁ p₁ p₁) P₁ E₁ (.id P₁) (.pi1 E₁ E₁ B₁ p₁ p₁)) =
            .comp (rawProd P₂ (.fib E₂ E₂ B₂ p₂ p₂)) (rawProd P₂ E₂) Z₂ f₂
            (rawProdMap P₂ (.fib E₂ E₂ B₂ p₂ p₂) P₂ E₂ (.id P₂) (.pi1 E₂ E₂ B₂ p₂ p₂)) := by
          rw [hP, hE, hB, hZ, hPr, hF]
        have hR : RawMor.comp (rawProd P₁ (.fib E₁ E₁ B₁ p₁ p₁)) (rawProd P₁ E₁) Z₁ f₁
            (rawProdMap P₁ (.fib E₁ E₁ B₁ p₁ p₁) P₁ E₁ (.id P₁) (.pi2 E₁ E₁ B₁ p₁ p₁)) =
            .comp (rawProd P₂ (.fib E₂ E₂ B₂ p₂ p₂)) (rawProd P₂ E₂) Z₂ f₂
            (rawProdMap P₂ (.fib E₂ E₂ B₂ p₂ p₂) P₂ E₂ (.id P₂) (.pi2 E₂ E₂ B₂ p₂ p₂)) := by
          rw [hP, hE, hB, hZ, hPr, hF]
        match r.eqProof hh₁ hh₂ (some ⟨hL⟩) (some ⟨hR⟩) with
        | none => none
        | some ⟨hH⟩ => some ⟨by rw [hP, hE, hB, hZ, hPr, hF, hH]⟩
  | _ => none

private def wfEqMorStep (r : WfEqRec) : ∀ {X₁ Y₁ X₂ Y₂ : RawOb} {f g : RawMor},
    WfMor f X₁ Y₁ → WfMor g X₂ Y₂ → Option (PLift (f = g))
  | _, _, _, _, .id X₁, g, hf, hg =>
    match g with
    | .id X₂ =>
      have hX₁ := wfMor_id_inv hf
      have hX₂ := wfMor_id_inv hg
      match r.eqOb hX₁ hX₂ with
      | none => none
      | some ⟨hX⟩ => some ⟨by rw [hX]⟩
    | _ => none
  | _, _, _, _, .comp _ _ _ f₁ g₁, g, hf, hg =>
    match g with
    | .comp _ _ _ f₂ g₂ =>
      have ⟨hf₁, hg₁⟩ := wfMor_comp_inv hf
      have ⟨hf₂, hg₂⟩ := wfMor_comp_inv hg
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          some ⟨by
            have ⟨hY, hZ⟩ := wfMor_unique (hF ▸ hf₁) hf₂
            have ⟨hX, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
            rw [hX, hY, hZ, hF, hG]⟩
    | _ => none
  | _, _, _, _, .bang X₁, g, hf, hg =>
    match g with
    | .bang X₂ =>
      have hX₁ := wfMor_bang_inv hf
      have hX₂ := wfMor_bang_inv hg
      match r.eqOb hX₁ hX₂ with
      | none => none
      | some ⟨hX⟩ => some ⟨by rw [hX]⟩
    | _ => none
  | _, _, _, _, .pi1 _ _ _ f₁ g₁, g, hf, hg =>
    match g with
    | .pi1 _ _ _ f₂ g₂ =>
      have ⟨hf₁, hg₁⟩ := wfMor_pi1_inv hf
      have ⟨hf₂, hg₂⟩ := wfMor_pi1_inv hg
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          some ⟨by
            have ⟨hX, hS⟩ := wfMor_unique (hF ▸ hf₁) hf₂
            have ⟨hY, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
            rw [hX, hY, hS, hF, hG]⟩
    | _ => none
  | _, _, _, _, .pi2 _ _ _ f₁ g₁, g, hf, hg =>
    match g with
    | .pi2 _ _ _ f₂ g₂ =>
      have ⟨hf₁, hg₁⟩ := wfMor_pi2_inv hf
      have ⟨hf₂, hg₂⟩ := wfMor_pi2_inv hg
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          some ⟨by
            have ⟨hX, hS⟩ := wfMor_unique (hF ▸ hf₁) hf₂
            have ⟨hY, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
            rw [hX, hY, hS, hF, hG]⟩
    | _ => none
  | _, _, _, _, .fib _ _ _ _ _ _ _ _ _, _, hf, hg => wfEqMor_fib r hf hg
  | _, _, _, _, .eval X₁ Y₁, g, hf, hg =>
    match g with
    | .eval X₂ Y₂ =>
      have ⟨hX₁, hY₁⟩ := wfMor_eval_inv hf
      have ⟨hX₂, hY₂⟩ := wfMor_eval_inv hg
      match r.eqOb hX₁ hX₂ with
      | none => none
      | some ⟨hX⟩ =>
        match r.eqOb hY₁ hY₂ with
        | none => none
        | some ⟨hY⟩ => some ⟨by rw [hX, hY]⟩
    | _ => none
  | _, _, _, _, .curry _ _ _ f₁, g, hf, hg =>
    match g with
    | .curry _ _ _ f₂ =>
      have hf₁ := wfMor_curry_inv hf
      have hf₂ := wfMor_curry_inv hg
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        some ⟨by
          have ⟨hProd, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
          have ⟨hZ, hX⟩ := rawProd_inj hProd
          rw [hX, hY, hZ, hF]⟩
    | _ => none
  | _, _, _, _, .zero, g, _, _ =>
    match g with
    | .zero => some ⟨rfl⟩
    | _ => none
  | _, _, _, _, .suc, g, _, _ =>
    match g with
    | .suc => some ⟨rfl⟩
    | _ => none
  | _, _, _, _, .natRec _ z₁ s₁, g, hf, hg =>
    match g with
    | .natRec _ z₂ s₂ =>
      have ⟨hz₁, hs₁⟩ := wfMor_natRec_inv hf
      have ⟨hz₂, hs₂⟩ := wfMor_natRec_inv hg
      match r.eqMor hz₁ hz₂ with
      | none => none
      | some ⟨hZ⟩ =>
        match r.eqMor hs₁ hs₂ with
        | none => none
        | some ⟨hS⟩ =>
          some ⟨by
            have ⟨_, hX⟩ := wfMor_unique (hZ ▸ hz₁) hz₂
            rw [hX, hZ, hS]⟩
    | _ => none
  | _, _, _, _, .true, g, _, _ =>
    match g with
    | .true => some ⟨rfl⟩
    | _ => none
  | _, _, _, _, .chi _ _ f₁ m₁, g, hf, hg =>
    match g with
    | .chi _ _ f₂ m₂ =>
      have ⟨hf₁, hm₁⟩ := wfMor_chi_inv hf
      have ⟨hf₂, hm₂⟩ := wfMor_chi_inv hg
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have hPi1 : RawMor.pi1 _ _ _ f₁ f₁ = .pi1 _ _ _ f₂ f₂ := by rw [hX, hY, hF]
        have hPi2 : RawMor.pi2 _ _ _ f₁ f₁ = .pi2 _ _ _ f₂ f₂ := by rw [hX, hY, hF]
        match r.eqProof hm₁ hm₂ (some ⟨hPi1⟩) (some ⟨hPi2⟩) with
        | none => none
        | some ⟨hM⟩ => some ⟨by rw [hX, hY, hF, hM]⟩
    | _ => none
  | _, _, _, _, .omega _ _ f₁ m₁, g, hf, hg =>
    match g with
    | .omega _ _ f₂ m₂ =>
      have ⟨hf₁, hm₁⟩ := wfMor_omega_inv hf
      have ⟨hf₂, hm₂⟩ := wfMor_omega_inv hg
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have hPi1 : RawMor.pi1 _ _ _ f₁ f₁ = .pi1 _ _ _ f₂ f₂ := by rw [hX, hY, hF]
        have hPi2 : RawMor.pi2 _ _ _ f₁ f₁ = .pi2 _ _ _ f₂ f₂ := by rw [hX, hY, hF]
        match r.eqProof hm₁ hm₂ (some ⟨hPi1⟩) (some ⟨hPi2⟩) with
        | none => none
        | some ⟨hM⟩ => some ⟨by rw [hX, hY, hF, hM]⟩
    | _ => none
  | _, _, _, _, .im _ _ p₁, g, hf, hg =>
    match g with
    | .im _ _ p₂ =>
      have hp₁ := wfMor_im_inv hf
      have hp₂ := wfMor_im_inv hg
      match r.eqMor hp₁ hp₂ with
      | none => none
      | some ⟨hP⟩ =>
        some ⟨by
          have ⟨hE, hB⟩ := wfMor_unique (hP ▸ hp₁) hp₂
          rw [hE, hB, hP]⟩
    | _ => none
  | _, _, _, _, .imDescParam _ _ _ _ _ _ _, _, hf, hg => wfEqMor_imDescParam r hf hg

private def wfEqProof_trans (r : WfEqRec) {X₁ Y₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ hM₁ l₁ r₁ l₂ r₂ : RawMor} {p₁ q₁ q : RawProof}
    (hp : WfProof (.trans X₁ Y₁ f₁ g₁ hM₁ p₁ q₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.trans X₁ Y₁ f₁ g₁ hM₁ p₁ q₁ = q)) :=
  match q with
  | .trans _ _ _ _ _ p₂ q₂ =>
    have ⟨hl₁, hr₁, hp₁, hq₁⟩ := wfProof_trans_inv hp
    have ⟨hl₂, hr₂, hp₂, hq₂⟩ := wfProof_trans_inv hq
    let back? : Bool :=
      match hL?, hR? with
      | none, some _ => true
      | _, _ => false
    match back? with
    | true =>
      match r.eqProof hq₁ hq₂ none hR? with
      | none => none
      | some ⟨hQ⟩ =>
        have ⟨_, _, hMid, _⟩ := wfProof_unique (hQ ▸ hq₁) hq₂
        match r.eqProof hp₁ hp₂ none (some ⟨hMid⟩) with
        | none => none
        | some ⟨hP⟩ =>
          some ⟨by
            have ⟨hX, hY, hL, hG⟩ := wfProof_unique (hP ▸ hp₁) hp₂
            have ⟨_, _, _, hR⟩ := wfProof_unique (hQ ▸ hq₁) hq₂
            have hF := hl₁.symm.trans (hL.trans hl₂)
            have hH := hr₁.symm.trans (hR.trans hr₂)
            rw [hX, hY, hF, hG, hH, hP, hQ]⟩
    | false =>
      match r.eqProof hp₁ hp₂ hL? none with
      | none => none
      | some ⟨hP⟩ =>
        have ⟨_, _, _, hMid⟩ := wfProof_unique (hP ▸ hp₁) hp₂
        match r.eqProof hq₁ hq₂ (some ⟨hMid⟩) hR? with
        | none => none
        | some ⟨hQ⟩ =>
          some ⟨by
            have ⟨hX, hY, hL, hG⟩ := wfProof_unique (hP ▸ hp₁) hp₂
            have ⟨_, _, _, hR⟩ := wfProof_unique (hQ ▸ hq₁) hq₂
            have hF := hl₁.symm.trans (hL.trans hl₂)
            have hH := hr₁.symm.trans (hR.trans hr₂)
            rw [hX, hY, hF, hG, hH, hP, hQ]⟩
  | _ => none

private def wfEqProof_ass (r : WfEqRec) {X₁ Y₁ Z₁ U₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ hM₁ l₁ r₁ l₂ r₂ : RawMor} {q : RawProof}
    (hp : WfProof (.ass X₁ Y₁ Z₁ U₁ f₁ g₁ hM₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.ass X₁ Y₁ Z₁ U₁ f₁ g₁ hM₁ = q)) :=
  match q with
  | .ass X₂ Y₂ Z₂ U₂ f₂ g₂ hM₂ =>
    have ⟨hl₁, hr₁, hf₁, hg₁, hh₁⟩ := wfProof_ass_inv hp
    have ⟨hl₂, hr₂, hf₂, hg₂, hh₂⟩ := wfProof_ass_inv hq
    let hintFgh? : Option (PLift (f₁ = f₂) × PLift (g₁ = g₂) × PLift (hM₁ = hM₂)) :=
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp X₁ Y₁ U₁ (.comp Y₁ Z₁ U₁ f₁ g₁) hM₁ = .comp X₂ Y₂ U₂ (.comp Y₂ Z₂ U₂ f₂ g₂) hM₂ :=
          hl₁ ▸ hl₂ ▸ hl
        have ⟨_, _, _, hfg, hhM⟩ := rawMor_comp_inj hc
        have ⟨_, _, _, hfE, hgE⟩ := rawMor_comp_inj hfg
        some (⟨hfE⟩, ⟨hgE⟩, ⟨hhM⟩)
      | none =>
        match hR? with
        | some ⟨hr⟩ =>
          have hc : RawMor.comp X₁ Z₁ U₁ f₁ (.comp X₁ Y₁ Z₁ g₁ hM₁) = .comp X₂ Z₂ U₂ f₂ (.comp X₂ Y₂ Z₂ g₂ hM₂) :=
            hr₁ ▸ hr₂ ▸ hr
          have ⟨_, _, _, hfE, hgh⟩ := rawMor_comp_inj hc
          have ⟨_, _, _, hgE, hhM⟩ := rawMor_comp_inj hgh
          some (⟨hfE⟩, ⟨hgE⟩, ⟨hhM⟩)
        | none => none
    match hintFgh? with
    | some (⟨hF⟩, ⟨hG⟩, ⟨hH⟩) =>
      some ⟨by
        have ⟨hZ, hU⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have ⟨hY, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
        have ⟨hX, _⟩ := wfMor_unique (hH ▸ hh₁) hh₂
        rw [hX, hY, hZ, hU, hF, hG, hH]⟩
    | none =>
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          match r.eqMor hh₁ hh₂ with
          | none => none
          | some ⟨hH⟩ =>
            some ⟨by
              have ⟨hZ, hU⟩ := wfMor_unique (hF ▸ hf₁) hf₂
              have ⟨hY, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
              have ⟨hX, _⟩ := wfMor_unique (hH ▸ hh₁) hh₂
              rw [hX, hY, hZ, hU, hF, hG, hH]⟩
  | _ => none

private def wfEqProof_pi1Pi2 (r : WfEqRec) {X₁ Y₁ S₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ l₁ r₁ l₂ r₂ : RawMor} {q : RawProof}
    (hp : WfProof (.pi1Pi2 X₁ Y₁ S₁ f₁ g₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.pi1Pi2 X₁ Y₁ S₁ f₁ g₁ = q)) :=
  match q with
  | .pi1Pi2 X₂ Y₂ S₂ f₂ g₂ =>
    have ⟨hl₁, hr₁, hf₁, hg₁⟩ := wfProof_pi1Pi2_inv hp
    have ⟨hl₂, hr₂, hf₂, hg₂⟩ := wfProof_pi1Pi2_inv hq
    let fastFg? : Option (PLift (f₁ = f₂) × PLift (g₁ = g₂)) :=
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp (.fib X₁ Y₁ S₁ f₁ g₁) X₁ S₁ f₁ (.pi1 X₁ Y₁ S₁ f₁ g₁) =
            .comp (.fib X₂ Y₂ S₂ f₂ g₂) X₂ S₂ f₂ (.pi1 X₂ Y₂ S₂ f₂ g₂) :=
          hl₁ ▸ hl₂ ▸ hl
        have ⟨_, _, _, hfE, hpi⟩ := rawMor_comp_inj hc
        have hgE := (rawMor_pi1_inj hpi).2.2.2.2
        some (⟨hfE⟩, ⟨hgE⟩)
      | none =>
        match hR? with
        | some ⟨hr⟩ =>
          have hc : RawMor.comp (.fib X₁ Y₁ S₁ f₁ g₁) Y₁ S₁ g₁ (.pi2 X₁ Y₁ S₁ f₁ g₁) =
              .comp (.fib X₂ Y₂ S₂ f₂ g₂) Y₂ S₂ g₂ (.pi2 X₂ Y₂ S₂ f₂ g₂) :=
            hr₁ ▸ hr₂ ▸ hr
          have ⟨_, _, _, hgE, hpi⟩ := rawMor_comp_inj hc
          have hfE := (rawMor_pi2_inj hpi).2.2.2.1
          some (⟨hfE⟩, ⟨hgE⟩)
        | none => none
    match fastFg? with
    | some (⟨hF⟩, ⟨hG⟩) =>
      some ⟨by
        have ⟨hX, hS⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have ⟨hY, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
        rw [hX, hY, hS, hF, hG]⟩
    | none =>
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          some ⟨by
            have ⟨hX, hS⟩ := wfMor_unique (hF ▸ hf₁) hf₂
            have ⟨hY, _⟩ := wfMor_unique (hG ▸ hg₁) hg₂
            rw [hX, hY, hS, hF, hG]⟩
  | _ => none

private def wfEqProof_fib1 (r : WfEqRec) {X₁ Y₁ S₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ u₁ v₁ l₁ r₁ l₂ r₂ : RawMor} {p₁ q : RawProof}
    (hp : WfProof (.fib1 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.fib1 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁ = q)) :=
  match q with
  | .fib1 X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
    have ⟨hl₁, hr₁, hf₁, hg₁, hu₁, hv₁, hp₁⟩ := wfProof_fib1_inv hp
    have ⟨hl₂, hr₂, hf₂, hg₂, hu₂, hv₂, hp₂⟩ := wfProof_fib1_inv hq
    match hL? with
    | some ⟨hl⟩ =>
      have hc : RawMor.comp Z₁ (.fib X₁ Y₁ S₁ f₁ g₁) X₁ (.pi1 X₁ Y₁ S₁ f₁ g₁) (.fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁) =
          .comp Z₂ (.fib X₂ Y₂ S₂ f₂ g₂) X₂ (.pi1 X₂ Y₂ S₂ f₂ g₂) (.fib X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂) := hl₁ ▸ hl₂ ▸ hl
      have hFib := (rawMor_comp_inj hc).2.2.2.2
      have ⟨hX, hY, hS, hZ, hF, hG, hU, hV, hP⟩ := rawMor_fib_inj hFib
      some ⟨by rw [hX, hY, hS, hZ, hF, hG, hU, hV, hP]⟩
    | none =>
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          let hU? : Option (PLift (u₁ = u₂)) :=
            match castHintEq? hr₁ hr₂ hR? with
            | some res => some res
            | none => r.eqMor hu₁ hu₂
          match hU? with
          | none => none
          | some ⟨hU⟩ =>
            match r.eqMor hv₁ hv₂ with
            | none => none
            | some ⟨hV⟩ =>
              have hX : X₁ = X₂ := (wfMor_unique (hF ▸ hf₁) hf₂).1
              have hY : Y₁ = Y₂ := (wfMor_unique (hG ▸ hg₁) hg₂).1
              have hS : S₁ = S₂ := (wfMor_unique (hF ▸ hf₁) hf₂).2
              have hZ : Z₁ = Z₂ := (wfMor_unique (hU ▸ hu₁) hu₂).1
              have hCompL : RawMor.comp Z₁ X₁ S₁ f₁ u₁ = .comp Z₂ X₂ S₂ f₂ u₂ := by
                rw [hX, hS, hZ, hF, hU]
              have hCompR : RawMor.comp Z₁ Y₁ S₁ g₁ v₁ = .comp Z₂ Y₂ S₂ g₂ v₂ := by
                rw [hY, hS, hZ, hG, hV]
              let pEq? : Option (PLift (p₁ = p₂)) :=
                match isTermProof? p₁ with
                | some ⟨_, _, _, ⟨hp1Eq⟩⟩ =>
                  match isTermProof? p₂ with
                  | some ⟨_, _, _, ⟨hp2Eq⟩⟩ =>
                    let ⟨hpEq⟩ := termProofFast? (hp1Eq ▸ hp₁) (hp2Eq ▸ hp₂) hZ hCompL hCompR
                    some ⟨hp1Eq.trans (hpEq.trans hp2Eq.symm)⟩
                  | none => r.eqProof hp₁ hp₂ (some ⟨hCompL⟩) (some ⟨hCompR⟩)
                | none => r.eqProof hp₁ hp₂ (some ⟨hCompL⟩) (some ⟨hCompR⟩)
              match pEq? with
              | none => none
              | some ⟨hpEq⟩ =>
                some ⟨by rw [hX, hY, hS, hZ, hF, hG, hU, hV, hpEq]⟩
  | _ => none

private def wfEqProof_fib2 (r : WfEqRec) {X₁ Y₁ S₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ u₁ v₁ l₁ r₁ l₂ r₂ : RawMor} {p₁ q : RawProof}
    (hp : WfProof (.fib2 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.fib2 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁ = q)) :=
  match q with
  | .fib2 X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
    have ⟨hl₁, hr₁, hf₁, hg₁, hu₁, hv₁, hp₁⟩ := wfProof_fib2_inv hp
    have ⟨hl₂, hr₂, hf₂, hg₂, hu₂, hv₂, hp₂⟩ := wfProof_fib2_inv hq
    match hL? with
    | some ⟨hl⟩ =>
      have hc : RawMor.comp Z₁ (.fib X₁ Y₁ S₁ f₁ g₁) Y₁ (.pi2 X₁ Y₁ S₁ f₁ g₁) (.fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁) =
          .comp Z₂ (.fib X₂ Y₂ S₂ f₂ g₂) Y₂ (.pi2 X₂ Y₂ S₂ f₂ g₂) (.fib X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂) := hl₁ ▸ hl₂ ▸ hl
      have hFib := (rawMor_comp_inj hc).2.2.2.2
      have ⟨hX, hY, hS, hZ, hF, hG, hU, hV, hP⟩ := rawMor_fib_inj hFib
      some ⟨by rw [hX, hY, hS, hZ, hF, hG, hU, hV, hP]⟩
    | none =>
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        match r.eqMor hg₁ hg₂ with
        | none => none
        | some ⟨hG⟩ =>
          match r.eqMor hu₁ hu₂ with
          | none => none
          | some ⟨hU⟩ =>
            let hV? : Option (PLift (v₁ = v₂)) :=
              match castHintEq? hr₁ hr₂ hR? with
              | some res => some res
              | none => r.eqMor hv₁ hv₂
            match hV? with
            | none => none
            | some ⟨hV⟩ =>
              have hX : X₁ = X₂ := (wfMor_unique (hF ▸ hf₁) hf₂).1
              have hY : Y₁ = Y₂ := (wfMor_unique (hG ▸ hg₁) hg₂).1
              have hS : S₁ = S₂ := (wfMor_unique (hF ▸ hf₁) hf₂).2
              have hZ : Z₁ = Z₂ := (wfMor_unique (hU ▸ hu₁) hu₂).1
              have hCompL : RawMor.comp Z₁ X₁ S₁ f₁ u₁ = .comp Z₂ X₂ S₂ f₂ u₂ := by
                rw [hX, hS, hZ, hF, hU]
              have hCompR : RawMor.comp Z₁ Y₁ S₁ g₁ v₁ = .comp Z₂ Y₂ S₂ g₂ v₂ := by
                rw [hY, hS, hZ, hG, hV]
              let pEq? : Option (PLift (p₁ = p₂)) :=
                match isTermProof? p₁ with
                | some ⟨_, _, _, ⟨hp1Eq⟩⟩ =>
                  match isTermProof? p₂ with
                  | some ⟨_, _, _, ⟨hp2Eq⟩⟩ =>
                    let ⟨hpEq⟩ := termProofFast? (hp1Eq ▸ hp₁) (hp2Eq ▸ hp₂) hZ hCompL hCompR
                    some ⟨hp1Eq.trans (hpEq.trans hp2Eq.symm)⟩
                  | none => r.eqProof hp₁ hp₂ (some ⟨hCompL⟩) (some ⟨hCompR⟩)
                | none => r.eqProof hp₁ hp₂ (some ⟨hCompL⟩) (some ⟨hCompR⟩)
              match pEq? with
              | none => none
              | some ⟨hpEq⟩ =>
                some ⟨by rw [hX, hY, hS, hZ, hF, hG, hU, hV, hpEq]⟩
  | _ => none

private def wfEqProof_fibUnique (r : WfEqRec) {X₁ Y₁ S₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ a₁ b₁ l₁ r₁ l₂ r₂ : RawMor} {p₁ q₁ q : RawProof}
    (hp : WfProof (.fibUnique X₁ Y₁ S₁ Z₁ f₁ g₁ a₁ b₁ p₁ q₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.fibUnique X₁ Y₁ S₁ Z₁ f₁ g₁ a₁ b₁ p₁ q₁ = q)) :=
  match q with
  | .fibUnique X₂ Y₂ S₂ Z₂ f₂ g₂ a₂ b₂ p₂ q₂ =>
    have ⟨hl₁, hr₁, _, _, ha₁, hb₁, hp₁, hq₁⟩ := wfProof_fibUnique_inv hp
    have ⟨hl₂, hr₂, _, _, ha₂, hb₂, hp₂, hq₂⟩ := wfProof_fibUnique_inv hq
    let hA? : Option (PLift (a₁ = a₂)) :=
      match castHintEq? hl₁ hl₂ hL? with
      | some res => some res
      | none => r.eqMor ha₁ ha₂
    match hA? with
    | none => none
    | some ⟨hA⟩ =>
      let hB? : Option (PLift (b₁ = b₂)) :=
        match castHintEq? hr₁ hr₂ hR? with
        | some res => some res
        | none => r.eqMor hb₁ hb₂
      match hB? with
      | none => none
      | some ⟨hB⟩ =>
        have ⟨hZ, hFibOb⟩ := wfMor_unique (hA ▸ ha₁) ha₂
        have ⟨hX, hY, hS, hF, hG⟩ := rawOb_fib_inj hFibOb
        have hP1L : RawMor.comp Z₁ (.fib X₁ Y₁ S₁ f₁ g₁) X₁ (.pi1 X₁ Y₁ S₁ f₁ g₁) a₁ =
            .comp Z₂ (.fib X₂ Y₂ S₂ f₂ g₂) X₂ (.pi1 X₂ Y₂ S₂ f₂ g₂) a₂ := by
          rw [hX, hY, hS, hZ, hF, hG, hA]
        have hP1R : RawMor.comp Z₁ (.fib X₁ Y₁ S₁ f₁ g₁) X₁ (.pi1 X₁ Y₁ S₁ f₁ g₁) b₁ =
            .comp Z₂ (.fib X₂ Y₂ S₂ f₂ g₂) X₂ (.pi1 X₂ Y₂ S₂ f₂ g₂) b₂ := by
          rw [hX, hY, hS, hZ, hF, hG, hB]
        match r.eqProof hp₁ hp₂ (some ⟨hP1L⟩) (some ⟨hP1R⟩) with
        | none => none
        | some ⟨hP1⟩ =>
          have hP2L : RawMor.comp Z₁ (.fib X₁ Y₁ S₁ f₁ g₁) Y₁ (.pi2 X₁ Y₁ S₁ f₁ g₁) a₁ =
              .comp Z₂ (.fib X₂ Y₂ S₂ f₂ g₂) Y₂ (.pi2 X₂ Y₂ S₂ f₂ g₂) a₂ := by
            rw [hX, hY, hS, hZ, hF, hG, hA]
          have hP2R : RawMor.comp Z₁ (.fib X₁ Y₁ S₁ f₁ g₁) Y₁ (.pi2 X₁ Y₁ S₁ f₁ g₁) b₁ =
              .comp Z₂ (.fib X₂ Y₂ S₂ f₂ g₂) Y₂ (.pi2 X₂ Y₂ S₂ f₂ g₂) b₂ := by
            rw [hX, hY, hS, hZ, hF, hG, hB]
          match r.eqProof hq₁ hq₂ (some ⟨hP2L⟩) (some ⟨hP2R⟩) with
          | none => none
          | some ⟨hP2⟩ =>
            some ⟨by rw [hX, hY, hS, hZ, hF, hG, hA, hB, hP1, hP2]⟩
  | _ => none

private def wfEqProof_curryEval (r : WfEqRec) {X₁ Y₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ l₁ r₁ l₂ r₂ : RawMor} {q₁ q : RawProof}
    (hp : WfProof (.curryEval X₁ Y₁ Z₁ f₁ q₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.curryEval X₁ Y₁ Z₁ f₁ q₁ = q)) :=
  match q with
  | .curryEval X₂ Y₂ Z₂ f₂ q₂ =>
    have ⟨hl₁, hr₁, _, _, _, hf₁, hq₁⟩ := wfProof_curryEval_inv hp
    have ⟨hl₂, hr₂, _, _, _, hf₂, hq₂⟩ := wfProof_curryEval_inv hq
    match hL? with
    | some ⟨hl⟩ =>
      have hc : RawMor.comp (rawProd Z₁ X₁) (rawProd (.exp Y₁ X₁) X₁) Y₁ (.eval X₁ Y₁)
            (.fib (.exp Y₁ X₁) X₁ .top (rawProd Z₁ X₁) (.bang (.exp Y₁ X₁)) (.bang X₁)
              (.comp (rawProd Z₁ X₁) Z₁ (.exp Y₁ X₁) (.curry X₁ Y₁ Z₁ f₁) (.pi1 Z₁ X₁ .top (.bang Z₁) (.bang X₁)))
              (.pi2 Z₁ X₁ .top (.bang Z₁) (.bang X₁)) q₁) =
          .comp (rawProd Z₂ X₂) (rawProd (.exp Y₂ X₂) X₂) Y₂ (.eval X₂ Y₂)
            (.fib (.exp Y₂ X₂) X₂ .top (rawProd Z₂ X₂) (.bang (.exp Y₂ X₂)) (.bang X₂)
              (.comp (rawProd Z₂ X₂) Z₂ (.exp Y₂ X₂) (.curry X₂ Y₂ Z₂ f₂) (.pi1 Z₂ X₂ .top (.bang Z₂) (.bang X₂)))
              (.pi2 Z₂ X₂ .top (.bang Z₂) (.bang X₂)) q₂) := hl₁ ▸ hl₂ ▸ hl
      have hFib := (rawMor_comp_inj hc).2.2.2.2
      have ⟨_, _, _, _, _, _, hComp, _, hQ⟩ := rawMor_fib_inj hFib
      have ⟨hX, hY, hZ, hF⟩ := rawMor_curry_inj (rawMor_comp_inj hComp).2.2.2.1
      some ⟨by rw [hX, hY, hZ, hF, hQ]⟩
    | none =>
      let hF? : Option (PLift (f₁ = f₂)) :=
        match castHintEq? hr₁ hr₂ hR? with
        | some res => some res
        | none => r.eqMor hf₁ hf₂
      match hF? with
      | none => none
      | some ⟨hF⟩ =>
        have ⟨hZX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have ⟨hZ, hX⟩ := rawProd_inj hZX
        have hQL : RawMor.comp (rawProd Z₁ X₁) (.exp Y₁ X₁) .top (.bang (.exp Y₁ X₁))
              (.comp (rawProd Z₁ X₁) Z₁ (.exp Y₁ X₁) (.curry X₁ Y₁ Z₁ f₁) (.pi1 Z₁ X₁ .top (.bang Z₁) (.bang X₁))) =
            .comp (rawProd Z₂ X₂) (.exp Y₂ X₂) .top (.bang (.exp Y₂ X₂))
              (.comp (rawProd Z₂ X₂) Z₂ (.exp Y₂ X₂) (.curry X₂ Y₂ Z₂ f₂) (.pi1 Z₂ X₂ .top (.bang Z₂) (.bang X₂))) := by
          rw [hX, hY, hZ, hF]
        have hQR : RawMor.comp (rawProd Z₁ X₁) X₁ .top (.bang X₁) (.pi2 Z₁ X₁ .top (.bang Z₁) (.bang X₁)) =
            .comp (rawProd Z₂ X₂) X₂ .top (.bang X₂) (.pi2 Z₂ X₂ .top (.bang Z₂) (.bang X₂)) := by
          rw [hX, hZ]
        have hZEq : rawProd Z₁ X₁ = rawProd Z₂ X₂ := by rw [hZ, hX]
        let qEq? : Option (PLift (q₁ = q₂)) :=
          match isTermProof? q₁ with
          | some ⟨_, _, _, ⟨hq1Eq⟩⟩ =>
            match isTermProof? q₂ with
            | some ⟨_, _, _, ⟨hq2Eq⟩⟩ =>
              let ⟨hqEq⟩ := termProofFast? (hq1Eq ▸ hq₁) (hq2Eq ▸ hq₂) hZEq hQL hQR
              some ⟨hq1Eq.trans (hqEq.trans hq2Eq.symm)⟩
            | none => r.eqProof hq₁ hq₂ (some ⟨hQL⟩) (some ⟨hQR⟩)
          | none => r.eqProof hq₁ hq₂ (some ⟨hQL⟩) (some ⟨hQR⟩)
        match qEq? with
        | none => none
        | some ⟨hQ⟩ =>
          some ⟨by rw [hX, hY, hZ, hF, hQ]⟩
  | _ => none

private def wfEqProof_curryUnique (r : WfEqRec) {X₁ Y₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ l₁ r₁ l₂ r₂ : RawMor} {q₁ p₁ q : RawProof}
    (hp : WfProof (.curryUnique X₁ Y₁ Z₁ f₁ g₁ q₁ p₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.curryUnique X₁ Y₁ Z₁ f₁ g₁ q₁ p₁ = q)) :=
  match q with
  | .curryUnique X₂ Y₂ Z₂ f₂ g₂ q₂ p₂ =>
    have ⟨hl₁, hr₁, _, _, _, hf₁, hg₁, hq₁, hp₁⟩ := wfProof_curryUnique_inv hp
    have ⟨hl₂, hr₂, _, _, _, hf₂, hg₂, hq₂, hp₂⟩ := wfProof_curryUnique_inv hq
    let hF? : Option (PLift (f₁ = f₂)) :=
      match hR? with
      | some ⟨hr⟩ =>
        have hc : RawMor.curry X₁ Y₁ Z₁ f₁ = .curry X₂ Y₂ Z₂ f₂ := hr₁ ▸ hr₂ ▸ hr
        some ⟨(rawMor_curry_inj hc).2.2.2⟩
      | none => r.eqMor hf₁ hf₂
    match hF? with
    | none => none
    | some ⟨hF⟩ =>
      let hG? : Option (PLift (g₁ = g₂)) :=
        match castHintEq? hl₁ hl₂ hL? with
        | some res => some res
        | none => r.eqMor hg₁ hg₂
      match hG? with
      | none => none
      | some ⟨hG⟩ =>
        have ⟨hZX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have ⟨hZ, hX⟩ := rawProd_inj hZX
        have hQL : RawMor.comp (rawProd Z₁ X₁) (.exp Y₁ X₁) .top (.bang (.exp Y₁ X₁))
              (.comp (rawProd Z₁ X₁) Z₁ (.exp Y₁ X₁) g₁ (.pi1 Z₁ X₁ .top (.bang Z₁) (.bang X₁))) =
            .comp (rawProd Z₂ X₂) (.exp Y₂ X₂) .top (.bang (.exp Y₂ X₂))
              (.comp (rawProd Z₂ X₂) Z₂ (.exp Y₂ X₂) g₂ (.pi1 Z₂ X₂ .top (.bang Z₂) (.bang X₂))) := by
          rw [hX, hY, hZ, hG]
        have hQR : RawMor.comp (rawProd Z₁ X₁) X₁ .top (.bang X₁) (.pi2 Z₁ X₁ .top (.bang Z₁) (.bang X₁)) =
            .comp (rawProd Z₂ X₂) X₂ .top (.bang X₂) (.pi2 Z₂ X₂ .top (.bang Z₂) (.bang X₂)) := by
          rw [hX, hZ]
        have hZEq : rawProd Z₁ X₁ = rawProd Z₂ X₂ := by rw [hZ, hX]
        let qEq? : Option (PLift (q₁ = q₂)) :=
          match isTermProof? q₁ with
          | some ⟨_, _, _, ⟨hq1Eq⟩⟩ =>
            match isTermProof? q₂ with
            | some ⟨_, _, _, ⟨hq2Eq⟩⟩ =>
              let ⟨hqEq⟩ := termProofFast? (hq1Eq ▸ hq₁) (hq2Eq ▸ hq₂) hZEq hQL hQR
              some ⟨hq1Eq.trans (hqEq.trans hq2Eq.symm)⟩
            | none => r.eqProof hq₁ hq₂ (some ⟨hQL⟩) (some ⟨hQR⟩)
          | none => r.eqProof hq₁ hq₂ (some ⟨hQL⟩) (some ⟨hQR⟩)
        match qEq? with
        | none => none
        | some ⟨hQ⟩ =>
          have hPL : RawMor.comp (rawProd Z₁ X₁) (rawProd (.exp Y₁ X₁) X₁) Y₁ (.eval X₁ Y₁)
                (.fib (.exp Y₁ X₁) X₁ .top (rawProd Z₁ X₁) (.bang (.exp Y₁ X₁)) (.bang X₁)
                  (.comp (rawProd Z₁ X₁) Z₁ (.exp Y₁ X₁) g₁ (.pi1 Z₁ X₁ .top (.bang Z₁) (.bang X₁)))
                  (.pi2 Z₁ X₁ .top (.bang Z₁) (.bang X₁)) q₁) =
              .comp (rawProd Z₂ X₂) (rawProd (.exp Y₂ X₂) X₂) Y₂ (.eval X₂ Y₂)
                (.fib (.exp Y₂ X₂) X₂ .top (rawProd Z₂ X₂) (.bang (.exp Y₂ X₂)) (.bang X₂)
                  (.comp (rawProd Z₂ X₂) Z₂ (.exp Y₂ X₂) g₂ (.pi1 Z₂ X₂ .top (.bang Z₂) (.bang X₂)))
                  (.pi2 Z₂ X₂ .top (.bang Z₂) (.bang X₂)) q₂) := by
            rw [hX, hY, hZ, hG, hQ]
          match r.eqProof hp₁ hp₂ (some ⟨hPL⟩) (some ⟨hF⟩) with
          | none => none
          | some ⟨hP⟩ =>
            some ⟨by rw [hX, hY, hZ, hF, hG, hQ, hP]⟩
  | _ => none

private def wfEqProof_recS (r : WfEqRec) {X₁ D₁ C₁ D₂ C₂ : RawOb}
    {z₁ s₁ l₁ r₁ l₂ r₂ : RawMor} {q : RawProof}
    (hp : WfProof (.recS X₁ z₁ s₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.recS X₁ z₁ s₁ = q)) :=
  match q with
  | .recS X₂ z₂ s₂ =>
    have ⟨hl₁, hr₁, hz₁, hs₁⟩ := wfProof_recS_inv hp
    have ⟨hl₂, hr₂, hz₂, hs₂⟩ := wfProof_recS_inv hq
    let fast? : Option (PLift (z₁ = z₂) × PLift (s₁ = s₂)) :=
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp .nat .nat X₁ (.natRec X₁ z₁ s₁) .suc =
            .comp .nat .nat X₂ (.natRec X₂ z₂ s₂) .suc := hl₁ ▸ hl₂ ▸ hl
        have hNr := (rawMor_comp_inj hc).2.2.2.1
        have ⟨_, hZ, hS⟩ := rawMor_natRec_inj hNr
        some (⟨hZ⟩, ⟨hS⟩)
      | none =>
        match hR? with
        | some ⟨hr⟩ =>
          have hc : RawMor.comp .nat X₁ X₁ s₁ (.natRec X₁ z₁ s₁) =
              .comp .nat X₂ X₂ s₂ (.natRec X₂ z₂ s₂) := hr₁ ▸ hr₂ ▸ hr
          have hNr := (rawMor_comp_inj hc).2.2.2.2
          have ⟨_, hZ, hS⟩ := rawMor_natRec_inj hNr
          some (⟨hZ⟩, ⟨hS⟩)
        | none => none
    match fast? with
    | some (⟨hZ⟩, ⟨hS⟩) =>
      some ⟨by
        have ⟨_, hX⟩ := wfMor_unique (hZ ▸ hz₁) hz₂
        rw [hX, hZ, hS]⟩
    | none =>
      match r.eqMor hz₁ hz₂ with
      | none => none
      | some ⟨hZ⟩ =>
        match r.eqMor hs₁ hs₂ with
        | none => none
        | some ⟨hS⟩ =>
          some ⟨by
            have ⟨_, hX⟩ := wfMor_unique (hZ ▸ hz₁) hz₂
            rw [hX, hZ, hS]⟩
  | _ => none

private def wfEqProof_recUnique (r : WfEqRec) {X₁ D₁ C₁ D₂ C₂ : RawOb}
    {z₁ s₁ f₁ l₁ r₁ l₂ r₂ : RawMor} {pz₁ ps₁ q : RawProof}
    (hp : WfProof (.recUnique X₁ z₁ s₁ f₁ pz₁ ps₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.recUnique X₁ z₁ s₁ f₁ pz₁ ps₁ = q)) :=
  match q with
  | .recUnique X₂ z₂ s₂ f₂ pz₂ ps₂ =>
    have ⟨hl₁, hr₁, hz₁, hs₁, hf₁, hpz₁, hps₁⟩ := wfProof_recUnique_inv hp
    have ⟨hl₂, hr₂, hz₂, hs₂, hf₂, hpz₂, hps₂⟩ := wfProof_recUnique_inv hq
    let hZS? : Option (PLift (z₁ = z₂) × PLift (s₁ = s₂)) :=
      match hR? with
      | some ⟨hr⟩ =>
        have hc : RawMor.natRec X₁ z₁ s₁ = .natRec X₂ z₂ s₂ := hr₁ ▸ hr₂ ▸ hr
        have ⟨_, hZ, hS⟩ := rawMor_natRec_inj hc
        some (⟨hZ⟩, ⟨hS⟩)
      | none =>
        match r.eqMor hz₁ hz₂ with
        | none => none
        | some ⟨hZ⟩ =>
          match r.eqMor hs₁ hs₂ with
          | none => none
          | some ⟨hS⟩ => some (⟨hZ⟩, ⟨hS⟩)
    match hZS? with
    | none => none
    | some (⟨hZ⟩, ⟨hS⟩) =>
      let hF? : Option (PLift (f₁ = f₂)) :=
        match castHintEq? hl₁ hl₂ hL? with
        | some res => some res
        | none => r.eqMor hf₁ hf₂
      match hF? with
      | none => none
      | some ⟨hF⟩ =>
        have hX : X₁ = X₂ := (wfMor_unique (hZ ▸ hz₁) hz₂).2
        have hPzL : RawMor.comp .top .nat X₁ f₁ .zero = .comp .top .nat X₂ f₂ .zero := by
          rw [hX, hF]
        match r.eqProof hpz₁ hpz₂ (some ⟨hPzL⟩) (some ⟨hZ⟩) with
        | none => none
        | some ⟨hPz⟩ =>
          have hPsL : RawMor.comp .nat .nat X₁ f₁ .suc = .comp .nat .nat X₂ f₂ .suc := by
            rw [hX, hF]
          have hPsR : RawMor.comp .nat X₁ X₁ s₁ f₁ = .comp .nat X₂ X₂ s₂ f₂ := by
            rw [hX, hS, hF]
          match r.eqProof hps₁ hps₂ (some ⟨hPsL⟩) (some ⟨hPsR⟩) with
          | none => none
          | some ⟨hPs⟩ =>
            some ⟨by rw [hX, hZ, hS, hF, hPz, hPs]⟩
  | _ => none

private def wfEqProof_omegaFactor (r : WfEqRec) {X₁ Y₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ l₁ r₁ l₂ r₂ : RawMor} {m₁ q : RawProof}
    (hp : WfProof (.omegaFactor X₁ Y₁ f₁ m₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.omegaFactor X₁ Y₁ f₁ m₁ = q)) :=
  match q with
  | .omegaFactor X₂ Y₂ f₂ m₂ =>
    have ⟨hl₁, hr₁, hf₁, hm₁⟩ := wfProof_omegaFactor_inv hp
    have ⟨hl₂, hr₂, hf₂, hm₂⟩ := wfProof_omegaFactor_inv hq
    let fast? : Option (PLift (RawProof.omegaFactor X₁ Y₁ f₁ m₁ = .omegaFactor X₂ Y₂ f₂ m₂)) :=
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp (.fib Y₁ .top .omega (.chi X₁ Y₁ f₁ m₁) .true) X₁ Y₁ f₁ (.omega X₁ Y₁ f₁ m₁) =
            .comp (.fib Y₂ .top .omega (.chi X₂ Y₂ f₂ m₂) .true) X₂ Y₂ f₂ (.omega X₂ Y₂ f₂ m₂) := hl₁ ▸ hl₂ ▸ hl
        have hOm := (rawMor_comp_inj hc).2.2.2.2
        have ⟨hX, hY, hF, hM⟩ := rawMor_omega_inj hOm
        some ⟨by rw [hX, hY, hF, hM]⟩
      | none =>
        match hR? with
        | some ⟨hr⟩ =>
          have hpi : RawMor.pi1 Y₁ .top .omega (.chi X₁ Y₁ f₁ m₁) .true =
              .pi1 Y₂ .top .omega (.chi X₂ Y₂ f₂ m₂) .true := hr₁ ▸ hr₂ ▸ hr
          have ⟨hX, hY, hF, hM⟩ := rawMor_chi_inj (rawMor_pi1_inj hpi).2.2.2.1
          some ⟨by rw [hX, hY, hF, hM]⟩
        | none => none
    match fast? with
    | some res => some res
    | none =>
      match r.eqMor hf₁ hf₂ with
      | none => none
      | some ⟨hF⟩ =>
        have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
        have hPi1 : RawMor.pi1 X₁ X₁ Y₁ f₁ f₁ = .pi1 X₂ X₂ Y₂ f₂ f₂ := by rw [hX, hY, hF]
        have hPi2 : RawMor.pi2 X₁ X₁ Y₁ f₁ f₁ = .pi2 X₂ X₂ Y₂ f₂ f₂ := by rw [hX, hY, hF]
        match r.eqProof hm₁ hm₂ (some ⟨hPi1⟩) (some ⟨hPi2⟩) with
        | none => none
        | some ⟨hM⟩ => some ⟨by rw [hX, hY, hF, hM]⟩
  | _ => none

private def wfEqProof_chiUnique (r : WfEqRec) {Y₁ D₁ C₁ D₂ C₂ : RawOb}
    {f₁ g₁ u₁ v₁ l₁ r₁ l₂ r₂ : RawMor} {p₁ q₁ q : RawProof}
    (hp : WfProof (.chiUnique Y₁ f₁ g₁ u₁ v₁ p₁ q₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.chiUnique Y₁ f₁ g₁ u₁ v₁ p₁ q₁ = q)) :=
  match q with
  | .chiUnique Y₂ f₂ g₂ u₂ v₂ p₂ q₂ =>
    have ⟨hl₁, hr₁, hf₁, hg₁, hu₁, hv₁, hp₁, hq₁⟩ := wfProof_chiUnique_inv hp
    have ⟨hl₂, hr₂, hf₂, hg₂, hu₂, hv₂, hp₂, hq₂⟩ := wfProof_chiUnique_inv hq
    let hF? : Option (PLift (f₁ = f₂)) :=
      match castHintEq? hl₁ hl₂ hL? with
      | some res => some res
      | none => r.eqMor hf₁ hf₂
    match hF? with
    | none => none
    | some ⟨hF⟩ =>
      let hG? : Option (PLift (g₁ = g₂)) :=
        match castHintEq? hr₁ hr₂ hR? with
        | some res => some res
        | none => r.eqMor hg₁ hg₂
      match hG? with
      | none => none
      | some ⟨hG⟩ =>
        match r.eqMor hu₁ hu₂ with
        | none => none
        | some ⟨hU⟩ =>
          match r.eqMor hv₁ hv₂ with
          | none => none
          | some ⟨hV⟩ =>
            have hY : Y₁ = Y₂ := (wfMor_unique (hF ▸ hf₁) hf₂).1
            have hP1L : RawMor.comp (.fib Y₁ .top .omega f₁ .true) (.fib Y₁ .top .omega g₁ .true) Y₁
                  (.pi1 Y₁ .top .omega g₁ .true) u₁ =
                .comp (.fib Y₂ .top .omega f₂ .true) (.fib Y₂ .top .omega g₂ .true) Y₂
                  (.pi1 Y₂ .top .omega g₂ .true) u₂ := by
              rw [hY, hF, hG, hU]
            have hP1R : RawMor.pi1 Y₁ .top .omega f₁ .true = .pi1 Y₂ .top .omega f₂ .true := by
              rw [hY, hF]
            match r.eqProof hp₁ hp₂ (some ⟨hP1L⟩) (some ⟨hP1R⟩) with
            | none => none
            | some ⟨hP⟩ =>
              have hP2L : RawMor.comp (.fib Y₁ .top .omega g₁ .true) (.fib Y₁ .top .omega f₁ .true) Y₁
                    (.pi1 Y₁ .top .omega f₁ .true) v₁ =
                  .comp (.fib Y₂ .top .omega g₂ .true) (.fib Y₂ .top .omega f₂ .true) Y₂
                    (.pi1 Y₂ .top .omega f₂ .true) v₂ := by
                rw [hY, hF, hG, hV]
              have hP2R : RawMor.pi1 Y₁ .top .omega g₁ .true = .pi1 Y₂ .top .omega g₂ .true := by
                rw [hY, hG]
              match r.eqProof hq₁ hq₂ (some ⟨hP2L⟩) (some ⟨hP2R⟩) with
              | none => none
              | some ⟨hQ⟩ =>
                some ⟨by rw [hY, hF, hG, hU, hV, hP, hQ]⟩
  | _ => none

private def wfEqProof_imElim (r : WfEqRec) {E₁ B₁ D₁ C₁ D₂ C₂ : RawOb}
    {p₁ ψ₁ l₁ r₁ l₂ r₂ : RawMor} {h₁ q : RawProof}
    (hp : WfProof (.imElim E₁ B₁ p₁ ψ₁ h₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) :
    Option (PLift (RawProof.imElim E₁ B₁ p₁ ψ₁ h₁ = q)) :=
  match q with
  | .imElim E₂ B₂ p₂ ψ₂ h₂ =>
    have ⟨hl₁, hp₁, hψ₁, hh₁⟩ := wfProof_imElim_inv hp
    have ⟨hl₂, hp₂, hψ₂, hh₂⟩ := wfProof_imElim_inv hq
    let hPψ? : Option (PLift (p₁ = p₂) × PLift (ψ₁ = ψ₂)) :=
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp (rawImComp E₁ B₁ p₁) B₁ .omega ψ₁ (.pi1 B₁ .top .omega (.im E₁ B₁ p₁) .true) =
            .comp (rawImComp E₂ B₂ p₂) B₂ .omega ψ₂ (.pi1 B₂ .top .omega (.im E₂ B₂ p₂) .true) := hl₁ ▸ hl₂ ▸ hl
        have ⟨_, _, _, hψE, hpi⟩ := rawMor_comp_inj hc
        have hPE := (rawMor_im_inj (rawMor_pi1_inj hpi).2.2.2.1).2.2
        some (⟨hPE⟩, ⟨hψE⟩)
      | none =>
        match r.eqMor hp₁ hp₂ with
        | none => none
        | some ⟨hP⟩ =>
          match r.eqMor hψ₁ hψ₂ with
          | none => none
          | some ⟨hψE⟩ => some (⟨hP⟩, ⟨hψE⟩)
    match hPψ? with
    | none => none
    | some (⟨hP⟩, ⟨hψE⟩) =>
      have ⟨hE, hB⟩ := wfMor_unique (hP ▸ hp₁) hp₂
      have hL : RawMor.comp E₁ B₁ .omega ψ₁ p₁ = .comp E₂ B₂ .omega ψ₂ p₂ := by
        rw [hE, hB, hP, hψE]
      have hR : RawMor.comp E₁ .top .omega .true (.bang E₁) = .comp E₂ .top .omega .true (.bang E₂) := by
        rw [hE]
      match r.eqProof hh₁ hh₂ (some ⟨hL⟩) (some ⟨hR⟩) with
      | none => none
      | some ⟨hH⟩ =>
        some ⟨by rw [hE, hB, hP, hψE, hH]⟩
  | _ => none

private def wfEqProof_imElimParam (r : WfEqRec) {P₁ E₁ B₁ D₁ C₁ D₂ C₂ : RawOb}
    {p₁ ρ₁ l₁ r₁ l₂ r₂ : RawMor} {h₁ q : RawProof}
    (hp : WfProof (.imElimParam P₁ E₁ B₁ p₁ ρ₁ h₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) :
    Option (PLift (RawProof.imElimParam P₁ E₁ B₁ p₁ ρ₁ h₁ = q)) :=
  match q with
  | .imElimParam P₂ E₂ B₂ p₂ ρ₂ h₂ =>
    have ⟨hl₁, _, hp₁, hρ₁, hh₁⟩ := wfProof_imElimParam_inv hp
    have ⟨hl₂, _, hp₂, hρ₂, hh₂⟩ := wfProof_imElimParam_inv hq
    match r.eqMor hp₁ hp₂ with
    | none => none
    | some ⟨hP⟩ =>
      let hρ? : Option (PLift (ρ₁ = ρ₂)) :=
        match castHintEq? hl₁ hl₂ hL? with
        | some res => some res
        | none => r.eqMor hρ₁ hρ₂
      match hρ? with
      | none => none
      | some ⟨hρ⟩ =>
        have ⟨hE, hB⟩ := wfMor_unique (hP ▸ hp₁) hp₂
        have hProd := (wfMor_unique (hρ ▸ hρ₁) hρ₂).1
        have hPOb : P₁ = P₂ := (rawProd_inj hProd).1
        have hL : RawMor.comp (rawProd P₁ E₁) (rawProd P₁ (rawImComp E₁ B₁ p₁)) .omega ρ₁ (rawImParamMap P₁ E₁ B₁ p₁) =
            .comp (rawProd P₂ E₂) (rawProd P₂ (rawImComp E₂ B₂ p₂)) .omega ρ₂ (rawImParamMap P₂ E₂ B₂ p₂) := by
          rw [hPOb, hE, hB, hP, hρ]
        have hR : RawMor.comp (rawProd P₁ E₁) .top .omega .true (.bang (rawProd P₁ E₁)) =
            .comp (rawProd P₂ E₂) .top .omega .true (.bang (rawProd P₂ E₂)) := by
          rw [hPOb, hE]
        match r.eqProof hh₁ hh₂ (some ⟨hL⟩) (some ⟨hR⟩) with
        | none => none
        | some ⟨hH⟩ =>
          some ⟨by rw [hPOb, hE, hB, hP, hρ, hH]⟩
  | _ => none

private def wfEqProof_imDescParamBeta (r : WfEqRec) {P₁ E₁ B₁ Z₁ D₁ C₁ D₂ C₂ : RawOb}
    {p₁ f₁ l₁ r₁ l₂ r₂ : RawMor} {hResp₁ q : RawProof}
    (hp : WfProof (.imDescParamBeta P₁ E₁ B₁ Z₁ p₁ f₁ hResp₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.imDescParamBeta P₁ E₁ B₁ Z₁ p₁ f₁ hResp₁ = q)) :=
  match q with
  | .imDescParamBeta P₂ E₂ B₂ Z₂ p₂ f₂ hResp₂ =>
    have ⟨hl₁, hr₁, _, _, hp₁, hf₁, hh₁⟩ := wfProof_imDescParamBeta_inv hp
    have ⟨hl₂, hr₂, _, _, hp₂, hf₂, hh₂⟩ := wfProof_imDescParamBeta_inv hq
    match hL? with
    | some ⟨hl⟩ =>
      have hc : RawMor.comp (rawProd P₁ E₁) (rawProd P₁ (rawImComp E₁ B₁ p₁)) Z₁
            (.imDescParam P₁ E₁ B₁ Z₁ p₁ f₁ hResp₁) (rawImParamMap P₁ E₁ B₁ p₁) =
          .comp (rawProd P₂ E₂) (rawProd P₂ (rawImComp E₂ B₂ p₂)) Z₂
            (.imDescParam P₂ E₂ B₂ Z₂ p₂ f₂ hResp₂) (rawImParamMap P₂ E₂ B₂ p₂) := hl₁ ▸ hl₂ ▸ hl
      have hDesc := (rawMor_comp_inj hc).2.2.2.1
      have ⟨hP, hE, hB, hZ, hPr, hF, hH⟩ := rawMor_imDescParam_inj hDesc
      some ⟨by rw [hP, hE, hB, hZ, hPr, hF, hH]⟩
    | none =>
      match r.eqMor hp₁ hp₂ with
      | none => none
      | some ⟨hP⟩ =>
        let hF? : Option (PLift (f₁ = f₂)) :=
          match castHintEq? hr₁ hr₂ hR? with
          | some res => some res
          | none => r.eqMor hf₁ hf₂
        match hF? with
        | none => none
        | some ⟨hF⟩ =>
          have ⟨hE, hB⟩ := wfMor_unique (hP ▸ hp₁) hp₂
          have ⟨hProd, hZ⟩ := wfMor_unique (hF ▸ hf₁) hf₂
          have hPOb : P₁ = P₂ := (rawProd_inj hProd).1
          have hL : RawMor.comp (rawProd P₁ (.fib E₁ E₁ B₁ p₁ p₁)) (rawProd P₁ E₁) Z₁ f₁
                (rawProdMap P₁ (.fib E₁ E₁ B₁ p₁ p₁) P₁ E₁ (.id P₁) (.pi1 E₁ E₁ B₁ p₁ p₁)) =
              .comp (rawProd P₂ (.fib E₂ E₂ B₂ p₂ p₂)) (rawProd P₂ E₂) Z₂ f₂
                (rawProdMap P₂ (.fib E₂ E₂ B₂ p₂ p₂) P₂ E₂ (.id P₂) (.pi1 E₂ E₂ B₂ p₂ p₂)) := by
            rw [hPOb, hE, hB, hZ, hP, hF]
          have hR : RawMor.comp (rawProd P₁ (.fib E₁ E₁ B₁ p₁ p₁)) (rawProd P₁ E₁) Z₁ f₁
                (rawProdMap P₁ (.fib E₁ E₁ B₁ p₁ p₁) P₁ E₁ (.id P₁) (.pi2 E₁ E₁ B₁ p₁ p₁)) =
              .comp (rawProd P₂ (.fib E₂ E₂ B₂ p₂ p₂)) (rawProd P₂ E₂) Z₂ f₂
                (rawProdMap P₂ (.fib E₂ E₂ B₂ p₂ p₂) P₂ E₂ (.id P₂) (.pi2 E₂ E₂ B₂ p₂ p₂)) := by
            rw [hPOb, hE, hB, hZ, hP, hF]
          match r.eqProof hh₁ hh₂ (some ⟨hL⟩) (some ⟨hR⟩) with
          | none => none
          | some ⟨hH⟩ =>
            some ⟨by rw [hPOb, hE, hB, hZ, hP, hF, hH]⟩
  | _ => none

private def wfEqProof_diagElim (r : WfEqRec) {Γ₁ X₁ D₁ C₁ D₂ C₂ : RawOb}
    {m₁ h₁ q : RawProof} {t₁ u₁ l₁ r₁ l₂ r₂ : RawMor}
    (hp : WfProof (.diagElim Γ₁ X₁ m₁ t₁ u₁ h₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂)
    (hL? : Option (PLift (l₁ = l₂))) (hR? : Option (PLift (r₁ = r₂))) :
    Option (PLift (RawProof.diagElim Γ₁ X₁ m₁ t₁ u₁ h₁ = q)) :=
  match q with
  | .diagElim Γ₂ X₂ m₂ t₂ u₂ h₂ =>
    have ⟨hl₁, hr₁, _, _, hm₁, ht₁, hu₁, hh₁⟩ := wfProof_diagElim_inv hp
    have ⟨hl₂, hr₂, _, _, hm₂, ht₂, hu₂, hh₂⟩ := wfProof_diagElim_inv hq
    let hT? : Option (PLift (t₁ = t₂)) :=
      match castHintEq? hl₁ hl₂ hL? with
      | some res => some res
      | none => r.eqMor ht₁ ht₂
    match hT? with
    | none => none
    | some ⟨hT⟩ =>
      let hU? : Option (PLift (u₁ = u₂)) :=
        match castHintEq? hr₁ hr₂ hR? with
        | some res => some res
        | none => r.eqMor hu₁ hu₂
      match hU? with
      | none => none
      | some ⟨hU⟩ =>
        have ⟨hΓ, hX⟩ := wfMor_unique (hT ▸ ht₁) ht₂
        have hML : RawMor.pi1 X₁ X₁ (rawProd X₁ X₁) (rawDiag X₁) (rawDiag X₁) =
            .pi1 X₂ X₂ (rawProd X₂ X₂) (rawDiag X₂) (rawDiag X₂) := by rw [hX]
        have hMR : RawMor.pi2 X₁ X₁ (rawProd X₁ X₁) (rawDiag X₁) (rawDiag X₁) =
            .pi2 X₂ X₂ (rawProd X₂ X₂) (rawDiag X₂) (rawDiag X₂) := by rw [hX]
        match r.eqProof hm₁ hm₂ (some ⟨hML⟩) (some ⟨hMR⟩) with
        | none => none
        | some ⟨hM⟩ =>
          have hL : RawMor.comp Γ₁ (rawProd X₁ X₁) .omega (.chi X₁ (rawProd X₁ X₁) (rawDiag X₁) m₁) (rawPair Γ₁ X₁ X₁ t₁ u₁) =
              .comp Γ₂ (rawProd X₂ X₂) .omega (.chi X₂ (rawProd X₂ X₂) (rawDiag X₂) m₂) (rawPair Γ₂ X₂ X₂ t₂ u₂) := by
            rw [hΓ, hX, hM, hT, hU]
          have hR : RawMor.comp Γ₁ .top .omega .true (.bang Γ₁) = .comp Γ₂ .top .omega .true (.bang Γ₂) := by
            rw [hΓ]
          match r.eqProof hh₁ hh₂ (some ⟨hL⟩) (some ⟨hR⟩) with
          | none => none
          | some ⟨hH⟩ =>
            some ⟨by rw [hΓ, hX, hM, hT, hU, hH]⟩
  | _ => none

private def wfEqProof_acNat (r : WfEqRec) {E₁ Γ₁ D₁ C₁ D₂ C₂ : RawOb}
    {p₁ l₁ r₁ l₂ r₂ : RawMor} {h₁ q : RawProof}
    (hp : WfProof (.acNat E₁ Γ₁ p₁ h₁) D₁ C₁ l₁ r₁)
    (hq : WfProof q D₂ C₂ l₂ r₂) :
    Option (PLift (RawProof.acNat E₁ Γ₁ p₁ h₁ = q)) :=
  match q with
  | .acNat E₂ Γ₂ p₂ h₂ =>
    have ⟨hp₁, hh₁⟩ := wfProof_acNat_inv hp
    have ⟨hp₂, hh₂⟩ := wfProof_acNat_inv hq
    match r.eqMor hp₁ hp₂ with
    | none => none
    | some ⟨hP⟩ =>
      have ⟨hE, hGN⟩ := wfMor_unique (hP ▸ hp₁) hp₂
      have hΓ : Γ₁ = Γ₂ := (rawProd_inj hGN).1
      have hL : RawMor.im E₁ (rawProd Γ₁ .nat) p₁ = .im E₂ (rawProd Γ₂ .nat) p₂ := by
        rw [hE, hΓ, hP]
      have hR : RawMor.comp (rawProd Γ₁ .nat) .top .omega .true (.bang (rawProd Γ₁ .nat)) =
          .comp (rawProd Γ₂ .nat) .top .omega .true (.bang (rawProd Γ₂ .nat)) := by
        rw [hΓ]
      match r.eqProof hh₁ hh₂ (some ⟨hL⟩) (some ⟨hR⟩) with
      | none => none
      | some ⟨hH⟩ =>
        some ⟨by rw [hE, hΓ, hP, hH]⟩
  | _ => none

private def wfEqProofStep (r : WfEqRec) :
    ∀ {X₁ Y₁ X₂ Y₂ : RawOb} {l₁ r₁ l₂ r₂ : RawMor} {p q : RawProof},
    WfProof p X₁ Y₁ l₁ r₁ → WfProof q X₂ Y₂ l₂ r₂ →
    Option (PLift (l₁ = l₂)) → Option (PLift (r₁ = r₂)) → Option (PLift (p = q))
  | _, _, _, _, _, _, _, _, .refl _ _ f₁, q, hp, hq, hL?, hR? =>
    match q with
    | .refl _ _ f₂ =>
      have ⟨hl₁, hr₁, hf₁⟩ := wfProof_refl_inv hp
      have ⟨hl₂, hr₂, hf₂⟩ := wfProof_refl_inv hq
      let hF? : Option (PLift (f₁ = f₂)) :=
        match castHintEq? hl₁ hl₂ hL? with
        | some res => some res
        | none =>
          match castHintEq? hr₁ hr₂ hR? with
          | some res => some res
          | none => r.eqMor hf₁ hf₂
      match hF? with
      | none => none
      | some ⟨hF⟩ =>
        some ⟨by
          have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
          rw [hX, hY, hF]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .sym _ _ _ _ p₁, q, hp, hq, hL?, hR? =>
    match q with
    | .sym _ _ _ _ p₂ =>
      have ⟨hl₁, hr₁, hp₁⟩ := wfProof_sym_inv hp
      have ⟨hl₂, hr₂, hp₂⟩ := wfProof_sym_inv hq
      match r.eqProof hp₁ hp₂ hR? hL? with
      | none => none
      | some ⟨hP⟩ =>
        some ⟨by
          have ⟨hX, hY, hR, hL⟩ := wfProof_unique (hP ▸ hp₁) hp₂
          have hF := hr₁.symm.trans (hR.trans hr₂)
          have hG := hl₁.symm.trans (hL.trans hl₂)
          rw [hX, hY, hF, hG, hP]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .trans _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_trans r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .cong _ _ _ _ _ _ _ p₁ q₁, q, hp, hq, hL?, hR? =>
    match q with
    | .cong _ _ _ _ _ _ _ p₂ q₂ =>
      have ⟨hl₁, hr₁, hp₁, hq₁⟩ := wfProof_cong_inv hp
      have ⟨hl₂, hr₂, hp₂, hq₂⟩ := wfProof_cong_inv hq
      let (f1?, g1?) := splitCompPair? hl₁ hl₂ hL?
      let (f2?, g2?) := splitCompPair? hr₁ hr₂ hR?
      match r.eqProof hp₁ hp₂ f1? f2? with
      | none => none
      | some ⟨hP⟩ =>
        match r.eqProof hq₁ hq₂ g1? g2? with
        | none => none
        | some ⟨hQ⟩ =>
          some ⟨by
            have ⟨hY, hZ, hF1, hF2⟩ := wfProof_unique (hP ▸ hp₁) hp₂
            have ⟨hX, _, hG1, hG2⟩ := wfProof_unique (hQ ▸ hq₁) hq₂
            rw [hX, hY, hZ, hF1, hF2, hG1, hG2, hP, hQ]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .ass _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_ass r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .leftId _ _ f₁, q, hp, hq, hL?, hR? =>
    match q with
    | .leftId _ _ f₂ =>
      have ⟨hl₁, hr₁, hf₁⟩ := wfProof_leftId_inv hp
      have ⟨hl₂, hr₂, hf₂⟩ := wfProof_leftId_inv hq
      let hF? : Option (PLift (f₁ = f₂)) :=
        match castHintEq? hr₁ hr₂ hR? with
        | some res => some res
        | none =>
          match (splitCompPair? hl₁ hl₂ hL?).2 with
          | some res => some res
          | none => r.eqMor hf₁ hf₂
      match hF? with
      | none => none
      | some ⟨hF⟩ =>
        some ⟨by
          have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
          rw [hX, hY, hF]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .rightId _ _ f₁, q, hp, hq, hL?, hR? =>
    match q with
    | .rightId _ _ f₂ =>
      have ⟨hl₁, hr₁, hf₁⟩ := wfProof_rightId_inv hp
      have ⟨hl₂, hr₂, hf₂⟩ := wfProof_rightId_inv hq
      let hF? : Option (PLift (f₁ = f₂)) :=
        match castHintEq? hr₁ hr₂ hR? with
        | some res => some res
        | none =>
          match (splitCompPair? hl₁ hl₂ hL?).1 with
          | some res => some res
          | none => r.eqMor hf₁ hf₂
      match hF? with
      | none => none
      | some ⟨hF⟩ =>
        some ⟨by
          have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
          rw [hX, hY, hF]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .term X₁ f₁ g₁, q, hp, hq, hL?, hR? =>
    match q with
    | .term X₂ f₂ g₂ =>
      have ⟨hX₁, hl₁, hr₁, hf₁, hg₁⟩ := wfProof_term_inv hp
      have ⟨hX₂, hl₂, hr₂, hf₂, hg₂⟩ := wfProof_term_inv hq
      let hF? : Option (PLift (f₁ = f₂)) :=
        match castHintEq? hl₁ hl₂ hL? with
        | some res => some res
        | none => r.eqMor hf₁ hf₂
      match hF? with
      | none => none
      | some ⟨hF⟩ =>
        let hG? : Option (PLift (g₁ = g₂)) :=
          match castHintEq? hr₁ hr₂ hR? with
          | some res => some res
          | none => r.eqMor hg₁ hg₂
        match hG? with
        | none => none
        | some ⟨hG⟩ =>
          some ⟨by
            have hD := (wfMor_unique (hF ▸ hf₁) hf₂).1
            have hX : X₁ = X₂ := hX₁.trans (hD.trans hX₂.symm)
            rw [hX, hF, hG]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .pi1Pi2 _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_pi1Pi2 r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .fib1 _ _ _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_fib1 r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .fib2 _ _ _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_fib2 r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .fibUnique _ _ _ _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_fibUnique r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .curryEval _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_curryEval r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .curryUnique _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_curryUnique r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .recZ X₁ z₁ s₁, q, hp, hq, hL?, hR? =>
    match q with
    | .recZ X₂ z₂ s₂ =>
      have ⟨hl₁, hr₁, hz₁, hs₁⟩ := wfProof_recZ_inv hp
      have ⟨hl₂, hr₂, hz₂, hs₂⟩ := wfProof_recZ_inv hq
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp .top .nat X₁ (.natRec X₁ z₁ s₁) .zero =
            .comp .top .nat X₂ (.natRec X₂ z₂ s₂) .zero := hl₁ ▸ hl₂ ▸ hl
        have hNr := (rawMor_comp_inj hc).2.2.2.1
        have ⟨hX, hZ, hS⟩ := rawMor_natRec_inj hNr
        some ⟨by rw [hX, hZ, hS]⟩
      | none =>
        let hZ? : Option (PLift (z₁ = z₂)) :=
          match castHintEq? hr₁ hr₂ hR? with
          | some res => some res
          | none => r.eqMor hz₁ hz₂
        match hZ? with
        | none => none
        | some ⟨hZ⟩ =>
          match r.eqMor hs₁ hs₂ with
          | none => none
          | some ⟨hS⟩ =>
            some ⟨by
              have ⟨_, hX⟩ := wfMor_unique (hZ ▸ hz₁) hz₂
              rw [hX, hZ, hS]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .recS _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_recS r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .recUnique _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_recUnique r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .chiComm X₁ Y₁ f₁ m₁, q, hp, hq, hL?, _ =>
    match q with
    | .chiComm X₂ Y₂ f₂ m₂ =>
      have ⟨hl₁, hf₁, hm₁⟩ := wfProof_chiComm_inv hp
      have ⟨hl₂, hf₂, hm₂⟩ := wfProof_chiComm_inv hq
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp X₁ Y₁ .omega (.chi X₁ Y₁ f₁ m₁) f₁ =
            .comp X₂ Y₂ .omega (.chi X₂ Y₂ f₂ m₂) f₂ := hl₁ ▸ hl₂ ▸ hl
        have hChi := (rawMor_comp_inj hc).2.2.2.1
        have ⟨hX, hY, hF, hM⟩ := rawMor_chi_inj hChi
        some ⟨by rw [hX, hY, hF, hM]⟩
      | none =>
        match r.eqMor hf₁ hf₂ with
        | none => none
        | some ⟨hF⟩ =>
          have ⟨hX, hY⟩ := wfMor_unique (hF ▸ hf₁) hf₂
          have hPi1 : RawMor.pi1 X₁ X₁ Y₁ f₁ f₁ = .pi1 X₂ X₂ Y₂ f₂ f₂ := by rw [hX, hY, hF]
          have hPi2 : RawMor.pi2 X₁ X₁ Y₁ f₁ f₁ = .pi2 X₂ X₂ Y₂ f₂ f₂ := by rw [hX, hY, hF]
          match r.eqProof hm₁ hm₂ (some ⟨hPi1⟩) (some ⟨hPi2⟩) with
          | none => none
          | some ⟨hM⟩ => some ⟨by rw [hX, hY, hF, hM]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .omegaFactor _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_omegaFactor r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .chiUnique _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_chiUnique r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .imIntro E₁ B₁ p₁, q, hp, hq, hL?, _ =>
    match q with
    | .imIntro E₂ B₂ p₂ =>
      have ⟨hl₁, hp₁⟩ := wfProof_imIntro_inv hp
      have ⟨hl₂, hp₂⟩ := wfProof_imIntro_inv hq
      match hL? with
      | some ⟨hl⟩ =>
        have hc : RawMor.comp E₁ B₁ .omega (.im E₁ B₁ p₁) p₁ =
            .comp E₂ B₂ .omega (.im E₂ B₂ p₂) p₂ := hl₁ ▸ hl₂ ▸ hl
        have hIm := (rawMor_comp_inj hc).2.2.2.1
        have ⟨hE, hB, hP⟩ := rawMor_im_inj hIm
        some ⟨by rw [hE, hB, hP]⟩
      | none =>
        match r.eqMor hp₁ hp₂ with
        | none => none
        | some ⟨hP⟩ =>
          some ⟨by
            have ⟨hE, hB⟩ := wfMor_unique (hP ▸ hp₁) hp₂
            rw [hE, hB, hP]⟩
    | _ => none
  | _, _, _, _, _, _, _, _, .imElim _ _ _ _ _, _, hp, hq, hL?, _ =>
    wfEqProof_imElim r hp hq hL?
  | _, _, _, _, _, _, _, _, .imElimParam _ _ _ _ _ _, _, hp, hq, hL?, _ =>
    wfEqProof_imElimParam r hp hq hL?
  | _, _, _, _, _, _, _, _, .imDescParamBeta _ _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_imDescParamBeta r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .diagElim _ _ _ _ _ _, _, hp, hq, hL?, hR? =>
    wfEqProof_diagElim r hp hq hL? hR?
  | _, _, _, _, _, _, _, _, .acNat _ _ _ _, _, hp, hq, _, _ =>
    wfEqProof_acNat r hp hq

private def mkWfEqRec : Nat → WfEqRec
  | 0 => ⟨fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩
  | fuel + 1 =>
    ⟨ fun ha hb => wfEqObStep (mkWfEqRec fuel) ha hb
    , fun hf hg => wfEqMorStep (mkWfEqRec fuel) hf hg
    , fun hp hq hL? hR? => wfEqProofStep (mkWfEqRec fuel) hp hq hL? hR? ⟩

def verifyDagCert (cert : DagCert) :
    Option (Σ dom cod : RawOb, Σ lhs rhs : RawMor, Σ p : RawProof,
      PLift (WfProof p dom cod lhs rhs ∧ p.isPure = true)) :=
  let init : CheckedDag := ⟨#[], arrGet?_empty⟩
  match checkEntriesLoop cert.entries cert.entries.size 0 init with
  | none => none
  | some st =>
    match getProofCell st cert.root with
    | none => none
    | some cp => some ⟨cp.dom, cp.cod, cp.lhs, cp.rhs, cp.raw, ⟨cp.hWf, cp.hPure⟩⟩

/-- Tree-input endpoint check: compares unshared `RawMor` terms `f` and `g` against a verified DAG certificate.
    For DAG-native verification without expanding `RawMor` trees, use `verifyDagCertPrefix` or `verifyDagCertAgainstDag`. -/
def verifyDagCertEndpointsWf {X Y : RawOb} {f g : RawMor}
    (hf : WfMor f X Y) (hg : WfMor g X Y) (cert : DagCert) :
    Option (Σ p : RawProof, PLift (WfProof p X Y f g ∧ p.isPure = true)) :=
  match verifyDagCert cert with
  | none => none
  | some ⟨_, _, _, _, p, ⟨hWf, hPure⟩⟩ =>
    have ⟨hLhsWf, hRhsWf⟩ := wfProof_endpoints hWf
    let eqRec := mkWfEqRec (16 * cert.entries.size + 64)
    match eqRec.eqMor hLhsWf hf with
    | none => none
    | some ⟨hLhs⟩ =>
      have ⟨hDom, hCod⟩ := wfMor_unique (hLhs ▸ hLhsWf) hf
      match eqRec.eqMor hRhsWf hg with
      | none => none
      | some ⟨hRhs⟩ =>
        some ⟨p, ⟨wfProof_cast_endpoints hDom hCod hLhs hRhs hWf, hPure⟩⟩

/-- Tree-input endpoint check: structurally compares unshared `RawOb`/`RawMor` endpoints against a verified DAG certificate.
    For DAG-native verification without expanding `RawMor` trees, use `verifyDagCertPrefix` or `verifyDagCertAgainstDag`. -/
def verifyDagCertEndpoints (X Y : RawOb) (f g : RawMor) (cert : DagCert) :
    Option (Σ p : RawProof, PLift (WfProof p X Y f g ∧ p.isPure = true)) :=
  match verifyDagCert cert with
  | none => none
  | some ⟨dom, cod, lhs, rhs, p, ⟨hWf, hPure⟩⟩ =>
    match eqOb? dom X, eqOb? cod Y, eqMor? lhs f, eqMor? rhs g with
    | some ⟨hDom⟩, some ⟨hCod⟩, some ⟨hLhs⟩, some ⟨hRhs⟩ =>
      some ⟨p, ⟨wfProof_cast_endpoints hDom hCod hLhs hRhs hWf, hPure⟩⟩
    | _, _, _, _ => none

/-- Tree-input typed certificate wrapper over `verifyDagCertEndpointsWf` (compares unshared `RawMor` endpoints `f`, `g`).
    For linear-time DAG-native certification from an endpoint spec, use `verifyDagCertPrefixFor` or `verifyDagCertAgainstDagFor`. -/
def certifyDagCert {X Y : Ob} (f g : X ⟶ Y) (cert : DagCert) :
    Option { p' : f ≅ g // p'.isPure = true } :=
  match verifyDagCertEndpointsWf f.wf g.wf cert with
  | none => none
  | some ⟨p, ⟨hWf, hPure⟩⟩ =>
    let res := Proof.ofPureRawTyped (X := X) (Y := Y) (f := f) (g := g) p hWf hPure
    some ⟨res.1, res.2.2⟩

-- ============================================================
-- Section 6: Zero-Axiom Pointer-Memoized `rawProofToDag` Serializer
-- ============================================================

private inductive EntryMeta : Type where
  | ob    : EntryMeta
  | mor   : Nat → Nat → EntryMeta
  | proof : Nat → Nat → Nat → Nat → EntryMeta

private structure DagState : Type where
  entries : Array DagEntry
  metas   : Array EntryMeta
  buckets : Array (List (DagEntry × Nat))

private def mix1 (t a : Nat) : Nat :=
  (t * 1315423911 + a * 2654435761 + 1013904223) % 4294967291

private def mix2 (t a b : Nat) : Nat :=
  mix1 (mix1 t a) b

private def mix3 (t a b c : Nat) : Nat :=
  mix1 (mix2 t a b) c

private def mix4 (t a b c d : Nat) : Nat :=
  mix1 (mix3 t a b c) d

private def mix5 (t a b c d e : Nat) : Nat :=
  mix1 (mix4 t a b c d) e

private def mix6 (t a b c d e f : Nat) : Nat :=
  mix1 (mix5 t a b c d e) f

private def mix7 (t a b c d e f g : Nat) : Nat :=
  mix1 (mix6 t a b c d e f) g

private def mix9 (t a b c d e f g h i : Nat) : Nat :=
  mix1 (mix1 (mix7 t a b c d e f g) h) i

private def hashDagProofSkel : DagProofSkel → Nat
  | .refl x y f => mix3 40 x y f
  | .sym x y f g p => mix5 41 x y f g p
  | .trans x y f g h p q => mix7 42 x y f g h p q
  | .cong x y z f1 f2 g1 g2 p q => mix9 43 x y z f1 f2 g1 g2 p q
  | .ass x y z u f g h => mix7 44 x y z u f g h
  | .leftId x y f => mix3 45 x y f
  | .rightId x y f => mix3 46 x y f
  | .term x f g => mix3 47 x f g
  | .pi1Pi2 x y s f g => mix5 48 x y s f g
  | .fib1 x y s z f g u v p => mix9 49 x y s z f g u v p
  | .fib2 x y s z f g u v p => mix9 50 x y s z f g u v p
  | .fibUnique x y s z f g a b p1 p2 => mix1 (mix9 51 x y s z f g a b p1) p2
  | .curryEval x y z f q => mix5 52 x y z f q
  | .curryUnique x y z f g q p => mix7 53 x y z f g q p
  | .recZ x z s => mix3 54 x z s
  | .recS x z s => mix3 55 x z s
  | .recUnique x z s f pz ps => mix6 56 x z s f pz ps
  | .chiComm x y f m => mix4 57 x y f m
  | .omegaFactor x y f m => mix4 58 x y f m
  | .chiUnique y f g u v p1 p2 => mix7 59 y f g u v p1 p2
  | .imIntro e b p => mix3 60 e b p
  | .imElim e b p psi h => mix5 61 e b p psi h
  | .imElimParam pOb e b pr rho h => mix6 62 pOb e b pr rho h
  | .imDescParamBeta pOb e b z pr f hResp => mix7 63 pOb e b z pr f hResp
  | .diagElim g x m t u h => mix6 64 g x m t u h

private def hashDagOb : DagOb → Nat
  | .top => 1
  | .nat => 2
  | .omega => 3
  | .exp y x => mix2 4 y x
  | .fib x y s f g => mix5 5 x y s f g

private def hashDagMor : DagMor → Nat
  | .id x => mix1 10 x
  | .comp x y z f g => mix5 11 x y z f g
  | .bang x => mix1 12 x
  | .pi1 x y s f g => mix5 13 x y s f g
  | .pi2 x y s f g => mix5 14 x y s f g
  | .fib x y s z f g u v p => mix9 15 x y s z f g u v p
  | .eval x y => mix2 16 x y
  | .curry x y z f => mix4 17 x y z f
  | .zero => 18
  | .suc => 19
  | .natRec x z s => mix3 20 x z s
  | .true => 21
  | .chi x y f m => mix4 22 x y f m
  | .omega x y f m => mix4 23 x y f m
  | .im e b p => mix3 24 e b p
  | .imDescParam p e b z pr f h => mix7 25 p e b z pr f h

private def hashDagProofRule : DagProofRule → Nat
  | .refl f => mix1 40 f
  | .sym p => mix1 41 p
  | .trans p q => mix2 42 p q
  | .cong p q => mix2 43 p q
  | .ass f g h => mix3 44 f g h
  | .leftId f => mix1 45 f
  | .rightId f => mix1 46 f
  | .term x f g => mix3 47 x f g
  | .pi1Pi2 f g => mix2 48 f g
  | .fib1 p => mix1 49 p
  | .fib2 p => mix1 50 p
  | .fibUnique f g a b p q => mix6 51 f g a b p q
  | .curryEval x y z f q => mix5 52 x y z f q
  | .curryUnique x y z f g q p => mix7 53 x y z f g q p
  | .recZ x z s => mix3 54 x z s
  | .recS x z s => mix3 55 x z s
  | .recUnique x z s f pz ps => mix6 56 x z s f pz ps
  | .chiComm f m => mix2 57 f m
  | .omegaFactor f m => mix2 58 f m
  | .chiUnique y f g u v p q => mix7 59 y f g u v p q
  | .imIntro p => mix1 60 p
  | .imElim p psi h => mix3 61 p psi h
  | .imElimParam p pM rho h => mix4 62 p pM rho h
  | .imDescParamBeta p z pM f h => mix5 63 p z pM f h
  | .diagElim g x m t u h => mix6 64 g x m t u h

private def hashDagEntry : DagEntry → Nat
  | .ob o => mix1 100 (hashDagOb o)
  | .mor m => mix3 101 m.domIdx m.codIdx (hashDagMor m.op)
  | .proof p => mix5 102 p.domIdx p.codIdx p.lhsIdx p.rhsIdx (hashDagProofRule p.rule)

private def mkBucketsLoop : Nat → Array (List (DagEntry × Nat)) → Array (List (DagEntry × Nat))
  | 0, acc => acc
  | n + 1, acc => mkBucketsLoop n (acc.push [])

private def mkBuckets (n : Nat) : Array (List (DagEntry × Nat)) :=
  mkBucketsLoop n (Array.mkEmpty n)

private def bucketFind : List (DagEntry × Nat) → DagEntry → Option Nat
  | [], _ => none
  | (k, idx) :: rest, target =>
    match decEq k target with
    | isTrue _ => some idx
    | isFalse _ => bucketFind rest target

private def arrSet {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v else a

private def insertIntoBucket (buckets : Array (List (DagEntry × Nat))) (e : DagEntry) (idx : Nat) :
    Array (List (DagEntry × Nat)) :=
  if buckets.size == 0 then buckets
  else
    let bIdx := (hashDagEntry e) % buckets.size
    let cur := (arrGet? buckets bIdx).getD []
    arrSet buckets bIdx ((e, idx) :: cur)

private def rehashLoop (entries : Array DagEntry) (buckets : Array (List (DagEntry × Nat))) :
    Nat → Nat → Array (List (DagEntry × Nat))
  | 0, _ => buckets
  | fuel + 1, i =>
    match arrGet? entries i with
    | none => buckets
    | some e => rehashLoop entries (insertIntoBucket buckets e i) fuel (i + 1)

private def emptyDagState : DagState :=
  { entries := #[]
    metas := #[]
    buckets := mkBuckets 1024 }

private def internEntry (e : DagEntry) (m : EntryMeta) (st : DagState) : Nat × DagState :=
  let ⟨entries, metas, buckets⟩ := st
  let bSize := if buckets.size == 0 then 1 else buckets.size
  let bIdx := (hashDagEntry e) % bSize
  let bucket := (arrGet? buckets bIdx).getD []
  match bucketFind bucket e with
  | some idx => (idx, ⟨entries, metas, buckets⟩)
  | none =>
    let idx := entries.size
    let entries' := entries.push e
    let metas' := metas.push m
    let buckets' :=
      if entries'.size * 2 ≥ bSize then
        let newCap := bSize * 2
        rehashLoop entries' (mkBuckets newCap) entries'.size 0
      else
        arrSet buckets bIdx ((e, idx) :: bucket)
    (idx, ⟨entries', metas', buckets'⟩)

private def getMeta (st : DagState) (idx : Nat) : Option EntryMeta :=
  arrGet? st.metas idx

private def getDagEntry (st : DagState) (idx : Nat) : Option DagEntry :=
  arrGet? st.entries idx

private def isTopObEntry (st : DagState) (obIdx : Nat) : Bool :=
  match getDagEntry st obIdx with
  | some (.ob .top) => true
  | _ => false

private def isNatObEntry (st : DagState) (obIdx : Nat) : Bool :=
  match getDagEntry st obIdx with
  | some (.ob .nat) => true
  | _ => false

private def getMorEndpoints (st : DagState) (mIdx : Nat) : Option (Nat × Nat) :=
  match getMeta st mIdx with
  | some (.mor d c) => some (d, c)
  | _ => none

private def getProofEndpoints (st : DagState) (pIdx : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match getMeta st pIdx with
  | some (.proof d c l r) => some (d, c, l, r)
  | _ => none

private def getFibObChildren (st : DagState) (obIdx : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match getDagEntry st obIdx with
  | some (.ob (.fib x y s f g)) => some (x, y, s, f, g)
  | _ => none

private def getCompMorChildren (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .comp x y z f g, .. }) => some (x, y, z, f, g)
  | _ => none

private def getPi1Children (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .pi1 x y s f g, .. }) => some (x, y, s, f, g)
  | _ => none

private def getPi2Children (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .pi2 x y s f g, .. }) => some (x, y, s, f, g)
  | _ => none

private def getFibMorChildren (st : DagState) (mIdx : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .fib x y s z f g u v p, .. }) => some (x, y, s, z, f, g, u, v, p)
  | _ => none

private def getCurryChildren (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .curry x y z f, .. }) => some (x, y, z, f)
  | _ => none

private def getNatRecChildren (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .natRec x z s, .. }) => some (x, z, s)
  | _ => none

private def getChiChildren (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .chi x y f m, .. }) => some (x, y, f, m)
  | _ => none

private def getOmegaMorChildren (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .omega x y f m, .. }) => some (x, y, f, m)
  | _ => none

private def getImChildren (st : DagState) (mIdx : Nat) : Option (Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .im e b p, .. }) => some (e, b, p)
  | _ => none

private def getImDescParamChildren (st : DagState) (mIdx : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match getDagEntry st mIdx with
  | some (.mor { op := .imDescParam p e b z pr f h, .. }) => some (p, e, b, z, pr, f, h)
  | _ => none

-- O(1) entry interners

@[inline] private def seqIntern (f1 : DagState → Nat × DagState)
    (f2 : Nat → DagState → Nat × DagState) (st : DagState) : Nat × DagState :=
  match f1 st with
  | (a, st1) => f2 a st1

private def internTop : DagState → Nat × DagState :=
  internEntry (.ob .top) .ob

private def internNat : DagState → Nat × DagState :=
  internEntry (.ob .nat) .ob

private def internOmega : DagState → Nat × DagState :=
  internEntry (.ob .omega) .ob

private def internExp (yIdx xIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.ob (.exp yIdx xIdx)) .ob

private def internFibOb (xIdx yIdx sIdx fIdx gIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.ob (.fib xIdx yIdx sIdx fIdx gIdx)) .ob

private def internId (xIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨xIdx, xIdx, .id xIdx⟩) (.mor xIdx xIdx)

private def internBang (xIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    internEntry (.mor ⟨xIdx, topIdx, .bang xIdx⟩) (.mor xIdx topIdx)

private def internProd (xIdx yIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern (internBang xIdx) fun bangX =>
      seqIntern (internBang yIdx) fun bangY =>
        internFibOb xIdx yIdx topIdx bangX bangY

private def internComp (xIdx yIdx zIdx fIdx gIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨xIdx, zIdx, .comp xIdx yIdx zIdx fIdx gIdx⟩) (.mor xIdx zIdx)

private def internPi1 (xIdx yIdx sIdx fIdx gIdx fibObIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨fibObIdx, xIdx, .pi1 xIdx yIdx sIdx fIdx gIdx⟩) (.mor fibObIdx xIdx)

private def internPi2 (xIdx yIdx sIdx fIdx gIdx fibObIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨fibObIdx, yIdx, .pi2 xIdx yIdx sIdx fIdx gIdx⟩) (.mor fibObIdx yIdx)

private def internFibMor (xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx : Nat) :
    DagState → Nat × DagState :=
  internEntry (.mor ⟨zIdx, fibObIdx, .fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx⟩)
    (.mor zIdx fibObIdx)

private def internEval (xIdx yIdx prodExpX : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨prodExpX, yIdx, .eval xIdx yIdx⟩) (.mor prodExpX yIdx)

private def internCurry (xIdx yIdx zIdx fIdx expYXIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨zIdx, expYXIdx, .curry xIdx yIdx zIdx fIdx⟩) (.mor zIdx expYXIdx)

private def internZero : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern internNat fun natIdx =>
      internEntry (.mor ⟨topIdx, natIdx, .zero⟩) (.mor topIdx natIdx)

private def internSuc : DagState → Nat × DagState :=
  seqIntern internNat fun natIdx =>
    internEntry (.mor ⟨natIdx, natIdx, .suc⟩) (.mor natIdx natIdx)

private def internNatRec (xIdx zIdx sIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internNat fun natIdx =>
    internEntry (.mor ⟨natIdx, xIdx, .natRec xIdx zIdx sIdx⟩) (.mor natIdx xIdx)

private def internTrue : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern internOmega fun omIdx =>
      internEntry (.mor ⟨topIdx, omIdx, .true⟩) (.mor topIdx omIdx)

private def internChi (xIdx yIdx fIdx mIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internOmega fun omIdx =>
    internEntry (.mor ⟨yIdx, omIdx, .chi xIdx yIdx fIdx mIdx⟩) (.mor yIdx omIdx)

private def internOmegaMor (xIdx yIdx fIdx mIdx fibDomIdx : Nat) : DagState → Nat × DagState :=
  internEntry (.mor ⟨fibDomIdx, xIdx, .omega xIdx yIdx fIdx mIdx⟩) (.mor fibDomIdx xIdx)

private def internIm (eIdx bIdx pIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internOmega fun omIdx =>
    internEntry (.mor ⟨bIdx, omIdx, .im eIdx bIdx pIdx⟩) (.mor bIdx omIdx)

private def internImDescParam (pIdx eIdx bIdx zIdx prIdx fIdx hIdx prodImCompIdx : Nat) :
    DagState → Nat × DagState :=
  internEntry (.mor ⟨prodImCompIdx, zIdx, .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx⟩)
    (.mor prodImCompIdx zIdx)

private def internProofNode (domIdx codIdx lhsIdx rhsIdx : Nat) (rule : DagProofRule) :
    DagState → Nat × DagState :=
  internEntry (.proof ⟨domIdx, codIdx, lhsIdx, rhsIdx, rule⟩)
    (.proof domIdx codIdx lhsIdx rhsIdx)

private def internTerm (zIdx fIdx gIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    internProofNode zIdx topIdx fIdx gIdx (.term zIdx fIdx gIdx)

private def internPair (zIdx xIdx yIdx uIdx vIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern (internBang xIdx) fun bangX =>
      seqIntern (internBang yIdx) fun bangY =>
        seqIntern (internFibOb xIdx yIdx topIdx bangX bangY) fun prodXY =>
          seqIntern (internComp zIdx xIdx topIdx bangX uIdx) fun fu =>
            seqIntern (internComp zIdx yIdx topIdx bangY vIdx) fun gv =>
              seqIntern (internTerm zIdx fu gv) fun tIdx =>
                internFibMor xIdx yIdx topIdx zIdx bangX bangY uIdx vIdx tIdx prodXY

private def internImComp (eIdx bIdx pIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern internOmega fun omIdx =>
      seqIntern (internIm eIdx bIdx pIdx) fun imIdx =>
        seqIntern internTrue fun trIdx =>
          internFibOb bIdx topIdx omIdx imIdx trIdx

private def internImIntro (eIdx bIdx pIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern internOmega fun omIdx =>
      seqIntern (internIm eIdx bIdx pIdx) fun imIdx =>
        seqIntern internTrue fun trIdx =>
          seqIntern (internBang eIdx) fun bangE =>
            seqIntern (internComp eIdx bIdx omIdx imIdx pIdx) fun lhs =>
              seqIntern (internComp eIdx topIdx omIdx trIdx bangE) fun rhs =>
                internProofNode eIdx omIdx lhs rhs (.imIntro pIdx)

private def internImLift (eIdx bIdx pIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern internOmega fun omIdx =>
      seqIntern (internIm eIdx bIdx pIdx) fun imIdx =>
        seqIntern internTrue fun trIdx =>
          seqIntern (internFibOb bIdx topIdx omIdx imIdx trIdx) fun imCompIdx =>
            seqIntern (internBang eIdx) fun bangE =>
              seqIntern (internImIntro eIdx bIdx pIdx) fun qIdx =>
                internFibMor bIdx topIdx omIdx eIdx imIdx trIdx pIdx bangE qIdx imCompIdx

private def internImParamMap (pIdx eIdx bIdx prIdx : Nat) : DagState → Nat × DagState :=
  seqIntern internTop fun topIdx =>
    seqIntern (internBang pIdx) fun bangP =>
      seqIntern (internBang eIdx) fun bangE =>
        seqIntern (internFibOb pIdx eIdx topIdx bangP bangE) fun prodPE =>
          seqIntern (internImComp eIdx bIdx prIdx) fun imCompIdx =>
            seqIntern (internId pIdx) fun idP =>
              seqIntern (internPi1 pIdx eIdx topIdx bangP bangE prodPE) fun pi1Idx =>
                seqIntern (internComp prodPE pIdx pIdx idP pi1Idx) fun uComp =>
                  seqIntern (internImLift eIdx bIdx prIdx) fun imLIdx =>
                    seqIntern (internPi2 pIdx eIdx topIdx bangP bangE prodPE) fun pi2Idx =>
                      seqIntern (internComp prodPE eIdx imCompIdx imLIdx pi2Idx) fun vComp =>
                        internPair prodPE pIdx imCompIdx uComp vComp

private def internCurryApp (xIdx yIdx zIdx expYXIdx arrowIdx qIdx : Nat)
    (st : DagState) : Nat × DagState :=
  let (topIdx, st1) := internTop st
  let (bangZ, st2) := internBang zIdx st1
  let (bangX, st3) := internBang xIdx st2
  let (prodZX, st4) := internFibOb zIdx xIdx topIdx bangZ bangX st3
  let (pi1ZX, st5) := internPi1 zIdx xIdx topIdx bangZ bangX prodZX st4
  let (pi2ZX, st6) := internPi2 zIdx xIdx topIdx bangZ bangX prodZX st5
  let (arrPi1, st7) := internComp prodZX zIdx expYXIdx arrowIdx pi1ZX st6
  let (bangExp, st8) := internBang expYXIdx st7
  let (prodExpX, st9) := internFibOb expYXIdx xIdx topIdx bangExp bangX st8
  let (fibArg, st10) := internFibMor expYXIdx xIdx topIdx prodZX bangExp bangX arrPi1 pi2ZX qIdx prodExpX st9
  let (evalM, st11) := internEval xIdx yIdx prodExpX st10
  internComp prodZX prodExpX yIdx evalM fibArg st11

-- Pointer-memoized structural serializer (`acNat` returns `none`).

private theorem list_set_length {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    (xs.set i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => congrArg Nat.succ (list_set_length xs i v)

private theorem list_getElem_set_eq {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α) (_h1 : i < xs.length) (h2 : i < (xs.set i v).length),
      (xs.set i v)[i]'h2 = v
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, v, h1, h2 =>
    list_getElem_set_eq xs i v (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem list_getElem_set_ne {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v : α) (_hne : i ≠ j) (h1 : j < xs.length) (h2 : j < (xs.set i v).length),
      (xs.set i v)[j]'h2 = xs[j]'h1
  | _ :: _, 0, 0, _, hne, _, _ => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, hne, h1, h2 =>
    list_getElem_set_ne xs i j v (fun h => hne (congrArg Nat.succ h))
      (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem arrPush_size {α : Type} (a : Array α) (x : α) :
    (a.push x).size = a.size + 1 := by
  cases a with
  | mk xs =>
    change (xs.concat x).length = xs.length + 1
    exact list_concat_length xs x

private theorem arrGet?_push_self_6 {α : Type} (a : Array α) (x : α) :
    arrGet? (a.push x) a.size = some x := by
  unfold arrGet?
  cases a with
  | mk xs =>
    change (if h : xs.length < (xs.concat x).length then
      some ((xs.concat x)[xs.length]'h) else none) = some x
    have hlt : xs.length < (xs.concat x).length := by
      rw [list_concat_length]
      exact Nat.lt_succ_self xs.length
    rw [dif_pos hlt, list_getElem_concat_self xs x hlt]

private theorem arrGet?_some_lt {α : Type} {a : Array α} {i : Nat} {v : α}
    (h : arrGet? a i = some v) : i < a.size := by
  unfold arrGet? at h
  match Nat.decLt i a.size with
  | isTrue hlt => exact hlt
  | isFalse hge => rw [dif_neg hge] at h; cases h

private theorem arrGet?_lt_some {α : Type} {a : Array α} {i : Nat}
    (h : i < a.size) : ∃ v, arrGet? a i = some v := by
  unfold arrGet?
  rw [dif_pos h]
  exact ⟨a[i]'h, rfl⟩

private theorem arrSet_size {α : Type} (a : Array α) (i : Nat) (v : α) :
    (arrSet a i v).size = a.size := by
  unfold arrSet
  cases a with
  | mk xs =>
    match Nat.decLt i (Array.mk xs).size with
    | isTrue h =>
      rw [dif_pos h]
      change (xs.set i v).length = xs.length
      exact list_set_length xs i v
    | isFalse h =>
      rw [dif_neg h]

private theorem arrGet?_arrSet_eq {α : Type} (a : Array α) (i : Nat) (v : α)
    (h : i < a.size) : arrGet? (arrSet a i v) i = some v := by
  unfold arrSet arrGet?
  cases a with
  | mk xs =>
    rw [dif_pos h]
    change (if h' : i < (xs.set i v).length then some ((xs.set i v)[i]'h') else none) = some v
    have h2 : i < (xs.set i v).length := by rw [list_set_length]; exact h
    rw [dif_pos h2, list_getElem_set_eq xs i v h h2]

private theorem arrGet?_arrSet_ne {α : Type} (a : Array α) (i j : Nat) (v : α)
    (hne : i ≠ j) : arrGet? (arrSet a i v) j = arrGet? a j := by
  unfold arrSet arrGet?
  cases a with
  | mk xs =>
    match Nat.decLt i (Array.mk xs).size with
    | isFalse hi => rw [dif_neg hi]
    | isTrue hi =>
      rw [dif_pos hi]
      change (if h' : j < (xs.set i v).length then some ((xs.set i v)[j]'h') else none) =
        (if h' : j < xs.length then some (xs[j]'h') else none)
      match Nat.decLt j xs.length with
      | isFalse hj =>
        have hj2 : ¬ j < (xs.set i v).length := by rw [list_set_length]; exact hj
        rw [dif_neg hj2, dif_neg hj]
      | isTrue hj =>
        have hj2 : j < (xs.set i v).length := by rw [list_set_length]; exact hj
        rw [dif_pos hj2, dif_pos hj, list_getElem_set_ne xs i j v hne hj hj2]

private theorem mkEmpty_arrGet? {α : Type} (n i : Nat) :
    arrGet? (Array.mkEmpty (α := α) n) i = none := rfl

private theorem arrGet?_empty_none {α : Type} (i : Nat) :
    arrGet? (#[] : Array α) i = none := rfl

private theorem bucketFind_self (k target : DagEntry) (idx : Nat)
    (rest : List (DagEntry × Nat)) (h : k = target) :
    bucketFind ((k, idx) :: rest) target = some idx := by
  dsimp only [bucketFind]
  match decEq k target with
  | isTrue _ => rfl
  | isFalse hne => exact absurd h hne

private theorem bucketFind_cons_ne (k target : DagEntry) (idx : Nat)
    (rest : List (DagEntry × Nat)) (hne : k ≠ target) :
    bucketFind ((k, idx) :: rest) target = bucketFind rest target := by
  dsimp only [bucketFind]
  match decEq k target with
  | isTrue h => exact absurd h hne
  | isFalse _ => rfl

private theorem bucketFind_sound :
    ∀ (xs : List (DagEntry × Nat)) (target : DagEntry) (idx : Nat),
      bucketFind xs target = some idx → (target, idx) ∈ xs
  | [], _, _, h => by cases h
  | (k, i) :: rest, target, idx, h => by
    dsimp only [bucketFind] at h
    match hDec : decEq k target with
    | isTrue heq =>
      rw [hDec] at h
      dsimp only at h
      have hi : i = idx := Option.some.inj h
      subst heq; subst hi
      exact .head _
    | isFalse _ =>
      rw [hDec] at h
      dsimp only at h
      exact .tail _ (bucketFind_sound rest target idx h)

private theorem mkBucketsLoop_size : ∀ (n : Nat) (acc : Array (List (DagEntry × Nat))),
    (mkBucketsLoop n acc).size = acc.size + n
  | 0, _ => rfl
  | n + 1, acc => by
    dsimp only [mkBucketsLoop]
    rw [mkBucketsLoop_size n (acc.push []), arrPush_size acc []]
    exact Nat.add_right_comm acc.size 1 n

private theorem mkBuckets_size (n : Nat) : (mkBuckets n).size = n := by
  unfold mkBuckets
  rw [mkBucketsLoop_size]
  exact Nat.zero_add n

private theorem mkBucketsLoop_empty :
    ∀ (n : Nat) (acc : Array (List (DagEntry × Nat))) (b : Nat) (p : List (DagEntry × Nat)),
      (∀ b' p', arrGet? acc b' = some p' → p' = []) →
      arrGet? (mkBucketsLoop n acc) b = some p → p = []
  | 0, _, b, p, hAcc, h => hAcc b p h
  | n + 1, acc, b, p, hAcc, h => by
    dsimp only [mkBucketsLoop] at h
    apply mkBucketsLoop_empty n (acc.push []) b p _ h
    intro b' p' h'
    cases arrGet?_push_cases acc [] b' p' h' with
    | inl hEq => exact hEq
    | inr hOld => exact hAcc b' p' hOld

private theorem mkBuckets_empty (n b : Nat) (p : List (DagEntry × Nat))
    (h : arrGet? (mkBuckets n) b = some p) : p = [] := by
  unfold mkBuckets at h
  exact mkBucketsLoop_empty n (Array.mkEmpty n) b p
    (fun b' _ h0 => by rw [mkEmpty_arrGet?] at h0; cases h0) h

private structure DagStateValid (st : DagState) : Prop where
  hSize     : st.entries.size = st.metas.size
  hBktPos   : 0 < st.buckets.size
  hUnique   : ∀ i j e, arrGet? st.entries i = some e → arrGet? st.entries j = some e → i = j
  hBktSound : ∀ b p, arrGet? st.buckets b = some p → ∀ k idx, (k, idx) ∈ p → arrGet? st.entries idx = some k
  hBktComp  : ∀ i e, arrGet? st.entries i = some e →
    bucketFind ((arrGet? st.buckets (hashDagEntry e % st.buckets.size)).getD []) e = some i

private theorem emptyDagState_valid : DagStateValid emptyDagState :=
  { hSize := rfl
    hBktPos := by
      dsimp only [emptyDagState]
      rw [mkBuckets_size]
      exact Nat.zero_lt_succ 1023
    hUnique := fun _ _ _ hi => by
      dsimp only [emptyDagState] at hi
      rw [arrGet?_empty_none] at hi
      cases hi
    hBktSound := fun b p hp _ _ hmem => by
      dsimp only [emptyDagState] at hp
      rw [mkBuckets_empty 1024 b p hp] at hmem
      cases hmem
    hBktComp := fun i _ hi => by
      dsimp only [emptyDagState] at hi
      rw [arrGet?_empty_none] at hi
      cases hi }

private structure DagStateExtends (st₁ st₂ : DagState) : Prop where
  entriesExt : ∀ i e, arrGet? st₁.entries i = some e → arrGet? st₂.entries i = some e
  metasExt   : ∀ i m, arrGet? st₁.metas i = some m → arrGet? st₂.metas i = some m

local infix:50 " ⊑ᵈ " => DagStateExtends

private theorem DagStateExtends.refl (st : DagState) : st ⊑ᵈ st :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

private theorem DagStateExtends.trans {st₁ st₂ st₃ : DagState}
    (h12 : st₁ ⊑ᵈ st₂) (h23 : st₂ ⊑ᵈ st₃) : st₁ ⊑ᵈ st₃ :=
  ⟨fun i e h => h23.entriesExt i e (h12.entriesExt i e h),
   fun i m h => h23.metasExt i m (h12.metasExt i m h)⟩

private theorem getMeta_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat} {m : EntryMeta}
    (h : getMeta st₁ i = some m) : getMeta st₂ i = some m :=
  hExt.metasExt i m h

private theorem getDagEntry_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat} {e : DagEntry}
    (h : getDagEntry st₁ i = some e) : getDagEntry st₂ i = some e :=
  hExt.entriesExt i e h

private theorem getMorEndpoints_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat} {p : Nat × Nat}
    (h : getMorEndpoints st₁ i = some p) : getMorEndpoints st₂ i = some p := by
  unfold getMorEndpoints at h ⊢
  cases hm : getMeta st₁ i with
  | none => rw [hm] at h; cases h
  | some m =>
    rw [hm] at h
    rw [getMeta_mono hExt hm]
    exact h

private theorem getProofEndpoints_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat}
    {p : Nat × Nat × Nat × Nat}
    (h : getProofEndpoints st₁ i = some p) : getProofEndpoints st₂ i = some p := by
  unfold getProofEndpoints at h ⊢
  cases hm : getMeta st₁ i with
  | none => rw [hm] at h; cases h
  | some m =>
    rw [hm] at h
    rw [getMeta_mono hExt hm]
    exact h

private theorem getFibObChildren_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat}
    {p : Nat × Nat × Nat × Nat × Nat}
    (h : getFibObChildren st₁ i = some p) : getFibObChildren st₂ i = some p := by
  unfold getFibObChildren at h ⊢
  cases he : getDagEntry st₁ i with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    rw [getDagEntry_mono hExt he]
    exact h

private theorem getCompMorChildren_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat}
    {p : Nat × Nat × Nat × Nat × Nat}
    (h : getCompMorChildren st₁ i = some p) : getCompMorChildren st₂ i = some p := by
  unfold getCompMorChildren at h ⊢
  cases he : getDagEntry st₁ i with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    rw [getDagEntry_mono hExt he]
    exact h

private theorem getPi1Children_mono {st₁ st₂ : DagState} (hExt : st₁ ⊑ᵈ st₂) {i : Nat}
    {p : Nat × Nat × Nat × Nat × Nat}
    (h : getPi1Children st₁ i = some p) : getPi1Children st₂ i = some p := by
  unfold getPi1Children at h ⊢
  cases he : getDagEntry st₁ i with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    rw [getDagEntry_mono hExt he]
    exact h

private theorem if_bool_false {α : Type} (t e : α) :
    (if false = true then t else e) = e := rfl

private theorem insertIntoBucket_pos {buckets : Array (List (DagEntry × Nat))}
    (hPos : 0 < buckets.size) (e : DagEntry) (idx : Nat) :
    0 < (insertIntoBucket buckets e idx).size := by
  unfold insertIntoBucket
  have hZero : (buckets.size == 0) = false := by
    cases hS : buckets.size with
    | zero => rw [hS] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
    | succ _ => rfl
  rw [hZero, if_bool_false, arrSet_size]
  exact hPos

private theorem insertIntoBucket_sound {entries : Array DagEntry}
    {buckets : Array (List (DagEntry × Nat))}
    (hPos : 0 < buckets.size)
    (hSound : ∀ b p, arrGet? buckets b = some p → ∀ k idx, (k, idx) ∈ p → arrGet? entries idx = some k)
    {i : Nat} {e : DagEntry} (he : arrGet? entries i = some e) :
    ∀ b p, arrGet? (insertIntoBucket buckets e i) b = some p →
      ∀ k idx, (k, idx) ∈ p → arrGet? entries idx = some k := by
  unfold insertIntoBucket
  have hZero : (buckets.size == 0) = false := by
    cases hS : buckets.size with
    | zero => rw [hS] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
    | succ _ => rfl
  rw [hZero, if_bool_false]
  intro b p hb k idx hmem
  let bIdx := hashDagEntry e % buckets.size
  match Nat.decEq b bIdx with
  | isFalse hne =>
    rw [arrGet?_arrSet_ne buckets bIdx b _ (fun h => hne h.symm)] at hb
    exact hSound b p hb k idx hmem
  | isTrue hEq =>
    subst hEq
    have hLt : bIdx < buckets.size := Nat.mod_lt _ hPos
    rw [arrGet?_arrSet_eq buckets bIdx _ hLt] at hb
    have hp : (e, i) :: (arrGet? buckets bIdx).getD [] = p := Option.some.inj hb
    rw [← hp] at hmem
    cases hmem with
    | head => exact he
    | tail _ hTail =>
      cases hCur : arrGet? buckets bIdx with
      | none => rw [hCur] at hTail; cases hTail
      | some cur =>
        rw [hCur] at hTail
        exact hSound bIdx cur hCur k idx hTail

private theorem insertIntoBucket_comp_self {buckets : Array (List (DagEntry × Nat))}
    (hPos : 0 < buckets.size) (e : DagEntry) (i : Nat) :
    bucketFind ((arrGet? (insertIntoBucket buckets e i)
      (hashDagEntry e % (insertIntoBucket buckets e i).size)).getD []) e = some i := by
  have hSz : (insertIntoBucket buckets e i).size = buckets.size := by
    unfold insertIntoBucket
    have hZero : (buckets.size == 0) = false := by
      cases hS : buckets.size with
      | zero => rw [hS] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
      | succ _ => rfl
    rw [hZero, if_bool_false]
    exact arrSet_size _ _ _
  rw [hSz]
  unfold insertIntoBucket
  have hZero : (buckets.size == 0) = false := by
    cases hS : buckets.size with
    | zero => rw [hS] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
    | succ _ => rfl
  rw [hZero, if_bool_false]
  have hLt : hashDagEntry e % buckets.size < buckets.size := Nat.mod_lt _ hPos
  rw [arrGet?_arrSet_eq buckets _ _ hLt]
  exact bucketFind_self e e i _ rfl

private theorem insertIntoBucket_comp_old {buckets : Array (List (DagEntry × Nat))}
    (hPos : 0 < buckets.size) (e e' : DagEntry) (i j : Nat) (hne : e ≠ e')
    (hOld : bucketFind ((arrGet? buckets (hashDagEntry e' % buckets.size)).getD []) e' = some j) :
    bucketFind ((arrGet? (insertIntoBucket buckets e i)
      (hashDagEntry e' % (insertIntoBucket buckets e i).size)).getD []) e' = some j := by
  have hSz : (insertIntoBucket buckets e i).size = buckets.size := by
    unfold insertIntoBucket
    have hZero : (buckets.size == 0) = false := by
      cases hS : buckets.size with
      | zero => rw [hS] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
      | succ _ => rfl
    rw [hZero, if_bool_false]
    exact arrSet_size _ _ _
  rw [hSz]
  unfold insertIntoBucket
  have hZero : (buckets.size == 0) = false := by
    cases hS : buckets.size with
    | zero => rw [hS] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
    | succ _ => rfl
  rw [hZero, if_bool_false]
  let b1 := hashDagEntry e % buckets.size
  let b2 := hashDagEntry e' % buckets.size
  match Nat.decEq b1 b2 with
  | isFalse hBne =>
    rw [arrGet?_arrSet_ne buckets b1 b2 _ hBne]
    exact hOld
  | isTrue hBeq =>
    have hLt : b2 < buckets.size := Nat.mod_lt _ hPos
    change bucketFind ((arrGet? (arrSet buckets b1 ((e, i) :: (arrGet? buckets b1).getD [])) b2).getD []) e' = some j
    rw [hBeq, arrGet?_arrSet_eq buckets b2 _ hLt]
    change bucketFind ((e, i) :: (arrGet? buckets b2).getD []) e' = some j
    rw [bucketFind_cons_ne e e' i _ hne]
    exact hOld

private theorem rehashLoop_inv (entries : Array DagEntry)
    (hUnique : ∀ i j e, arrGet? entries i = some e → arrGet? entries j = some e → i = j) :
    ∀ (fuel i : Nat) (buckets : Array (List (DagEntry × Nat))),
      i + fuel = entries.size →
      0 < buckets.size →
      (∀ b p, arrGet? buckets b = some p → ∀ k idx, (k, idx) ∈ p → arrGet? entries idx = some k) →
      (∀ j e, j < i → arrGet? entries j = some e →
        bucketFind ((arrGet? buckets (hashDagEntry e % buckets.size)).getD []) e = some j) →
      0 < (rehashLoop entries buckets fuel i).size ∧
      (∀ b p, arrGet? (rehashLoop entries buckets fuel i) b = some p →
        ∀ k idx, (k, idx) ∈ p → arrGet? entries idx = some k) ∧
      (∀ j e, arrGet? entries j = some e →
        bucketFind ((arrGet? (rehashLoop entries buckets fuel i)
          (hashDagEntry e % (rehashLoop entries buckets fuel i).size)).getD []) e = some j)
  | 0, i, buckets, hSum, hPos, hSound, hComp => by
    have hEq : i = entries.size := hSum
    dsimp only [rehashLoop]
    refine ⟨hPos, hSound, fun j e hj => hComp j e (hEq ▸ arrGet?_some_lt hj) hj⟩
  | fuel + 1, i, buckets, hSum, hPos, hSound, hComp => by
    have hLt : i < entries.size := by
      rw [← hSum]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ fuel)
    have ⟨ei, hei⟩ := arrGet?_lt_some hLt
    dsimp only [rehashLoop]
    rw [hei]
    apply rehashLoop_inv entries hUnique fuel (i + 1) (insertIntoBucket buckets ei i)
    · rw [← hSum, Nat.add_right_comm i 1 fuel, Nat.add_assoc i fuel 1]
    · exact insertIntoBucket_pos hPos ei i
    · exact insertIntoBucket_sound hPos hSound hei
    · intro j ej hjLt hej
      match Nat.decEq j i with
      | isTrue hjEq =>
        subst hjEq
        have heEq : ej = ei := Option.some.inj (hej.symm.trans hei)
        subst heEq
        exact insertIntoBucket_comp_self hPos ej j
      | isFalse hjNe =>
        have hjLt' : j < i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hjLt) hjNe
        have heNe : ei ≠ ej := fun hEq => by
          subst hEq
          exact hjNe (hUnique j i ei hej hei)
        exact insertIntoBucket_comp_old hPos ei ej i j heNe (hComp j ej hjLt' hej)

private theorem bSize_pos_eq {n : Nat} (h : 0 < n) :
    (if n == 0 then 1 else n) = n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ _ => rfl

private theorem internEntry_props (e : DagEntry) (m : EntryMeta) {st : DagState}
    (hV : DagStateValid st) :
    let (idx, st') := internEntry e m st
    DagStateValid st' ∧ st ⊑ᵈ st' ∧ arrGet? st'.entries idx = some e ∧
    (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → internEntry e m st'' = (idx, st'')) := by
  dsimp only [internEntry]
  have hbSizeEq : (if st.buckets.size == 0 then 1 else st.buckets.size) = st.buckets.size :=
    bSize_pos_eq hV.hBktPos
  rw [hbSizeEq]
  let bIdx := hashDagEntry e % st.buckets.size
  let bucket := (arrGet? st.buckets bIdx).getD []
  cases hb : bucketFind bucket e with
  | some idx =>
    dsimp only
    have hbLt : bIdx < st.buckets.size := Nat.mod_lt _ hV.hBktPos
    have ⟨p, hp⟩ := arrGet?_lt_some hbLt
    have hpEq : bucket = p := by dsimp only [bucket]; rw [hp]; rfl
    rw [hpEq] at hb
    have hMem := bucketFind_sound p e idx hb
    have hEnt := hV.hBktSound bIdx p hp e idx hMem
    refine ⟨hV, DagStateExtends.refl st, hEnt, fun st'' hV'' hExt'' => ?_⟩
    have hb'' : (if st''.buckets.size == 0 then 1 else st''.buckets.size) = st''.buckets.size :=
      bSize_pos_eq hV''.hBktPos
    rw [hb'', hV''.hBktComp idx e (hExt''.entriesExt idx e hEnt)]
  | none =>
    dsimp only
    let idx := st.entries.size
    let entries' := st.entries.push e
    let metas' := st.metas.push m
    have hNotIn : ∀ j, arrGet? st.entries j ≠ some e := fun j hj => by
      have hc := hV.hBktComp j e hj
      change bucketFind bucket e = some j at hc
      rw [hb] at hc
      cases hc
    have hUnique' : ∀ i j e', arrGet? entries' i = some e' → arrGet? entries' j = some e' → i = j := by
      intro i j e' hi hj
      cases arrGet?_push_cases st.entries e i e' hi with
      | inl hiNew =>
        subst hiNew
        cases arrGet?_push_cases st.entries e' j e' hj with
        | inl _ =>
          have hiEq : i = st.entries.size := by
            have hLt := arrGet?_some_lt hi
            rw [arrPush_size] at hLt
            match Nat.decEq i st.entries.size with
            | isTrue hEq => exact hEq
            | isFalse hNe =>
              have hLt0 : i < st.entries.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hNe
              have ⟨v, hv⟩ := arrGet?_lt_some hLt0
              have hv' := arrGet?_push_of_some st.entries e' i v hv
              have hvEq : v = e' := Option.some.inj (hv'.symm.trans hi)
              subst hvEq
              exact absurd hv (hNotIn i)
          have hjEq : j = st.entries.size := by
            have hLt := arrGet?_some_lt hj
            rw [arrPush_size] at hLt
            match Nat.decEq j st.entries.size with
            | isTrue hEq => exact hEq
            | isFalse hNe =>
              have hLt0 : j < st.entries.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hNe
              have ⟨v, hv⟩ := arrGet?_lt_some hLt0
              have hv' := arrGet?_push_of_some st.entries e' j v hv
              have hvEq : v = e' := Option.some.inj (hv'.symm.trans hj)
              subst hvEq
              exact absurd hv (hNotIn j)
          exact hiEq.trans hjEq.symm
        | inr hjOld => exact absurd hjOld (hNotIn j)
      | inr hiOld =>
        cases arrGet?_push_cases st.entries e j e' hj with
        | inl hjNew => subst hjNew; exact absurd hiOld (hNotIn i)
        | inr hjOld => exact hV.hUnique i j e' hiOld hjOld
    have hSize' : entries'.size = metas'.size := by
      dsimp only [entries', metas']
      rw [arrPush_size, arrPush_size, hV.hSize]
    have hExt' : st ⊑ᵈ ⟨entries', metas', if entries'.size * 2 ≥ st.buckets.size then
        rehashLoop entries' (mkBuckets (st.buckets.size * 2)) entries'.size 0
      else
        arrSet st.buckets bIdx ((e, idx) :: bucket)⟩ :=
      ⟨fun i e' hi => arrGet?_push_of_some st.entries e i e' hi,
       fun i m' hm => arrGet?_push_of_some st.metas m i m' hm⟩
    have hSelf : arrGet? entries' idx = some e := arrGet?_push_self_6 st.entries e
    have hV' : DagStateValid ⟨entries', metas', if entries'.size * 2 ≥ st.buckets.size then
        rehashLoop entries' (mkBuckets (st.buckets.size * 2)) entries'.size 0
      else
        arrSet st.buckets bIdx ((e, idx) :: bucket)⟩ := by
      match Nat.decLe st.buckets.size (entries'.size * 2) with
      | isTrue hRe =>
        rw [if_pos hRe]
        have hNewPos : 0 < (mkBuckets (st.buckets.size * 2)).size := by
          rw [mkBuckets_size]
          exact Nat.mul_pos hV.hBktPos (Nat.zero_lt_succ 1)
        have hInv := rehashLoop_inv entries' hUnique' entries'.size 0 (mkBuckets (st.buckets.size * 2))
          (Nat.zero_add entries'.size) hNewPos
          (fun b p hp k' idx' hmem => by rw [mkBuckets_empty _ b p hp] at hmem; cases hmem)
          (fun _ _ hj => absurd hj (Nat.not_lt_zero _))
        exact
          { hSize := hSize'
            hBktPos := hInv.1
            hUnique := hUnique'
            hBktSound := hInv.2.1
            hBktComp := hInv.2.2 }
      | isFalse hNo =>
        rw [if_neg hNo]
        have hBPos : 0 < (arrSet st.buckets bIdx ((e, idx) :: bucket)).size := by
          rw [arrSet_size]
          exact hV.hBktPos
        have hBSound : ∀ b p, arrGet? (arrSet st.buckets bIdx ((e, idx) :: bucket)) b = some p →
            ∀ k idx', (k, idx') ∈ p → arrGet? entries' idx' = some k := by
          intro b p hp k idx' hmem
          match Nat.decEq b bIdx with
          | isFalse hne =>
            rw [arrGet?_arrSet_ne st.buckets bIdx b _ (fun h => hne h.symm)] at hp
            exact arrGet?_push_of_some st.entries e idx' k (hV.hBktSound b p hp k idx' hmem)
          | isTrue hEq =>
            subst hEq
            have hLt : bIdx < st.buckets.size := Nat.mod_lt _ hV.hBktPos
            rw [arrGet?_arrSet_eq st.buckets bIdx _ hLt] at hp
            have hpEq : (e, idx) :: bucket = p := Option.some.inj hp
            rw [← hpEq] at hmem
            cases hmem with
            | head => exact hSelf
            | tail _ hTail =>
              cases hCur : arrGet? st.buckets bIdx with
              | none =>
                have hTail' := hTail
                change (k, idx') ∈ (arrGet? st.buckets bIdx).getD [] at hTail'
                rw [hCur] at hTail'; cases hTail'
              | some cur =>
                have hTail' := hTail
                change (k, idx') ∈ (arrGet? st.buckets bIdx).getD [] at hTail'
                rw [hCur] at hTail'
                exact arrGet?_push_of_some st.entries e idx' k (hV.hBktSound bIdx cur hCur k idx' hTail')
        have hBComp : ∀ i' e', arrGet? entries' i' = some e' →
            bucketFind ((arrGet? (arrSet st.buckets bIdx ((e, idx) :: bucket))
              (hashDagEntry e' % (arrSet st.buckets bIdx ((e, idx) :: bucket)).size)).getD []) e' = some i' := by
          intro i' e' hi'
          rw [arrSet_size]
          cases arrGet?_push_cases st.entries e i' e' hi' with
          | inl hNew =>
            subst hNew
            have hiEq : i' = st.entries.size := by
              have hLt := arrGet?_some_lt hi'
              rw [arrPush_size] at hLt
              match Nat.decEq i' st.entries.size with
              | isTrue hEq => exact hEq
              | isFalse hNe =>
                have hLt0 : i' < st.entries.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hNe
                have ⟨v, hv⟩ := arrGet?_lt_some hLt0
                have hv' := arrGet?_push_of_some st.entries e' i' v hv
                have hvEq : v = e' := Option.some.inj (hv'.symm.trans hi')
                subst hvEq
                exact absurd hv (hNotIn i')
            subst hiEq
            have hLt : bIdx < st.buckets.size := Nat.mod_lt _ hV.hBktPos
            change bucketFind ((arrGet? (arrSet st.buckets bIdx ((e', st.entries.size) :: bucket)) bIdx).getD []) e' =
              some st.entries.size
            rw [arrGet?_arrSet_eq st.buckets bIdx _ hLt]
            exact bucketFind_self e' e' st.entries.size _ rfl
          | inr hOld =>
            have heNe : e ≠ e' := fun hEq => by subst hEq; exact absurd hOld (hNotIn i')
            let b' := hashDagEntry e' % st.buckets.size
            match Nat.decEq bIdx b' with
            | isFalse hBne =>
              rw [arrGet?_arrSet_ne st.buckets bIdx b' _ hBne]
              exact hV.hBktComp i' e' hOld
            | isTrue hBeq =>
              have hLt : b' < st.buckets.size := Nat.mod_lt _ hV.hBktPos
              change bucketFind ((arrGet? (arrSet st.buckets bIdx ((e, idx) :: bucket)) b').getD []) e' = some i'
              rw [hBeq, arrGet?_arrSet_eq st.buckets b' _ hLt]
              change bucketFind ((e, idx) :: bucket) e' = some i'
              rw [bucketFind_cons_ne e e' idx _ heNe]
              have hc := hV.hBktComp i' e' hOld
              have hBktEq : (arrGet? st.buckets b').getD [] = bucket := by
                dsimp only [bucket]; rw [hBeq]
              rw [← hBktEq]
              exact hc
        exact
          { hSize := hSize'
            hBktPos := hBPos
            hUnique := hUnique'
            hBktSound := hBSound
            hBktComp := hBComp }
    refine ⟨hV', hExt', hSelf, fun st'' hV'' hExt'' => ?_⟩
    have hb'' : (if st''.buckets.size == 0 then 1 else st''.buckets.size) = st''.buckets.size :=
      bSize_pos_eq hV''.hBktPos
    rw [hb'', hV''.hBktComp idx e (hExt''.entriesExt idx e hSelf)]

private def InternOk (fn : DagState → Nat × DagState) : Prop :=
  ∀ ⦃st : DagState⦄ {idx : Nat} {st' : DagState},
    DagStateValid st → fn st = (idx, st') →
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → fn st'' = (idx, st''))

private theorem internEntry_ok (e : DagEntry) (m : EntryMeta) : InternOk (internEntry e m) := by
  intro st idx st' hV hEq
  have hp := internEntry_props e m hV
  rw [hEq] at hp
  rcases hp with ⟨hV', hExt, _, hIdem⟩
  exact ⟨hV', hExt, hIdem⟩

private theorem internSeq_ok {f1 : DagState → Nat × DagState} {f2 : Nat → DagState → Nat × DagState}
    (h1 : InternOk f1) (h2 : ∀ a, InternOk (f2 a)) :
    InternOk (seqIntern f1 f2) := by
  intro st idx st' hV hEq
  unfold seqIntern at hEq
  cases heq1 : f1 st with
  | mk a s1 =>
    rw [heq1] at hEq
    have ⟨hV1, hExt1, hIdem1⟩ := h1 hV heq1
    have ⟨hV2, hExt2, hIdem2⟩ := h2 a hV1 hEq
    refine ⟨hV2, hExt1.trans hExt2, fun st'' hV'' hExt'' => ?_⟩
    unfold seqIntern
    rw [hIdem1 st'' hV'' (hExt2.trans hExt'')]
    exact hIdem2 st'' hV'' hExt''

private theorem internTop_ok : InternOk internTop :=
  internEntry_ok (.ob .top) .ob

private theorem internNat_ok : InternOk internNat :=
  internEntry_ok (.ob .nat) .ob

private theorem internOmega_ok : InternOk internOmega :=
  internEntry_ok (.ob .omega) .ob

private theorem internExp_ok (yIdx xIdx : Nat) : InternOk (internExp yIdx xIdx) :=
  internEntry_ok (.ob (.exp yIdx xIdx)) .ob

private theorem internFibOb_ok (xIdx yIdx sIdx fIdx gIdx : Nat) :
    InternOk (internFibOb xIdx yIdx sIdx fIdx gIdx) :=
  internEntry_ok (.ob (.fib xIdx yIdx sIdx fIdx gIdx)) .ob

private theorem internId_ok (xIdx : Nat) : InternOk (internId xIdx) :=
  internEntry_ok (.mor ⟨xIdx, xIdx, .id xIdx⟩) (.mor xIdx xIdx)

private theorem internBang_ok (xIdx : Nat) : InternOk (internBang xIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internEntry_ok (.mor ⟨xIdx, topIdx, .bang xIdx⟩) (.mor xIdx topIdx)

private theorem internProd_ok (xIdx yIdx : Nat) : InternOk (internProd xIdx yIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok (internBang_ok xIdx) fun bangX =>
      internSeq_ok (internBang_ok yIdx) fun bangY =>
        internFibOb_ok xIdx yIdx topIdx bangX bangY

private theorem internComp_ok (xIdx yIdx zIdx fIdx gIdx : Nat) :
    InternOk (internComp xIdx yIdx zIdx fIdx gIdx) :=
  internEntry_ok (.mor ⟨xIdx, zIdx, .comp xIdx yIdx zIdx fIdx gIdx⟩) (.mor xIdx zIdx)

private theorem internPi1_ok (xIdx yIdx sIdx fIdx gIdx fibObIdx : Nat) :
    InternOk (internPi1 xIdx yIdx sIdx fIdx gIdx fibObIdx) :=
  internEntry_ok (.mor ⟨fibObIdx, xIdx, .pi1 xIdx yIdx sIdx fIdx gIdx⟩) (.mor fibObIdx xIdx)

private theorem internPi2_ok (xIdx yIdx sIdx fIdx gIdx fibObIdx : Nat) :
    InternOk (internPi2 xIdx yIdx sIdx fIdx gIdx fibObIdx) :=
  internEntry_ok (.mor ⟨fibObIdx, yIdx, .pi2 xIdx yIdx sIdx fIdx gIdx⟩) (.mor fibObIdx yIdx)

private theorem internFibMor_ok (xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx : Nat) :
    InternOk (internFibMor xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx) :=
  internEntry_ok (.mor ⟨zIdx, fibObIdx, .fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx⟩)
    (.mor zIdx fibObIdx)

private theorem internEval_ok (xIdx yIdx prodExpX : Nat) : InternOk (internEval xIdx yIdx prodExpX) :=
  internEntry_ok (.mor ⟨prodExpX, yIdx, .eval xIdx yIdx⟩) (.mor prodExpX yIdx)

private theorem internCurry_ok (xIdx yIdx zIdx fIdx expYXIdx : Nat) :
    InternOk (internCurry xIdx yIdx zIdx fIdx expYXIdx) :=
  internEntry_ok (.mor ⟨zIdx, expYXIdx, .curry xIdx yIdx zIdx fIdx⟩) (.mor zIdx expYXIdx)

private theorem internZero_ok : InternOk internZero :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok internNat_ok fun natIdx =>
      internEntry_ok (.mor ⟨topIdx, natIdx, .zero⟩) (.mor topIdx natIdx)

private theorem internSuc_ok : InternOk internSuc :=
  internSeq_ok internNat_ok fun natIdx =>
    internEntry_ok (.mor ⟨natIdx, natIdx, .suc⟩) (.mor natIdx natIdx)

private theorem internNatRec_ok (xIdx zIdx sIdx : Nat) : InternOk (internNatRec xIdx zIdx sIdx) :=
  internSeq_ok internNat_ok fun natIdx =>
    internEntry_ok (.mor ⟨natIdx, xIdx, .natRec xIdx zIdx sIdx⟩) (.mor natIdx xIdx)

private theorem internTrue_ok : InternOk internTrue :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok internOmega_ok fun omIdx =>
      internEntry_ok (.mor ⟨topIdx, omIdx, .true⟩) (.mor topIdx omIdx)

private theorem internChi_ok (xIdx yIdx fIdx mIdx : Nat) : InternOk (internChi xIdx yIdx fIdx mIdx) :=
  internSeq_ok internOmega_ok fun omIdx =>
    internEntry_ok (.mor ⟨yIdx, omIdx, .chi xIdx yIdx fIdx mIdx⟩) (.mor yIdx omIdx)

private theorem internOmegaMor_ok (xIdx yIdx fIdx mIdx fibDomIdx : Nat) :
    InternOk (internOmegaMor xIdx yIdx fIdx mIdx fibDomIdx) :=
  internEntry_ok (.mor ⟨fibDomIdx, xIdx, .omega xIdx yIdx fIdx mIdx⟩) (.mor fibDomIdx xIdx)

private theorem internIm_ok (eIdx bIdx pIdx : Nat) : InternOk (internIm eIdx bIdx pIdx) :=
  internSeq_ok internOmega_ok fun omIdx =>
    internEntry_ok (.mor ⟨bIdx, omIdx, .im eIdx bIdx pIdx⟩) (.mor bIdx omIdx)

private theorem internImDescParam_ok (pIdx eIdx bIdx zIdx prIdx fIdx hIdx prodImCompIdx : Nat) :
    InternOk (internImDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx prodImCompIdx) :=
  internEntry_ok (.mor ⟨prodImCompIdx, zIdx, .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx⟩)
    (.mor prodImCompIdx zIdx)

private theorem internProofNode_ok (domIdx codIdx lhsIdx rhsIdx : Nat) (rule : DagProofRule) :
    InternOk (internProofNode domIdx codIdx lhsIdx rhsIdx rule) :=
  internEntry_ok (.proof ⟨domIdx, codIdx, lhsIdx, rhsIdx, rule⟩)
    (.proof domIdx codIdx lhsIdx rhsIdx)

private theorem internTerm_ok (zIdx fIdx gIdx : Nat) : InternOk (internTerm zIdx fIdx gIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internProofNode_ok zIdx topIdx fIdx gIdx (.term zIdx fIdx gIdx)

private theorem internImComp_ok (eIdx bIdx pIdx : Nat) : InternOk (internImComp eIdx bIdx pIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok internOmega_ok fun omIdx =>
      internSeq_ok (internIm_ok eIdx bIdx pIdx) fun imIdx =>
        internSeq_ok internTrue_ok fun trIdx =>
          internFibOb_ok bIdx topIdx omIdx imIdx trIdx

private theorem internPair_ok (zIdx xIdx yIdx uIdx vIdx : Nat) : InternOk (internPair zIdx xIdx yIdx uIdx vIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok (internBang_ok xIdx) fun bangX =>
      internSeq_ok (internBang_ok yIdx) fun bangY =>
        internSeq_ok (internFibOb_ok xIdx yIdx topIdx bangX bangY) fun prodXY =>
          internSeq_ok (internComp_ok zIdx xIdx topIdx bangX uIdx) fun fu =>
            internSeq_ok (internComp_ok zIdx yIdx topIdx bangY vIdx) fun gv =>
              internSeq_ok (internTerm_ok zIdx fu gv) fun tIdx =>
                internFibMor_ok xIdx yIdx topIdx zIdx bangX bangY uIdx vIdx tIdx prodXY

private theorem internImIntro_ok (eIdx bIdx pIdx : Nat) : InternOk (internImIntro eIdx bIdx pIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok internOmega_ok fun omIdx =>
      internSeq_ok (internIm_ok eIdx bIdx pIdx) fun imIdx =>
        internSeq_ok internTrue_ok fun trIdx =>
          internSeq_ok (internBang_ok eIdx) fun bangE =>
            internSeq_ok (internComp_ok eIdx bIdx omIdx imIdx pIdx) fun lhs =>
              internSeq_ok (internComp_ok eIdx topIdx omIdx trIdx bangE) fun rhs =>
                internProofNode_ok eIdx omIdx lhs rhs (.imIntro pIdx)

private theorem internImLift_ok (eIdx bIdx pIdx : Nat) : InternOk (internImLift eIdx bIdx pIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok internOmega_ok fun omIdx =>
      internSeq_ok (internIm_ok eIdx bIdx pIdx) fun imIdx =>
        internSeq_ok internTrue_ok fun trIdx =>
          internSeq_ok (internFibOb_ok bIdx topIdx omIdx imIdx trIdx) fun imCompIdx =>
            internSeq_ok (internBang_ok eIdx) fun bangE =>
              internSeq_ok (internImIntro_ok eIdx bIdx pIdx) fun qIdx =>
                internFibMor_ok bIdx topIdx omIdx eIdx imIdx trIdx pIdx bangE qIdx imCompIdx

private theorem internImParamMap_ok (pIdx eIdx bIdx prIdx : Nat) : InternOk (internImParamMap pIdx eIdx bIdx prIdx) :=
  internSeq_ok internTop_ok fun topIdx =>
    internSeq_ok (internBang_ok pIdx) fun bangP =>
      internSeq_ok (internBang_ok eIdx) fun bangE =>
        internSeq_ok (internFibOb_ok pIdx eIdx topIdx bangP bangE) fun prodPE =>
          internSeq_ok (internImComp_ok eIdx bIdx prIdx) fun imCompIdx =>
            internSeq_ok (internId_ok pIdx) fun idP =>
              internSeq_ok (internPi1_ok pIdx eIdx topIdx bangP bangE prodPE) fun pi1Idx =>
                internSeq_ok (internComp_ok prodPE pIdx pIdx idP pi1Idx) fun uComp =>
                  internSeq_ok (internImLift_ok eIdx bIdx prIdx) fun imLIdx =>
                    internSeq_ok (internPi2_ok pIdx eIdx topIdx bangP bangE prodPE) fun pi2Idx =>
                      internSeq_ok (internComp_ok prodPE eIdx imCompIdx imLIdx pi2Idx) fun vComp =>
                        internPair_ok prodPE pIdx imCompIdx uComp vComp

private inductive DagChild : Type where
  | ob  : RawOb → DagChild
  | mor : RawMor → DagChild
  | prf : RawProof → DagChild

private inductive DagFinish : Type where
  | exp
  | fibOb
  | id
  | bang
  | comp
  | pi1
  | pi2
  | fibMor
  | eval
  | curry
  | natRec
  | chi
  | omegaMor
  | im
  | imDescParam
  | refl
  | sym
  | trans
  | cong
  | ass
  | leftId
  | rightId
  | term
  | pi1Pi2
  | fib1
  | fib2
  | fibUnique
  | curryEval
  | curryUnique
  | recZ
  | recS
  | recUnique
  | chiComm
  | omegaFactor
  | chiUnique
  | imIntro
  | imElim
  | imElimParam
  | imDescParamBeta
  | diagElim

private def applyFinish (fin : DagFinish) (args : List Nat) (st : DagState) : Option (Nat × DagState) :=
  match fin, args with
  | .exp, [xIdx, yIdx] => some (internExp yIdx xIdx st)
  | .fibOb, [gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx with
    | some (xIdx, sIdx), some (yIdx, s2Idx) =>
      match Nat.decEq sIdx s2Idx with
      | isTrue _ => some (internFibOb xIdx yIdx sIdx fIdx gIdx st)
      | isFalse _ => none
    | _, _ => none
  | .id, [xIdx] => some (internId xIdx st)
  | .bang, [xIdx] => some (internBang xIdx st)
  | .comp, [gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx with
    | some (yIdx, zIdx), some (xIdx, y2Idx) =>
      match Nat.decEq yIdx y2Idx with
      | isTrue _ => some (internComp xIdx yIdx zIdx fIdx gIdx st)
      | isFalse _ => none
    | _, _ => none
  | .pi1, [gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx with
    | some (xIdx, sIdx), some (yIdx, s2Idx) =>
      match Nat.decEq sIdx s2Idx with
      | isTrue _ =>
        some ((seqIntern (internFibOb xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
          internPi1 xIdx yIdx sIdx fIdx gIdx fibObIdx) st)
      | isFalse _ => none
    | _, _ => none
  | .pi2, [gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx with
    | some (xIdx, sIdx), some (yIdx, s2Idx) =>
      match Nat.decEq sIdx s2Idx with
      | isTrue _ =>
        some ((seqIntern (internFibOb xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
          internPi2 xIdx yIdx sIdx fIdx gIdx fibObIdx) st)
      | isFalse _ => none
    | _, _ => none
  | .fibMor, [pIdx, vIdx, uIdx, gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx,
          getMorEndpoints st uIdx, getMorEndpoints st vIdx with
    | some (xIdx, sIdx), some (yIdx, s2Idx), some (zIdx, x2Idx), some (z2Idx, y2Idx) =>
      match Nat.decEq sIdx s2Idx, Nat.decEq xIdx x2Idx,
            Nat.decEq zIdx z2Idx, Nat.decEq yIdx y2Idx with
      | isTrue _, isTrue _, isTrue _, isTrue _ =>
        some ((seqIntern (internFibOb xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
          internFibMor xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx) st)
      | _, _, _, _ => none
    | _, _, _, _ => none
  | .eval, [yIdx, xIdx] =>
    some ((seqIntern (internExp yIdx xIdx) fun expYXIdx =>
      seqIntern (internProd expYXIdx xIdx) fun prodExpX =>
        internEval xIdx yIdx prodExpX) st)
  | .curry, [fIdx] =>
    match getMorEndpoints st fIdx with
    | some (fDomIdx, yIdx) =>
      match getFibObChildren st fDomIdx with
      | some (zIdx, xIdx, _, _, _) =>
        some ((seqIntern (internExp yIdx xIdx) fun expYXIdx =>
          internCurry xIdx yIdx zIdx fIdx expYXIdx) st)
      | none => none
    | none => none
  | .natRec, [sIdx, zIdx] =>
    match getMorEndpoints st zIdx with
    | some (_, xIdx) => some (internNatRec xIdx zIdx sIdx st)
    | none => none
  | .chi, [mIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, yIdx) => some (internChi xIdx yIdx fIdx mIdx st)
    | none => none
  | .omegaMor, [mIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, yIdx) =>
      some ((seqIntern internTop fun topIdx =>
        seqIntern internOmega fun omIdx =>
          seqIntern (internChi xIdx yIdx fIdx mIdx) fun chiIdx =>
            seqIntern internTrue fun trIdx =>
              seqIntern (internFibOb yIdx topIdx omIdx chiIdx trIdx) fun fibDomIdx =>
                internOmegaMor xIdx yIdx fIdx mIdx fibDomIdx) st)
    | none => none
  | .im, [pIdx] =>
    match getMorEndpoints st pIdx with
    | some (eIdx, bIdx) => some (internIm eIdx bIdx pIdx st)
    | none => none
  | .imDescParam, [hIdx, fIdx, prIdx] =>
    match getMorEndpoints st prIdx, getMorEndpoints st fIdx with
    | some (eIdx, bIdx), some (fDomIdx, zIdx) =>
      match getFibObChildren st fDomIdx with
      | some (pIdx, _, _, _, _) =>
        some ((seqIntern (internImComp eIdx bIdx prIdx) fun imCompIdx =>
          seqIntern (internProd pIdx imCompIdx) fun prodPIm =>
            internImDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx prodPIm) st)
      | none => none
    | _, _ => none
  | .refl, [fIdx] =>
    match getMorEndpoints st fIdx with
    | some (dIdx, cIdx) => some (internProofNode dIdx cIdx fIdx fIdx (.refl fIdx) st)
    | none => none
  | .sym, [pIdx] =>
    match getProofEndpoints st pIdx with
    | some (dIdx, cIdx, lhsIdx, rhsIdx) =>
      some (internProofNode dIdx cIdx rhsIdx lhsIdx (.sym pIdx) st)
    | none => none
  | .trans, [qIdx, pIdx] =>
    match getProofEndpoints st pIdx, getProofEndpoints st qIdx with
    | some (dIdx, cIdx, lhsIdx, _), some (_, _, _, rhsIdx) =>
      some (internProofNode dIdx cIdx lhsIdx rhsIdx (.trans pIdx qIdx) st)
    | _, _ => none
  | .cong, [qIdx, pIdx] =>
    match getProofEndpoints st pIdx, getProofEndpoints st qIdx with
    | some (midIdx, codIdx, f1Idx, f2Idx), some (domIdx, _, g1Idx, g2Idx) =>
      some ((seqIntern (internComp domIdx midIdx codIdx f1Idx g1Idx) fun lhsIdx =>
        seqIntern (internComp domIdx midIdx codIdx f2Idx g2Idx) fun rhsIdx =>
          internProofNode domIdx codIdx lhsIdx rhsIdx (.cong pIdx qIdx)) st)
    | _, _ => none
  | .ass, [hIdx, gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx, getMorEndpoints st hIdx with
    | some (zIdx, uIdx), some (yIdx, _), some (xIdx, _) =>
      some ((seqIntern (internComp yIdx zIdx uIdx fIdx gIdx) fun fgIdx =>
        seqIntern (internComp xIdx yIdx uIdx fgIdx hIdx) fun lhsIdx =>
          seqIntern (internComp xIdx yIdx zIdx gIdx hIdx) fun ghIdx =>
            seqIntern (internComp xIdx zIdx uIdx fIdx ghIdx) fun rhsIdx =>
              internProofNode xIdx uIdx lhsIdx rhsIdx (.ass fIdx gIdx hIdx)) st)
    | _, _, _ => none
  | .leftId, [fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, yIdx) =>
      some ((seqIntern (internId yIdx) fun idY =>
        seqIntern (internComp xIdx yIdx yIdx idY fIdx) fun lhsIdx =>
          internProofNode xIdx yIdx lhsIdx fIdx (.leftId fIdx)) st)
    | none => none
  | .rightId, [fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, yIdx) =>
      some ((seqIntern (internId xIdx) fun idX =>
        seqIntern (internComp xIdx xIdx yIdx fIdx idX) fun lhsIdx =>
          internProofNode xIdx yIdx lhsIdx fIdx (.rightId fIdx)) st)
    | none => none
  | .term, [gIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, _) => some (internTerm xIdx fIdx gIdx st)
    | none => none
  | .pi1Pi2, [gIdx, fIdx] =>
    match getMorEndpoints st fIdx, getMorEndpoints st gIdx with
    | some (xIdx, sIdx), some (yIdx, _) =>
      some ((seqIntern (internFibOb xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
        seqIntern (internPi1 xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi1Idx =>
          seqIntern (internPi2 xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi2Idx =>
            seqIntern (internComp fibObIdx xIdx sIdx fIdx pi1Idx) fun lhsIdx =>
              seqIntern (internComp fibObIdx yIdx sIdx gIdx pi2Idx) fun rhsIdx =>
                internProofNode fibObIdx sIdx lhsIdx rhsIdx (.pi1Pi2 fIdx gIdx)) st)
    | _, _ => none
  | .fib1, [pIdx] =>
    match getProofEndpoints st pIdx with
    | some (_, _, pLhsIdx, pRhsIdx) =>
      match getCompMorChildren st pLhsIdx, getCompMorChildren st pRhsIdx with
      | some (zIdx, xIdx, sIdx, fIdx, uIdx), some (_, yIdx, _, gIdx, vIdx) =>
        some ((seqIntern (internFibOb xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
          seqIntern (internPi1 xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi1Idx =>
            seqIntern (internFibMor xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx) fun fibMIdx =>
              seqIntern (internComp zIdx fibObIdx xIdx pi1Idx fibMIdx) fun lhsIdx =>
                internProofNode zIdx xIdx lhsIdx uIdx (.fib1 pIdx)) st)
      | _, _ => none
    | none => none
  | .fib2, [pIdx] =>
    match getProofEndpoints st pIdx with
    | some (_, _, pLhsIdx, pRhsIdx) =>
      match getCompMorChildren st pLhsIdx, getCompMorChildren st pRhsIdx with
      | some (zIdx, xIdx, sIdx, fIdx, uIdx), some (_, yIdx, _, gIdx, vIdx) =>
        some ((seqIntern (internFibOb xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
          seqIntern (internPi2 xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi2Idx =>
            seqIntern (internFibMor xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx) fun fibMIdx =>
              seqIntern (internComp zIdx fibObIdx yIdx pi2Idx fibMIdx) fun lhsIdx =>
                internProofNode zIdx yIdx lhsIdx vIdx (.fib2 pIdx)) st)
      | _, _ => none
    | none => none
  | .fibUnique, [p2Idx, p1Idx] =>
    match getProofEndpoints st p1Idx with
    | some (zIdx, xIdx, p1LhsIdx, p1RhsIdx) =>
      match getCompMorChildren st p1LhsIdx, getCompMorChildren st p1RhsIdx with
      | some (_, fibObIdx, _, pi1Idx, aIdx), some (_, fibOb2Idx, _, pi1_2Idx, bIdx) =>
        match Nat.decEq fibObIdx fibOb2Idx, Nat.decEq pi1Idx pi1_2Idx,
              getPi1Children st pi1Idx with
        | isTrue _, isTrue _, some (x2Idx, _, _, fIdx, gIdx) =>
          match Nat.decEq xIdx x2Idx with
          | isFalse _ => none
          | isTrue _ =>
            some (internProofNode zIdx fibObIdx aIdx bIdx
              (.fibUnique fIdx gIdx aIdx bIdx p1Idx p2Idx) st)
        | _, _, _ => none
      | _, _ => none
    | none => none
  | .curryEval, [qIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (fDomIdx, yIdx) =>
      match getFibObChildren st fDomIdx with
      | some (zIdx, xIdx, _, _, _) =>
        some ((seqIntern internTop fun topIdx =>
          seqIntern (internExp yIdx xIdx) fun expYXIdx =>
            seqIntern (internCurry xIdx yIdx zIdx fIdx expYXIdx) fun curryIdx =>
              seqIntern (internBang zIdx) fun bangZ =>
                seqIntern (internBang xIdx) fun bangX =>
                  seqIntern (internPi1 zIdx xIdx topIdx bangZ bangX fDomIdx) fun pi1ZX =>
                    seqIntern (internPi2 zIdx xIdx topIdx bangZ bangX fDomIdx) fun pi2ZX =>
                      seqIntern (internComp fDomIdx zIdx expYXIdx curryIdx pi1ZX) fun arrPi1 =>
                        seqIntern (internBang expYXIdx) fun bangExp =>
                          seqIntern (internFibOb expYXIdx xIdx topIdx bangExp bangX) fun prodExpX =>
                            seqIntern (internFibMor expYXIdx xIdx topIdx fDomIdx bangExp bangX arrPi1 pi2ZX qIdx prodExpX) fun fibArg =>
                              seqIntern (internEval xIdx yIdx prodExpX) fun evalM =>
                                seqIntern (internComp fDomIdx prodExpX yIdx evalM fibArg) fun lhsIdx =>
                                  internProofNode fDomIdx yIdx lhsIdx fIdx (.curryEval xIdx yIdx zIdx fIdx qIdx)) st)
      | none => none
    | none => none
  | .curryUnique, [pIdx, qIdx, gIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (fDomIdx, yIdx) =>
      match getFibObChildren st fDomIdx with
      | some (zIdx, xIdx, _, _, _) =>
        some ((seqIntern (internExp yIdx xIdx) fun expYXIdx =>
          seqIntern (internCurry xIdx yIdx zIdx fIdx expYXIdx) fun curryIdx =>
            internProofNode zIdx expYXIdx gIdx curryIdx
              (.curryUnique xIdx yIdx zIdx fIdx gIdx qIdx pIdx)) st)
      | none => none
    | none => none
  | .recZ, [sIdx, zIdx] =>
    match getMorEndpoints st zIdx with
    | some (_, xIdx) =>
      some ((seqIntern internTop fun topIdx =>
        seqIntern internNat fun natIdx =>
          seqIntern (internNatRec xIdx zIdx sIdx) fun nrIdx =>
            seqIntern internZero fun zeroIdx =>
              seqIntern (internComp topIdx natIdx xIdx nrIdx zeroIdx) fun lhsIdx =>
                internProofNode topIdx xIdx lhsIdx zIdx (.recZ xIdx zIdx sIdx)) st)
    | none => none
  | .recS, [sIdx, zIdx] =>
    match getMorEndpoints st zIdx with
    | some (_, xIdx) =>
      some ((seqIntern internNat fun natIdx =>
        seqIntern (internNatRec xIdx zIdx sIdx) fun nrIdx =>
          seqIntern internSuc fun sucIdx =>
            seqIntern (internComp natIdx natIdx xIdx nrIdx sucIdx) fun lhsIdx =>
              seqIntern (internComp natIdx xIdx xIdx sIdx nrIdx) fun rhsIdx =>
                internProofNode natIdx xIdx lhsIdx rhsIdx (.recS xIdx zIdx sIdx)) st)
    | none => none
  | .recUnique, [psIdx, pzIdx, fIdx, sIdx, zIdx] =>
    match getMorEndpoints st zIdx with
    | some (_, xIdx) =>
      some ((seqIntern internNat fun natIdx =>
        seqIntern (internNatRec xIdx zIdx sIdx) fun nrIdx =>
          internProofNode natIdx xIdx fIdx nrIdx
            (.recUnique xIdx zIdx sIdx fIdx pzIdx psIdx)) st)
    | none => none
  | .chiComm, [mIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, yIdx) =>
      some ((seqIntern internTop fun topIdx =>
        seqIntern internOmega fun omIdx =>
          seqIntern (internChi xIdx yIdx fIdx mIdx) fun chiIdx =>
            seqIntern internTrue fun trIdx =>
              seqIntern (internBang xIdx) fun bangX =>
                seqIntern (internComp xIdx yIdx omIdx chiIdx fIdx) fun lhsIdx =>
                  seqIntern (internComp xIdx topIdx omIdx trIdx bangX) fun rhsIdx =>
                    internProofNode xIdx omIdx lhsIdx rhsIdx (.chiComm fIdx mIdx)) st)
    | none => none
  | .omegaFactor, [mIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (xIdx, yIdx) =>
      some ((seqIntern internTop fun topIdx =>
        seqIntern internOmega fun omIdx =>
          seqIntern (internChi xIdx yIdx fIdx mIdx) fun chiIdx =>
            seqIntern internTrue fun trIdx =>
              seqIntern (internFibOb yIdx topIdx omIdx chiIdx trIdx) fun fibDom =>
                seqIntern (internOmegaMor xIdx yIdx fIdx mIdx fibDom) fun omM =>
                  seqIntern (internPi1 yIdx topIdx omIdx chiIdx trIdx fibDom) fun pi1Idx =>
                    seqIntern (internComp fibDom xIdx yIdx fIdx omM) fun lhsIdx =>
                      internProofNode fibDom yIdx lhsIdx pi1Idx (.omegaFactor fIdx mIdx)) st)
    | none => none
  | .chiUnique, [p2Idx, p1Idx, vIdx, uIdx, gIdx, fIdx] =>
    match getMorEndpoints st fIdx with
    | some (yIdx, _) =>
      some ((seqIntern internOmega fun omIdx =>
        internProofNode yIdx omIdx fIdx gIdx
          (.chiUnique yIdx fIdx gIdx uIdx vIdx p1Idx p2Idx)) st)
    | none => none
  | .imIntro, [pIdx] =>
    match getMorEndpoints st pIdx with
    | some (eIdx, bIdx) => some (internImIntro eIdx bIdx pIdx st)
    | none => none
  | .imElim, [hIdx, psiIdx, pIdx] =>
    match getMorEndpoints st pIdx with
    | some (eIdx, bIdx) =>
      some ((seqIntern internTop fun topIdx =>
        seqIntern internOmega fun omIdx =>
          seqIntern internTrue fun trIdx =>
            seqIntern (internIm eIdx bIdx pIdx) fun imIdx =>
              seqIntern (internFibOb bIdx topIdx omIdx imIdx trIdx) fun fibDom =>
                seqIntern (internPi1 bIdx topIdx omIdx imIdx trIdx fibDom) fun pi1Idx =>
                  seqIntern (internBang fibDom) fun bangD =>
                    seqIntern (internComp fibDom bIdx omIdx psiIdx pi1Idx) fun lhsIdx =>
                      seqIntern (internComp fibDom topIdx omIdx trIdx bangD) fun rhsIdx =>
                        internProofNode fibDom omIdx lhsIdx rhsIdx (.imElim pIdx psiIdx hIdx)) st)
    | none => none
  | .imElimParam, [hIdx, rhoIdx, pIdxM] =>
    match getMorEndpoints st pIdxM, getMorEndpoints st rhoIdx with
    | some (_eIdx, _bIdx), some (prodDom, _) =>
      match getFibObChildren st prodDom with
      | some (pIdx, _, _, _, _) =>
        some ((seqIntern internTop fun topIdx =>
          seqIntern internOmega fun omIdx =>
            seqIntern internTrue fun trIdx =>
              seqIntern (internBang prodDom) fun bangD =>
                seqIntern (internComp prodDom topIdx omIdx trIdx bangD) fun rhsIdx =>
                  internProofNode prodDom omIdx rhoIdx rhsIdx (.imElimParam pIdx pIdxM rhoIdx hIdx)) st)
      | none => none
    | _, _ => none
  | .imDescParamBeta, [hRespIdx, fIdx, prIdx] =>
    match getMorEndpoints st prIdx, getMorEndpoints st fIdx with
    | some (eIdx, bIdx), some (fDomIdx, zIdx) =>
      match getFibObChildren st fDomIdx with
      | some (pIdx, _, _, _, _) =>
        some ((seqIntern (internImComp eIdx bIdx prIdx) fun imCompIdx =>
          seqIntern (internProd pIdx imCompIdx) fun prodPIm =>
            seqIntern (internImDescParam pIdx eIdx bIdx zIdx prIdx fIdx hRespIdx prodPIm) fun descIdx =>
              seqIntern (internImParamMap pIdx eIdx bIdx prIdx) fun pmIdx =>
                seqIntern (internComp fDomIdx prodPIm zIdx descIdx pmIdx) fun lhsIdx =>
                  internProofNode fDomIdx zIdx lhsIdx fIdx
                    (.imDescParamBeta pIdx zIdx prIdx fIdx hRespIdx)) st)
      | none => none
    | _, _ => none
  | .diagElim, [hIdx, mIdx, uIdx, tIdx] =>
    match getMorEndpoints st tIdx with
    | some (gIdx, xIdx) =>
      some (internProofNode gIdx xIdx tIdx uIdx (.diagElim gIdx xIdx mIdx tIdx uIdx hIdx) st)
    | none => none
  | _, _ => none

private theorem finishSome {st st' : DagState} {idx : Nat} {fn : DagState → Nat × DagState}
    (hV : DagStateValid st) (hEq : fn st = (idx, st')) (hFn : InternOk fn) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → some (fn st'') = some (idx, st'')) := by
  have ⟨hV', hExt, hIdem⟩ := hFn hV hEq
  exact ⟨hV', hExt, fun st'' hV'' hExt'' => congrArg some (hIdem st'' hV'' hExt'')⟩

private theorem applyFinish_props {fin : DagFinish} {args : List Nat} {st st' : DagState} {idx : Nat}
    (hV : DagStateValid st) (hRes : applyFinish fin args st = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → applyFinish fin args st'' = some (idx, st'')) := by
  cases fin with
  | exp =>
    match args with
    | [xIdx, yIdx] =>
      dsimp only [applyFinish] at hRes
      exact finishSome hV (Option.some.inj hRes) (internExp_ok yIdx xIdx)
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | fibOb =>
    match args with
    | [gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          rcases pf with ⟨xIdx, sIdx⟩; rcases pg with ⟨yIdx, s2Idx⟩
          rw [hf, hg] at hRes; dsimp only at hRes
          cases hDec : Nat.decEq sIdx s2Idx with
          | isFalse _ => rw [hDec] at hRes; cases hRes
          | isTrue hEq =>
            rw [hDec] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internFibOb_ok xIdx yIdx sIdx fIdx gIdx)
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hf, getMorEndpoints_mono (hExt.trans hExt'') hg]
            dsimp only
            rw [hDec]
            exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | id =>
    match args with
    | [xIdx] =>
      dsimp only [applyFinish] at hRes
      exact finishSome hV (Option.some.inj hRes) (internId_ok xIdx)
    | [] | _ :: _ :: _ => cases hRes
  | bang =>
    match args with
    | [xIdx] =>
      dsimp only [applyFinish] at hRes
      exact finishSome hV (Option.some.inj hRes) (internBang_ok xIdx)
    | [] | _ :: _ :: _ => cases hRes
  | comp =>
    match args with
    | [gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          rcases pf with ⟨yIdx, zIdx⟩; rcases pg with ⟨xIdx, y2Idx⟩
          rw [hf, hg] at hRes; dsimp only at hRes
          cases hDec : Nat.decEq yIdx y2Idx with
          | isFalse _ => rw [hDec] at hRes; cases hRes
          | isTrue hEq =>
            rw [hDec] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internComp_ok xIdx yIdx zIdx fIdx gIdx)
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hf, getMorEndpoints_mono (hExt.trans hExt'') hg]
            dsimp only; rw [hDec]; exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | pi1 =>
    match args with
    | [gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          rcases pf with ⟨xIdx, sIdx⟩; rcases pg with ⟨yIdx, s2Idx⟩
          rw [hf, hg] at hRes; dsimp only at hRes
          cases hDec : Nat.decEq sIdx s2Idx with
          | isFalse _ => rw [hDec] at hRes; cases hRes
          | isTrue hEq =>
            rw [hDec] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internFibOb_ok xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
                internPi1_ok xIdx yIdx sIdx fIdx gIdx fibObIdx)
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hf, getMorEndpoints_mono (hExt.trans hExt'') hg]
            dsimp only; rw [hDec]; exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | pi2 =>
    match args with
    | [gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          rcases pf with ⟨xIdx, sIdx⟩; rcases pg with ⟨yIdx, s2Idx⟩
          rw [hf, hg] at hRes; dsimp only at hRes
          cases hDec : Nat.decEq sIdx s2Idx with
          | isFalse _ => rw [hDec] at hRes; cases hRes
          | isTrue hEq =>
            rw [hDec] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internFibOb_ok xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
                internPi2_ok xIdx yIdx sIdx fIdx gIdx fibObIdx)
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hf, getMorEndpoints_mono (hExt.trans hExt'') hg]
            dsimp only; rw [hDec]; exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | fibMor =>
    match args with
    | [pIdx, vIdx, uIdx, gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          cases hu : getMorEndpoints st uIdx with
          | none => rw [hf, hg, hu] at hRes; cases hRes
          | some pu =>
            cases hv : getMorEndpoints st vIdx with
            | none => rw [hf, hg, hu, hv] at hRes; cases hRes
            | some pv =>
              rcases pf with ⟨xIdx, sIdx⟩; rcases pg with ⟨yIdx, s2Idx⟩
              rcases pu with ⟨zIdx, x2Idx⟩; rcases pv with ⟨z2Idx, y2Idx⟩
              rw [hf, hg, hu, hv] at hRes; dsimp only at hRes
              cases hs : Nat.decEq sIdx s2Idx with
              | isFalse _ => rw [hs] at hRes; cases hRes
              | isTrue _ =>
                cases hx : Nat.decEq xIdx x2Idx with
                | isFalse _ => rw [hs, hx] at hRes; cases hRes
                | isTrue _ =>
                  cases hz : Nat.decEq zIdx z2Idx with
                  | isFalse _ => rw [hs, hx, hz] at hRes; cases hRes
                  | isTrue _ =>
                    cases hy : Nat.decEq yIdx y2Idx with
                    | isFalse _ => rw [hs, hx, hz, hy] at hRes; cases hRes
                    | isTrue _ =>
                      rw [hs, hx, hz, hy] at hRes; dsimp only at hRes
                      have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
                        (internSeq_ok (internFibOb_ok xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
                          internFibMor_ok xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx)
                      refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
                      dsimp only [applyFinish]
                      rw [getMorEndpoints_mono (hExt.trans hExt'') hf,
                        getMorEndpoints_mono (hExt.trans hExt'') hg,
                        getMorEndpoints_mono (hExt.trans hExt'') hu,
                        getMorEndpoints_mono (hExt.trans hExt'') hv]
                      dsimp only; rw [hs, hx, hz, hy]; exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hRes
  | eval =>
    match args with
    | [yIdx, xIdx] =>
      dsimp only [applyFinish] at hRes
      exact finishSome hV (Option.some.inj hRes)
        (internSeq_ok (internExp_ok yIdx xIdx) fun expYXIdx =>
          internSeq_ok (internProd_ok expYXIdx xIdx) fun prodExpX =>
            internEval_ok xIdx yIdx prodExpX)
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | curry =>
    match args with
    | [fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨fDomIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        cases hc : getFibObChildren st fDomIdx with
        | none => rw [hc] at hRes; cases hRes
        | some pc =>
          rcases pc with ⟨zIdx, xIdx, u1, u2, u3⟩
          rw [hc] at hRes; dsimp only at hRes
          have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
            (internSeq_ok (internExp_ok yIdx xIdx) fun expYXIdx =>
              internCurry_ok xIdx yIdx zIdx fIdx expYXIdx)
          refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
          dsimp only [applyFinish]
          rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
          dsimp only
          rw [getFibObChildren_mono (hExt.trans hExt'') hc]
          exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | natRec =>
    match args with
    | [sIdx, zIdx] =>
      dsimp only [applyFinish] at hRes
      cases hz : getMorEndpoints st zIdx with
      | none => rw [hz] at hRes; cases hRes
      | some pz =>
        rcases pz with ⟨u1, xIdx⟩
        rw [hz] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internNatRec_ok xIdx zIdx sIdx)
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hz]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | chi =>
    match args with
    | [mIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internChi_ok xIdx yIdx fIdx mIdx)
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | omegaMor =>
    match args with
    | [mIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internTop_ok fun topIdx =>
            internSeq_ok internOmega_ok fun omIdx =>
              internSeq_ok (internChi_ok xIdx yIdx fIdx mIdx) fun chiIdx =>
                internSeq_ok internTrue_ok fun trIdx =>
                  internSeq_ok (internFibOb_ok yIdx topIdx omIdx chiIdx trIdx) fun fibDomIdx =>
                    internOmegaMor_ok xIdx yIdx fIdx mIdx fibDomIdx)
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | im =>
    match args with
    | [pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getMorEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        rcases pp with ⟨eIdx, bIdx⟩
        rw [hp] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internIm_ok eIdx bIdx pIdx)
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hp]
        exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | imDescParam =>
    match args with
    | [hIdx, fIdx, prIdx] =>
      dsimp only [applyFinish] at hRes
      cases hpr : getMorEndpoints st prIdx with
      | none => rw [hpr] at hRes; cases hRes
      | some ppr =>
        cases hf : getMorEndpoints st fIdx with
        | none => rw [hpr, hf] at hRes; cases hRes
        | some pf =>
          rcases ppr with ⟨eIdx, bIdx⟩; rcases pf with ⟨fDomIdx, zIdx⟩
          rw [hpr, hf] at hRes; dsimp only at hRes
          cases hc : getFibObChildren st fDomIdx with
          | none => rw [hc] at hRes; cases hRes
          | some pc =>
            rcases pc with ⟨pIdx, u1, u2, u3, u4⟩
            rw [hc] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internImComp_ok eIdx bIdx prIdx) fun imCompIdx =>
                internSeq_ok (internProd_ok pIdx imCompIdx) fun prodPIm =>
                  internImDescParam_ok pIdx eIdx bIdx zIdx prIdx fIdx hIdx prodPIm)
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hpr, getMorEndpoints_mono (hExt.trans hExt'') hf]
            dsimp only
            rw [getFibObChildren_mono (hExt.trans hExt'') hc]
            exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hRes
  | refl =>
    match args with
    | [fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨dIdx, cIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internProofNode_ok dIdx cIdx fIdx fIdx (.refl fIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | sym =>
    match args with
    | [pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getProofEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        rcases pp with ⟨dIdx, cIdx, lhsIdx, rhsIdx⟩
        rw [hp] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internProofNode_ok dIdx cIdx rhsIdx lhsIdx (.sym pIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getProofEndpoints_mono (hExt.trans hExt'') hp]
        exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | trans =>
    match args with
    | [qIdx, pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getProofEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        cases hq : getProofEndpoints st qIdx with
        | none => rw [hp, hq] at hRes; cases hRes
        | some pq =>
          rcases pp with ⟨dIdx, cIdx, lhsIdx, u1⟩; rcases pq with ⟨u2, u3, u4, rhsIdx⟩
          rw [hp, hq] at hRes; dsimp only at hRes
          have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
            (internProofNode_ok dIdx cIdx lhsIdx rhsIdx (.trans pIdx qIdx))
          refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
          dsimp only [applyFinish]
          rw [getProofEndpoints_mono (hExt.trans hExt'') hp, getProofEndpoints_mono (hExt.trans hExt'') hq]
          exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | cong =>
    match args with
    | [qIdx, pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getProofEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        cases hq : getProofEndpoints st qIdx with
        | none => rw [hp, hq] at hRes; cases hRes
        | some pq =>
          rcases pp with ⟨midIdx, codIdx, f1Idx, f2Idx⟩
          rcases pq with ⟨domIdx, u1, g1Idx, g2Idx⟩
          rw [hp, hq] at hRes; dsimp only at hRes
          have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
            (internSeq_ok (internComp_ok domIdx midIdx codIdx f1Idx g1Idx) fun lhsIdx =>
              internSeq_ok (internComp_ok domIdx midIdx codIdx f2Idx g2Idx) fun rhsIdx =>
                internProofNode_ok domIdx codIdx lhsIdx rhsIdx (.cong pIdx qIdx))
          refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
          dsimp only [applyFinish]
          rw [getProofEndpoints_mono (hExt.trans hExt'') hp, getProofEndpoints_mono (hExt.trans hExt'') hq]
          exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | ass =>
    match args with
    | [hIdx, gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          cases hh : getMorEndpoints st hIdx with
          | none => rw [hf, hg, hh] at hRes; cases hRes
          | some ph =>
            rcases pf with ⟨zIdx, uIdx⟩; rcases pg with ⟨yIdx, u1⟩; rcases ph with ⟨xIdx, u2⟩
            rw [hf, hg, hh] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internComp_ok yIdx zIdx uIdx fIdx gIdx) fun fgIdx =>
                internSeq_ok (internComp_ok xIdx yIdx uIdx fgIdx hIdx) fun lhsIdx =>
                  internSeq_ok (internComp_ok xIdx yIdx zIdx gIdx hIdx) fun ghIdx =>
                    internSeq_ok (internComp_ok xIdx zIdx uIdx fIdx ghIdx) fun rhsIdx =>
                      internProofNode_ok xIdx uIdx lhsIdx rhsIdx (.ass fIdx gIdx hIdx))
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hf,
              getMorEndpoints_mono (hExt.trans hExt'') hg,
              getMorEndpoints_mono (hExt.trans hExt'') hh]
            exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hRes
  | leftId =>
    match args with
    | [fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok (internId_ok yIdx) fun idY =>
            internSeq_ok (internComp_ok xIdx yIdx yIdx idY fIdx) fun lhsIdx =>
              internProofNode_ok xIdx yIdx lhsIdx fIdx (.leftId fIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | rightId =>
    match args with
    | [fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok (internId_ok xIdx) fun idX =>
            internSeq_ok (internComp_ok xIdx xIdx yIdx fIdx idX) fun lhsIdx =>
              internProofNode_ok xIdx yIdx lhsIdx fIdx (.rightId fIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | term =>
    match args with
    | [gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, u1⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internTerm_ok xIdx fIdx gIdx)
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | pi1Pi2 =>
    match args with
    | [gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        cases hg : getMorEndpoints st gIdx with
        | none => rw [hf, hg] at hRes; cases hRes
        | some pg =>
          rcases pf with ⟨xIdx, sIdx⟩; rcases pg with ⟨yIdx, u1⟩
          rw [hf, hg] at hRes; dsimp only at hRes
          have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
            (internSeq_ok (internFibOb_ok xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
              internSeq_ok (internPi1_ok xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi1Idx =>
                internSeq_ok (internPi2_ok xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi2Idx =>
                  internSeq_ok (internComp_ok fibObIdx xIdx sIdx fIdx pi1Idx) fun lhsIdx =>
                    internSeq_ok (internComp_ok fibObIdx yIdx sIdx gIdx pi2Idx) fun rhsIdx =>
                      internProofNode_ok fibObIdx sIdx lhsIdx rhsIdx (.pi1Pi2 fIdx gIdx))
          refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
          dsimp only [applyFinish]
          rw [getMorEndpoints_mono (hExt.trans hExt'') hf, getMorEndpoints_mono (hExt.trans hExt'') hg]
          exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | fib1 =>
    match args with
    | [pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getProofEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        rcases pp with ⟨u1, u2, pLhsIdx, pRhsIdx⟩
        rw [hp] at hRes; dsimp only at hRes
        cases hl : getCompMorChildren st pLhsIdx with
        | none => rw [hl] at hRes; cases hRes
        | some pl =>
          cases hrm : getCompMorChildren st pRhsIdx with
          | none => rw [hl, hrm] at hRes; cases hRes
          | some pr =>
            rcases pl with ⟨zIdx, xIdx, sIdx, fIdx, uIdx⟩
            rcases pr with ⟨u3, yIdx, u4, gIdx, vIdx⟩
            rw [hl, hrm] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internFibOb_ok xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
                internSeq_ok (internPi1_ok xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi1Idx =>
                  internSeq_ok (internFibMor_ok xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx) fun fibMIdx =>
                    internSeq_ok (internComp_ok zIdx fibObIdx xIdx pi1Idx fibMIdx) fun lhsIdx =>
                      internProofNode_ok zIdx xIdx lhsIdx uIdx (.fib1 pIdx))
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getProofEndpoints_mono (hExt.trans hExt'') hp]
            dsimp only
            rw [getCompMorChildren_mono (hExt.trans hExt'') hl,
              getCompMorChildren_mono (hExt.trans hExt'') hrm]
            exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | fib2 =>
    match args with
    | [pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getProofEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        rcases pp with ⟨u1, u2, pLhsIdx, pRhsIdx⟩
        rw [hp] at hRes; dsimp only at hRes
        cases hl : getCompMorChildren st pLhsIdx with
        | none => rw [hl] at hRes; cases hRes
        | some pl =>
          cases hrm : getCompMorChildren st pRhsIdx with
          | none => rw [hl, hrm] at hRes; cases hRes
          | some pr =>
            rcases pl with ⟨zIdx, xIdx, sIdx, fIdx, uIdx⟩
            rcases pr with ⟨u3, yIdx, u4, gIdx, vIdx⟩
            rw [hl, hrm] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internFibOb_ok xIdx yIdx sIdx fIdx gIdx) fun fibObIdx =>
                internSeq_ok (internPi2_ok xIdx yIdx sIdx fIdx gIdx fibObIdx) fun pi2Idx =>
                  internSeq_ok (internFibMor_ok xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx fibObIdx) fun fibMIdx =>
                    internSeq_ok (internComp_ok zIdx fibObIdx yIdx pi2Idx fibMIdx) fun lhsIdx =>
                      internProofNode_ok zIdx yIdx lhsIdx vIdx (.fib2 pIdx))
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getProofEndpoints_mono (hExt.trans hExt'') hp]
            dsimp only
            rw [getCompMorChildren_mono (hExt.trans hExt'') hl,
              getCompMorChildren_mono (hExt.trans hExt'') hrm]
            exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | fibUnique =>
    match args with
    | [p2Idx, p1Idx] =>
      dsimp only [applyFinish] at hRes
      cases hp1 : getProofEndpoints st p1Idx with
      | none => rw [hp1] at hRes; cases hRes
      | some pp1 =>
        rcases pp1 with ⟨zIdx, xIdx, p1LhsIdx, p1RhsIdx⟩
        rw [hp1] at hRes; dsimp only at hRes
        cases hl : getCompMorChildren st p1LhsIdx with
        | none => rw [hl] at hRes; cases hRes
        | some pl =>
          cases hrm : getCompMorChildren st p1RhsIdx with
          | none => rw [hl, hrm] at hRes; cases hRes
          | some pr =>
            rcases pl with ⟨u1, fibObIdx, u2, pi1Idx, aIdx⟩
            rcases pr with ⟨u3, fibOb2Idx, u4, pi1_2Idx, bIdx⟩
            rw [hl, hrm] at hRes; dsimp only at hRes
            cases hFib : Nat.decEq fibObIdx fibOb2Idx with
            | isFalse _ => rw [hFib] at hRes; cases hRes
            | isTrue _ =>
              cases hPi : Nat.decEq pi1Idx pi1_2Idx with
              | isFalse _ => rw [hFib, hPi] at hRes; cases hRes
              | isTrue _ =>
                cases hP1c : getPi1Children st pi1Idx with
                | none => rw [hFib, hPi, hP1c] at hRes; cases hRes
                | some pp1c =>
                  rcases pp1c with ⟨x2Idx, u5, u6, fIdx, gIdx⟩
                  rw [hFib, hPi, hP1c] at hRes; dsimp only at hRes
                  cases hX : Nat.decEq xIdx x2Idx with
                  | isFalse _ => rw [hX] at hRes; cases hRes
                  | isTrue _ =>
                    rw [hX] at hRes; dsimp only at hRes
                    have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
                      (internProofNode_ok zIdx fibObIdx aIdx bIdx
                        (.fibUnique fIdx gIdx aIdx bIdx p1Idx p2Idx))
                    refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
                    dsimp only [applyFinish]
                    rw [getProofEndpoints_mono (hExt.trans hExt'') hp1]
                    dsimp only
                    rw [getCompMorChildren_mono (hExt.trans hExt'') hl,
                      getCompMorChildren_mono (hExt.trans hExt'') hrm]
                    dsimp only
                    rw [hFib, hPi, getPi1Children_mono (hExt.trans hExt'') hP1c]
                    dsimp only
                    rw [hX]
                    exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | curryEval =>
    match args with
    | [qIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨fDomIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        cases hc : getFibObChildren st fDomIdx with
        | none => rw [hc] at hRes; cases hRes
        | some pc =>
          rcases pc with ⟨zIdx, xIdx, u1, u2, u3⟩
          rw [hc] at hRes; dsimp only at hRes
          have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
            (internSeq_ok internTop_ok fun topIdx =>
              internSeq_ok (internExp_ok yIdx xIdx) fun expYXIdx =>
                internSeq_ok (internCurry_ok xIdx yIdx zIdx fIdx expYXIdx) fun curryIdx =>
                  internSeq_ok (internBang_ok zIdx) fun bangZ =>
                    internSeq_ok (internBang_ok xIdx) fun bangX =>
                      internSeq_ok (internPi1_ok zIdx xIdx topIdx bangZ bangX fDomIdx) fun pi1ZX =>
                        internSeq_ok (internPi2_ok zIdx xIdx topIdx bangZ bangX fDomIdx) fun pi2ZX =>
                          internSeq_ok (internComp_ok fDomIdx zIdx expYXIdx curryIdx pi1ZX) fun arrPi1 =>
                            internSeq_ok (internBang_ok expYXIdx) fun bangExp =>
                              internSeq_ok (internFibOb_ok expYXIdx xIdx topIdx bangExp bangX) fun prodExpX =>
                                internSeq_ok (internFibMor_ok expYXIdx xIdx topIdx fDomIdx bangExp bangX arrPi1 pi2ZX qIdx prodExpX) fun fibArg =>
                                  internSeq_ok (internEval_ok xIdx yIdx prodExpX) fun evalM =>
                                    internSeq_ok (internComp_ok fDomIdx prodExpX yIdx evalM fibArg) fun lhsIdx =>
                                      internProofNode_ok fDomIdx yIdx lhsIdx fIdx (.curryEval xIdx yIdx zIdx fIdx qIdx))
          refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
          dsimp only [applyFinish]
          rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
          dsimp only
          rw [getFibObChildren_mono (hExt.trans hExt'') hc]
          exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | curryUnique =>
    match args with
    | [pIdx, qIdx, gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨fDomIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        cases hc : getFibObChildren st fDomIdx with
        | none => rw [hc] at hRes; cases hRes
        | some pc =>
          rcases pc with ⟨zIdx, xIdx, u1, u2, u3⟩
          rw [hc] at hRes; dsimp only at hRes
          have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
            (internSeq_ok (internExp_ok yIdx xIdx) fun expYXIdx =>
              internSeq_ok (internCurry_ok xIdx yIdx zIdx fIdx expYXIdx) fun curryIdx =>
                internProofNode_ok zIdx expYXIdx gIdx curryIdx
                  (.curryUnique xIdx yIdx zIdx fIdx gIdx qIdx pIdx))
          refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
          dsimp only [applyFinish]
          rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
          dsimp only
          rw [getFibObChildren_mono (hExt.trans hExt'') hc]
          exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hRes
  | recZ =>
    match args with
    | [sIdx, zIdx] =>
      dsimp only [applyFinish] at hRes
      cases hz : getMorEndpoints st zIdx with
      | none => rw [hz] at hRes; cases hRes
      | some pz =>
        rcases pz with ⟨u1, xIdx⟩
        rw [hz] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internTop_ok fun topIdx =>
            internSeq_ok internNat_ok fun natIdx =>
              internSeq_ok (internNatRec_ok xIdx zIdx sIdx) fun nrIdx =>
                internSeq_ok internZero_ok fun zeroIdx =>
                  internSeq_ok (internComp_ok topIdx natIdx xIdx nrIdx zeroIdx) fun lhsIdx =>
                    internProofNode_ok topIdx xIdx lhsIdx zIdx (.recZ xIdx zIdx sIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hz]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | recS =>
    match args with
    | [sIdx, zIdx] =>
      dsimp only [applyFinish] at hRes
      cases hz : getMorEndpoints st zIdx with
      | none => rw [hz] at hRes; cases hRes
      | some pz =>
        rcases pz with ⟨u1, xIdx⟩
        rw [hz] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internNat_ok fun natIdx =>
            internSeq_ok (internNatRec_ok xIdx zIdx sIdx) fun nrIdx =>
              internSeq_ok internSuc_ok fun sucIdx =>
                internSeq_ok (internComp_ok natIdx natIdx xIdx nrIdx sucIdx) fun lhsIdx =>
                  internSeq_ok (internComp_ok natIdx xIdx xIdx sIdx nrIdx) fun rhsIdx =>
                    internProofNode_ok natIdx xIdx lhsIdx rhsIdx (.recS xIdx zIdx sIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hz]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | recUnique =>
    match args with
    | [psIdx, pzIdx, fIdx, sIdx, zIdx] =>
      dsimp only [applyFinish] at hRes
      cases hz : getMorEndpoints st zIdx with
      | none => rw [hz] at hRes; cases hRes
      | some pz =>
        rcases pz with ⟨u1, xIdx⟩
        rw [hz] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internNat_ok fun natIdx =>
            internSeq_ok (internNatRec_ok xIdx zIdx sIdx) fun _nrIdx =>
              internProofNode_ok natIdx xIdx fIdx _nrIdx
                (.recUnique xIdx zIdx sIdx fIdx pzIdx psIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hz]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hRes
  | chiComm =>
    match args with
    | [mIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internTop_ok fun topIdx =>
            internSeq_ok internOmega_ok fun omIdx =>
              internSeq_ok (internChi_ok xIdx yIdx fIdx mIdx) fun chiIdx =>
                internSeq_ok internTrue_ok fun trIdx =>
                  internSeq_ok (internBang_ok xIdx) fun bangX =>
                    internSeq_ok (internComp_ok xIdx yIdx omIdx chiIdx fIdx) fun lhsIdx =>
                      internSeq_ok (internComp_ok xIdx topIdx omIdx trIdx bangX) fun rhsIdx =>
                        internProofNode_ok xIdx omIdx lhsIdx rhsIdx (.chiComm fIdx mIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | omegaFactor =>
    match args with
    | [mIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨xIdx, yIdx⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internTop_ok fun topIdx =>
            internSeq_ok internOmega_ok fun omIdx =>
              internSeq_ok (internChi_ok xIdx yIdx fIdx mIdx) fun chiIdx =>
                internSeq_ok internTrue_ok fun trIdx =>
                  internSeq_ok (internFibOb_ok yIdx topIdx omIdx chiIdx trIdx) fun fibDom =>
                    internSeq_ok (internOmegaMor_ok xIdx yIdx fIdx mIdx fibDom) fun omM =>
                      internSeq_ok (internPi1_ok yIdx topIdx omIdx chiIdx trIdx fibDom) fun pi1Idx =>
                        internSeq_ok (internComp_ok fibDom xIdx yIdx fIdx omM) fun lhsIdx =>
                          internProofNode_ok fibDom yIdx lhsIdx pi1Idx (.omegaFactor fIdx mIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | _ :: _ :: _ :: _ => cases hRes
  | chiUnique =>
    match args with
    | [p2Idx, p1Idx, vIdx, uIdx, gIdx, fIdx] =>
      dsimp only [applyFinish] at hRes
      cases hf : getMorEndpoints st fIdx with
      | none => rw [hf] at hRes; cases hRes
      | some pf =>
        rcases pf with ⟨yIdx, u1⟩
        rw [hf] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internOmega_ok fun omIdx =>
            internProofNode_ok yIdx omIdx fIdx gIdx
              (.chiUnique yIdx fIdx gIdx uIdx vIdx p1Idx p2Idx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hf]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hRes
  | imIntro =>
    match args with
    | [pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getMorEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        rcases pp with ⟨eIdx, bIdx⟩
        rw [hp] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes) (internImIntro_ok eIdx bIdx pIdx)
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hp]
        exact hIdem st'' hV'' hExt''
    | [] | _ :: _ :: _ => cases hRes
  | imElim =>
    match args with
    | [hIdx, psiIdx, pIdx] =>
      dsimp only [applyFinish] at hRes
      cases hp : getMorEndpoints st pIdx with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        rcases pp with ⟨eIdx, bIdx⟩
        rw [hp] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internSeq_ok internTop_ok fun topIdx =>
            internSeq_ok internOmega_ok fun omIdx =>
              internSeq_ok internTrue_ok fun trIdx =>
                internSeq_ok (internIm_ok eIdx bIdx pIdx) fun imIdx =>
                  internSeq_ok (internFibOb_ok bIdx topIdx omIdx imIdx trIdx) fun fibDom =>
                    internSeq_ok (internPi1_ok bIdx topIdx omIdx imIdx trIdx fibDom) fun pi1Idx =>
                      internSeq_ok (internBang_ok fibDom) fun bangD =>
                        internSeq_ok (internComp_ok fibDom bIdx omIdx psiIdx pi1Idx) fun lhsIdx =>
                          internSeq_ok (internComp_ok fibDom topIdx omIdx trIdx bangD) fun rhsIdx =>
                            internProofNode_ok fibDom omIdx lhsIdx rhsIdx (.imElim pIdx psiIdx hIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') hp]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hRes
  | imElimParam =>
    match args with
    | [hIdx, rhoIdx, pIdxM] =>
      dsimp only [applyFinish] at hRes
      cases hp : getMorEndpoints st pIdxM with
      | none => rw [hp] at hRes; cases hRes
      | some pp =>
        cases hr0 : getMorEndpoints st rhoIdx with
        | none => rw [hp, hr0] at hRes; cases hRes
        | some pr =>
          rcases pp with ⟨u1, u2⟩; rcases pr with ⟨prodDom, u3⟩
          rw [hp, hr0] at hRes; dsimp only at hRes
          cases hc : getFibObChildren st prodDom with
          | none => rw [hc] at hRes; cases hRes
          | some pc =>
            rcases pc with ⟨pIdx, u4, u5, u6, u7⟩
            rw [hc] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok internTop_ok fun topIdx =>
                internSeq_ok internOmega_ok fun omIdx =>
                  internSeq_ok internTrue_ok fun trIdx =>
                    internSeq_ok (internBang_ok prodDom) fun bangD =>
                      internSeq_ok (internComp_ok prodDom topIdx omIdx trIdx bangD) fun rhsIdx =>
                        internProofNode_ok prodDom omIdx rhoIdx rhsIdx
                          (.imElimParam pIdx pIdxM rhoIdx hIdx))
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hp, getMorEndpoints_mono (hExt.trans hExt'') hr0]
            dsimp only
            rw [getFibObChildren_mono (hExt.trans hExt'') hc]
            exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hRes
  | imDescParamBeta =>
    match args with
    | [hRespIdx, fIdx, prIdx] =>
      dsimp only [applyFinish] at hRes
      cases hpr : getMorEndpoints st prIdx with
      | none => rw [hpr] at hRes; cases hRes
      | some ppr =>
        cases hf : getMorEndpoints st fIdx with
        | none => rw [hpr, hf] at hRes; cases hRes
        | some pf =>
          rcases ppr with ⟨eIdx, bIdx⟩; rcases pf with ⟨fDomIdx, zIdx⟩
          rw [hpr, hf] at hRes; dsimp only at hRes
          cases hc : getFibObChildren st fDomIdx with
          | none => rw [hc] at hRes; cases hRes
          | some pc =>
            rcases pc with ⟨pIdx, u1, u2, u3, u4⟩
            rw [hc] at hRes; dsimp only at hRes
            have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
              (internSeq_ok (internImComp_ok eIdx bIdx prIdx) fun imCompIdx =>
                internSeq_ok (internProd_ok pIdx imCompIdx) fun prodPIm =>
                  internSeq_ok (internImDescParam_ok pIdx eIdx bIdx zIdx prIdx fIdx hRespIdx prodPIm) fun descIdx =>
                    internSeq_ok (internImParamMap_ok pIdx eIdx bIdx prIdx) fun pmIdx =>
                      internSeq_ok (internComp_ok fDomIdx prodPIm zIdx descIdx pmIdx) fun lhsIdx =>
                        internProofNode_ok fDomIdx zIdx lhsIdx fIdx
                          (.imDescParamBeta pIdx zIdx prIdx fIdx hRespIdx))
            refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
            dsimp only [applyFinish]
            rw [getMorEndpoints_mono (hExt.trans hExt'') hpr, getMorEndpoints_mono (hExt.trans hExt'') hf]
            dsimp only
            rw [getFibObChildren_mono (hExt.trans hExt'') hc]
            exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hRes
  | diagElim =>
    match args with
    | [hIdx, mIdx, uIdx, tIdx] =>
      dsimp only [applyFinish] at hRes
      cases ht : getMorEndpoints st tIdx with
      | none => rw [ht] at hRes; cases hRes
      | some pt =>
        rcases pt with ⟨gIdx, xIdx⟩
        rw [ht] at hRes; dsimp only at hRes
        have ⟨hV', hExt, hIdem⟩ := finishSome hV (Option.some.inj hRes)
          (internProofNode_ok gIdx xIdx tIdx uIdx (.diagElim gIdx xIdx mIdx tIdx uIdx hIdx))
        refine ⟨hV', hExt, fun st'' hV'' hExt'' => ?_⟩
        dsimp only [applyFinish]
        rw [getMorEndpoints_mono (hExt.trans hExt'') ht]
        exact hIdem st'' hV'' hExt''
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hRes

mutual
  private def internObSpec (st : DagState) : RawOb → Option (Nat × DagState)
    | .top => some (internTop st)
    | .nat => some (internNat st)
    | .omega => some (internOmega st)
    | .exp Y X =>
      match internObSpec st Y with
      | none => none
      | some (yIdx, st1) =>
        match internObSpec st1 X with
        | none => none
        | some (xIdx, st2) => applyFinish .exp [xIdx, yIdx] st2
    | .fib _ _ _ f g =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) => applyFinish .fibOb [gIdx, fIdx] st2

  private def internMorSpec (st : DagState) : RawMor → Option (Nat × DagState)
    | .id X =>
      match internObSpec st X with
      | none => none
      | some (xIdx, st1) => applyFinish .id [xIdx] st1
    | .comp _ _ _ f g =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) => applyFinish .comp [gIdx, fIdx] st2
    | .bang X =>
      match internObSpec st X with
      | none => none
      | some (xIdx, st1) => applyFinish .bang [xIdx] st1
    | .pi1 _ _ _ f g =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) => applyFinish .pi1 [gIdx, fIdx] st2
    | .pi2 _ _ _ f g =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) => applyFinish .pi2 [gIdx, fIdx] st2
    | .fib _ _ _ _ f g u v p =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) =>
          match internMorSpec st2 u with
          | none => none
          | some (uIdx, st3) =>
            match internMorSpec st3 v with
            | none => none
            | some (vIdx, st4) =>
              match internProofSpec st4 p with
              | none => none
              | some (pIdx, st5) => applyFinish .fibMor [pIdx, vIdx, uIdx, gIdx, fIdx] st5
    | .eval X Y =>
      match internObSpec st X with
      | none => none
      | some (xIdx, st1) =>
        match internObSpec st1 Y with
        | none => none
        | some (yIdx, st2) => applyFinish .eval [yIdx, xIdx] st2
    | .curry _ _ _ f =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) => applyFinish .curry [fIdx] st1
    | .zero => some (internZero st)
    | .suc => some (internSuc st)
    | .natRec _ z s =>
      match internMorSpec st z with
      | none => none
      | some (zIdx, st1) =>
        match internMorSpec st1 s with
        | none => none
        | some (sIdx, st2) => applyFinish .natRec [sIdx, zIdx] st2
    | .true => some (internTrue st)
    | .chi _ _ f m =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internProofSpec st1 m with
        | none => none
        | some (mIdx, st2) => applyFinish .chi [mIdx, fIdx] st2
    | .omega _ _ f m =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internProofSpec st1 m with
        | none => none
        | some (mIdx, st2) => applyFinish .omegaMor [mIdx, fIdx] st2
    | .im _ _ p =>
      match internMorSpec st p with
      | none => none
      | some (pIdx, st1) => applyFinish .im [pIdx] st1
    | .imDescParam _ _ _ _ pr f hResp =>
      match internMorSpec st pr with
      | none => none
      | some (prIdx, st1) =>
        match internMorSpec st1 f with
        | none => none
        | some (fIdx, st2) =>
          match internProofSpec st2 hResp with
          | none => none
          | some (hIdx, st3) => applyFinish .imDescParam [hIdx, fIdx, prIdx] st3

  private def internProofSpec (st : DagState) : RawProof → Option (Nat × DagState)
    | .refl _ _ f =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) => applyFinish .refl [fIdx] st1
    | .sym _ _ _ _ p =>
      match internProofSpec st p with
      | none => none
      | some (pIdx, st1) => applyFinish .sym [pIdx] st1
    | .trans _ _ _ _ _ p q =>
      match internProofSpec st p with
      | none => none
      | some (pIdx, st1) =>
        match internProofSpec st1 q with
        | none => none
        | some (qIdx, st2) => applyFinish .trans [qIdx, pIdx] st2
    | .cong _ _ _ _ _ _ _ p q =>
      match internProofSpec st p with
      | none => none
      | some (pIdx, st1) =>
        match internProofSpec st1 q with
        | none => none
        | some (qIdx, st2) => applyFinish .cong [qIdx, pIdx] st2
    | .ass _ _ _ _ f g h =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) =>
          match internMorSpec st2 h with
          | none => none
          | some (hIdx, st3) => applyFinish .ass [hIdx, gIdx, fIdx] st3
    | .leftId _ _ f =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) => applyFinish .leftId [fIdx] st1
    | .rightId _ _ f =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) => applyFinish .rightId [fIdx] st1
    | .term _ f g =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) => applyFinish .term [gIdx, fIdx] st2
    | .pi1Pi2 _ _ _ f g =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) => applyFinish .pi1Pi2 [gIdx, fIdx] st2
    | .fib1 _ _ _ _ _ _ _ _ p =>
      match internProofSpec st p with
      | none => none
      | some (pIdx, st1) => applyFinish .fib1 [pIdx] st1
    | .fib2 _ _ _ _ _ _ _ _ p =>
      match internProofSpec st p with
      | none => none
      | some (pIdx, st1) => applyFinish .fib2 [pIdx] st1
    | .fibUnique _ _ _ _ _ _ _ _ p₁ p₂ =>
      match internProofSpec st p₁ with
      | none => none
      | some (p1Idx, st1) =>
        match internProofSpec st1 p₂ with
        | none => none
        | some (p2Idx, st2) => applyFinish .fibUnique [p2Idx, p1Idx] st2
    | .curryEval _ _ _ f q =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internProofSpec st1 q with
        | none => none
        | some (qIdx, st2) => applyFinish .curryEval [qIdx, fIdx] st2
    | .curryUnique _ _ _ f g q p =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) =>
          match internProofSpec st2 q with
          | none => none
          | some (qIdx, st3) =>
            match internProofSpec st3 p with
            | none => none
            | some (pIdx, st4) => applyFinish .curryUnique [pIdx, qIdx, gIdx, fIdx] st4
    | .recZ _ z s =>
      match internMorSpec st z with
      | none => none
      | some (zIdx, st1) =>
        match internMorSpec st1 s with
        | none => none
        | some (sIdx, st2) => applyFinish .recZ [sIdx, zIdx] st2
    | .recS _ z s =>
      match internMorSpec st z with
      | none => none
      | some (zIdx, st1) =>
        match internMorSpec st1 s with
        | none => none
        | some (sIdx, st2) => applyFinish .recS [sIdx, zIdx] st2
    | .recUnique _ z s f pz ps =>
      match internMorSpec st z with
      | none => none
      | some (zIdx, st1) =>
        match internMorSpec st1 s with
        | none => none
        | some (sIdx, st2) =>
          match internMorSpec st2 f with
          | none => none
          | some (fIdx, st3) =>
            match internProofSpec st3 pz with
            | none => none
            | some (pzIdx, st4) =>
              match internProofSpec st4 ps with
              | none => none
              | some (psIdx, st5) => applyFinish .recUnique [psIdx, pzIdx, fIdx, sIdx, zIdx] st5
    | .chiComm _ _ f m =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internProofSpec st1 m with
        | none => none
        | some (mIdx, st2) => applyFinish .chiComm [mIdx, fIdx] st2
    | .omegaFactor _ _ f m =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internProofSpec st1 m with
        | none => none
        | some (mIdx, st2) => applyFinish .omegaFactor [mIdx, fIdx] st2
    | .chiUnique _ f g u v p₁ p₂ =>
      match internMorSpec st f with
      | none => none
      | some (fIdx, st1) =>
        match internMorSpec st1 g with
        | none => none
        | some (gIdx, st2) =>
          match internMorSpec st2 u with
          | none => none
          | some (uIdx, st3) =>
            match internMorSpec st3 v with
            | none => none
            | some (vIdx, st4) =>
              match internProofSpec st4 p₁ with
              | none => none
              | some (p1Idx, st5) =>
                match internProofSpec st5 p₂ with
                | none => none
                | some (p2Idx, st6) => applyFinish .chiUnique [p2Idx, p1Idx, vIdx, uIdx, gIdx, fIdx] st6
    | .imIntro _ _ p =>
      match internMorSpec st p with
      | none => none
      | some (pIdx, st1) => applyFinish .imIntro [pIdx] st1
    | .imElim _ _ p ψ h =>
      match internMorSpec st p with
      | none => none
      | some (pIdx, st1) =>
        match internMorSpec st1 ψ with
        | none => none
        | some (psiIdx, st2) =>
          match internProofSpec st2 h with
          | none => none
          | some (hIdx, st3) => applyFinish .imElim [hIdx, psiIdx, pIdx] st3
    | .imElimParam _ _ _ p ρ h =>
      match internMorSpec st p with
      | none => none
      | some (pIdxM, st1) =>
        match internMorSpec st1 ρ with
        | none => none
        | some (rhoIdx, st2) =>
          match internProofSpec st2 h with
          | none => none
          | some (hIdx, st3) => applyFinish .imElimParam [hIdx, rhoIdx, pIdxM] st3
    | .imDescParamBeta _ _ _ _ p f hResp =>
      match internMorSpec st p with
      | none => none
      | some (prIdx, st1) =>
        match internMorSpec st1 f with
        | none => none
        | some (fIdx, st2) =>
          match internProofSpec st2 hResp with
          | none => none
          | some (hRespIdx, st3) => applyFinish .imDescParamBeta [hRespIdx, fIdx, prIdx] st3
    | .diagElim _ _ m t u h =>
      match internMorSpec st t with
      | none => none
      | some (tIdx, st1) =>
        match internMorSpec st1 u with
        | none => none
        | some (uIdx, st2) =>
          match internProofSpec st2 m with
          | none => none
          | some (mIdx, st3) =>
            match internProofSpec st3 h with
            | none => none
            | some (hIdx, st4) => applyFinish .diagElim [hIdx, mIdx, uIdx, tIdx] st4
    | .acNat _ _ _ _ => none
end

private theorem internStep1_props {f : DagState → Option (Nat × DagState)}
    {fin : DagFinish} {mkArgs : Nat → List Nat}
    (hf : ∀ st idx st', DagStateValid st → f st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f st'' = some (idx, st'')))
    {st st' : DagState} {idx : Nat} (hV : DagStateValid st)
    (hRes : (match f st with | none => none | some (i1, st1) => applyFinish fin (mkArgs i1) st1) = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' →
        (match f st'' with | none => none | some (i1, st1) => applyFinish fin (mkArgs i1) st1) = some (idx, st'')) := by
  cases h1 : f st with
  | none => rw [h1] at hRes; cases hRes
  | some p1 =>
    rcases p1 with ⟨i1, st1⟩
    rw [h1] at hRes; dsimp only at hRes
    have ⟨hV1, hExt1, hIdem1⟩ := hf st i1 st1 hV h1
    have ⟨hV', hExt', hIdem'⟩ := applyFinish_props hV1 hRes
    refine ⟨hV', hExt1.trans hExt', fun st'' hV'' hExt'' => ?_⟩
    rw [hIdem1 st'' hV'' (hExt'.trans hExt'')]
    exact hIdem' st'' hV'' hExt''

private theorem internStep2_props {f1 f2 : DagState → Option (Nat × DagState)}
    {fin : DagFinish} {mkArgs : Nat → Nat → List Nat}
    (hf1 : ∀ st idx st', DagStateValid st → f1 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f1 st'' = some (idx, st'')))
    (hf2 : ∀ st idx st', DagStateValid st → f2 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f2 st'' = some (idx, st'')))
    {st st' : DagState} {idx : Nat} (hV : DagStateValid st)
    (hRes : (match f1 st with
      | none => none
      | some (i1, st1) =>
        (match f2 st1 with
        | none => none
        | some (i2, st2) => applyFinish fin (mkArgs i2 i1) st2)) = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' →
        (match f1 st'' with
        | none => none
        | some (i1, st1) =>
          (match f2 st1 with
          | none => none
          | some (i2, st2) => applyFinish fin (mkArgs i2 i1) st2)) = some (idx, st'')) := by
  cases h1 : f1 st with
  | none => rw [h1] at hRes; cases hRes
  | some p1 =>
    rcases p1 with ⟨i1, st1⟩
    rw [h1] at hRes; dsimp only at hRes
    have ⟨hV1, hExt1, hIdem1⟩ := hf1 st i1 st1 hV h1
    have ⟨hV', hExt', hIdem'⟩ := internStep1_props hf2 hV1 hRes
    refine ⟨hV', hExt1.trans hExt', fun st'' hV'' hExt'' => ?_⟩
    rw [hIdem1 st'' hV'' (hExt'.trans hExt'')]
    exact hIdem' st'' hV'' hExt''

private theorem internStep3_props {f1 f2 f3 : DagState → Option (Nat × DagState)}
    {fin : DagFinish} {mkArgs : Nat → Nat → Nat → List Nat}
    (hf1 : ∀ st idx st', DagStateValid st → f1 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f1 st'' = some (idx, st'')))
    (hf2 : ∀ st idx st', DagStateValid st → f2 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f2 st'' = some (idx, st'')))
    (hf3 : ∀ st idx st', DagStateValid st → f3 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f3 st'' = some (idx, st'')))
    {st st' : DagState} {idx : Nat} (hV : DagStateValid st)
    (hRes : (match f1 st with
      | none => none
      | some (i1, st1) =>
        (match f2 st1 with
        | none => none
        | some (i2, st2) =>
          (match f3 st2 with
          | none => none
          | some (i3, st3) => applyFinish fin (mkArgs i3 i2 i1) st3))) = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' →
        (match f1 st'' with
        | none => none
        | some (i1, st1) =>
          (match f2 st1 with
          | none => none
          | some (i2, st2) =>
            (match f3 st2 with
            | none => none
            | some (i3, st3) => applyFinish fin (mkArgs i3 i2 i1) st3))) = some (idx, st'')) := by
  cases h1 : f1 st with
  | none => rw [h1] at hRes; cases hRes
  | some p1 =>
    rcases p1 with ⟨i1, st1⟩
    rw [h1] at hRes; dsimp only at hRes
    have ⟨hV1, hExt1, hIdem1⟩ := hf1 st i1 st1 hV h1
    have ⟨hV', hExt', hIdem'⟩ := internStep2_props hf2 hf3 hV1 hRes
    refine ⟨hV', hExt1.trans hExt', fun st'' hV'' hExt'' => ?_⟩
    rw [hIdem1 st'' hV'' (hExt'.trans hExt'')]
    exact hIdem' st'' hV'' hExt''

private theorem internStep4_props {f1 f2 f3 f4 : DagState → Option (Nat × DagState)}
    {fin : DagFinish} {mkArgs : Nat → Nat → Nat → Nat → List Nat}
    (hf1 : ∀ st idx st', DagStateValid st → f1 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f1 st'' = some (idx, st'')))
    (hf2 : ∀ st idx st', DagStateValid st → f2 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f2 st'' = some (idx, st'')))
    (hf3 : ∀ st idx st', DagStateValid st → f3 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f3 st'' = some (idx, st'')))
    (hf4 : ∀ st idx st', DagStateValid st → f4 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f4 st'' = some (idx, st'')))
    {st st' : DagState} {idx : Nat} (hV : DagStateValid st)
    (hRes : (match f1 st with
      | none => none
      | some (i1, st1) =>
        (match f2 st1 with
        | none => none
        | some (i2, st2) =>
          (match f3 st2 with
          | none => none
          | some (i3, st3) =>
            (match f4 st3 with
            | none => none
            | some (i4, st4) => applyFinish fin (mkArgs i4 i3 i2 i1) st4)))) = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' →
        (match f1 st'' with
        | none => none
        | some (i1, st1) =>
          (match f2 st1 with
          | none => none
          | some (i2, st2) =>
            (match f3 st2 with
            | none => none
            | some (i3, st3) =>
              (match f4 st3 with
              | none => none
              | some (i4, st4) => applyFinish fin (mkArgs i4 i3 i2 i1) st4)))) = some (idx, st'')) := by
  cases h1 : f1 st with
  | none => rw [h1] at hRes; cases hRes
  | some p1 =>
    rcases p1 with ⟨i1, st1⟩
    rw [h1] at hRes; dsimp only at hRes
    have ⟨hV1, hExt1, hIdem1⟩ := hf1 st i1 st1 hV h1
    have ⟨hV', hExt', hIdem'⟩ := internStep3_props hf2 hf3 hf4 hV1 hRes
    refine ⟨hV', hExt1.trans hExt', fun st'' hV'' hExt'' => ?_⟩
    rw [hIdem1 st'' hV'' (hExt'.trans hExt'')]
    exact hIdem' st'' hV'' hExt''

private theorem internStep5_props {f1 f2 f3 f4 f5 : DagState → Option (Nat × DagState)}
    {fin : DagFinish} {mkArgs : Nat → Nat → Nat → Nat → Nat → List Nat}
    (hf1 : ∀ st idx st', DagStateValid st → f1 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f1 st'' = some (idx, st'')))
    (hf2 : ∀ st idx st', DagStateValid st → f2 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f2 st'' = some (idx, st'')))
    (hf3 : ∀ st idx st', DagStateValid st → f3 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f3 st'' = some (idx, st'')))
    (hf4 : ∀ st idx st', DagStateValid st → f4 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f4 st'' = some (idx, st'')))
    (hf5 : ∀ st idx st', DagStateValid st → f5 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f5 st'' = some (idx, st'')))
    {st st' : DagState} {idx : Nat} (hV : DagStateValid st)
    (hRes : (match f1 st with
      | none => none
      | some (i1, st1) =>
        (match f2 st1 with
        | none => none
        | some (i2, st2) =>
          (match f3 st2 with
          | none => none
          | some (i3, st3) =>
            (match f4 st3 with
            | none => none
            | some (i4, st4) =>
              (match f5 st4 with
              | none => none
              | some (i5, st5) => applyFinish fin (mkArgs i5 i4 i3 i2 i1) st5))))) = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' →
        (match f1 st'' with
        | none => none
        | some (i1, st1) =>
          (match f2 st1 with
          | none => none
          | some (i2, st2) =>
            (match f3 st2 with
            | none => none
            | some (i3, st3) =>
              (match f4 st3 with
              | none => none
              | some (i4, st4) =>
                (match f5 st4 with
                | none => none
                | some (i5, st5) => applyFinish fin (mkArgs i5 i4 i3 i2 i1) st5))))) = some (idx, st'')) := by
  cases h1 : f1 st with
  | none => rw [h1] at hRes; cases hRes
  | some p1 =>
    rcases p1 with ⟨i1, st1⟩
    rw [h1] at hRes; dsimp only at hRes
    have ⟨hV1, hExt1, hIdem1⟩ := hf1 st i1 st1 hV h1
    have ⟨hV', hExt', hIdem'⟩ := internStep4_props hf2 hf3 hf4 hf5 hV1 hRes
    refine ⟨hV', hExt1.trans hExt', fun st'' hV'' hExt'' => ?_⟩
    rw [hIdem1 st'' hV'' (hExt'.trans hExt'')]
    exact hIdem' st'' hV'' hExt''

private theorem internStep6_props {f1 f2 f3 f4 f5 f6 : DagState → Option (Nat × DagState)}
    {fin : DagFinish} {mkArgs : Nat → Nat → Nat → Nat → Nat → Nat → List Nat}
    (hf1 : ∀ st idx st', DagStateValid st → f1 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f1 st'' = some (idx, st'')))
    (hf2 : ∀ st idx st', DagStateValid st → f2 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f2 st'' = some (idx, st'')))
    (hf3 : ∀ st idx st', DagStateValid st → f3 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f3 st'' = some (idx, st'')))
    (hf4 : ∀ st idx st', DagStateValid st → f4 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f4 st'' = some (idx, st'')))
    (hf5 : ∀ st idx st', DagStateValid st → f5 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f5 st'' = some (idx, st'')))
    (hf6 : ∀ st idx st', DagStateValid st → f6 st = some (idx, st') →
      DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → f6 st'' = some (idx, st'')))
    {st st' : DagState} {idx : Nat} (hV : DagStateValid st)
    (hRes : (match f1 st with
      | none => none
      | some (i1, st1) =>
        (match f2 st1 with
        | none => none
        | some (i2, st2) =>
          (match f3 st2 with
          | none => none
          | some (i3, st3) =>
            (match f4 st3 with
            | none => none
            | some (i4, st4) =>
              (match f5 st4 with
              | none => none
              | some (i5, st5) =>
                (match f6 st5 with
                | none => none
                | some (i6, st6) => applyFinish fin (mkArgs i6 i5 i4 i3 i2 i1) st6)))))) = some (idx, st')) :
    DagStateValid st' ∧ st ⊑ᵈ st' ∧
      (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' →
        (match f1 st'' with
        | none => none
        | some (i1, st1) =>
          (match f2 st1 with
          | none => none
          | some (i2, st2) =>
            (match f3 st2 with
            | none => none
            | some (i3, st3) =>
              (match f4 st3 with
              | none => none
              | some (i4, st4) =>
                (match f5 st4 with
                | none => none
                | some (i5, st5) =>
                  (match f6 st5 with
                  | none => none
                  | some (i6, st6) => applyFinish fin (mkArgs i6 i5 i4 i3 i2 i1) st6)))))) = some (idx, st'')) := by
  cases h1 : f1 st with
  | none => rw [h1] at hRes; cases hRes
  | some p1 =>
    rcases p1 with ⟨i1, st1⟩
    rw [h1] at hRes; dsimp only at hRes
    have ⟨hV1, hExt1, hIdem1⟩ := hf1 st i1 st1 hV h1
    have ⟨hV', hExt', hIdem'⟩ := internStep5_props hf2 hf3 hf4 hf5 hf6 hV1 hRes
    refine ⟨hV', hExt1.trans hExt', fun st'' hV'' hExt'' => ?_⟩
    rw [hIdem1 st'' hV'' (hExt'.trans hExt'')]
    exact hIdem' st'' hV'' hExt''

mutual
  private theorem internObSpec_props :
      ∀ (x : RawOb) (st : DagState) (idx : Nat) (st' : DagState),
        DagStateValid st → internObSpec st x = some (idx, st') →
        DagStateValid st' ∧ st ⊑ᵈ st' ∧
          (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → internObSpec st'' x = some (idx, st''))
    | .top, _, _, _, hV, hRes =>
      finishSome hV (Option.some.inj hRes) internTop_ok
    | .nat, _, _, _, hV, hRes =>
      finishSome hV (Option.some.inj hRes) internNat_ok
    | .omega, _, _, _, hV, hRes =>
      finishSome hV (Option.some.inj hRes) internOmega_ok
    | .exp Y X, _, _, _, hV, hRes =>
      internStep2_props (fun s => internObSpec_props Y s) (fun s => internObSpec_props X s) hV hRes
    | .fib _ _ _ f g, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s) hV hRes

  private theorem internMorSpec_props :
      ∀ (m : RawMor) (st : DagState) (idx : Nat) (st' : DagState),
        DagStateValid st → internMorSpec st m = some (idx, st') →
        DagStateValid st' ∧ st ⊑ᵈ st' ∧
          (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → internMorSpec st'' m = some (idx, st''))
    | .id X, _, _, _, hV, hRes =>
      internStep1_props (fun s => internObSpec_props X s) hV hRes
    | .comp _ _ _ f g, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s) hV hRes
    | .bang X, _, _, _, hV, hRes =>
      internStep1_props (fun s => internObSpec_props X s) hV hRes
    | .pi1 _ _ _ f g, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s) hV hRes
    | .pi2 _ _ _ f g, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s) hV hRes
    | .fib _ _ _ _ f g u v p, _, _, _, hV, hRes =>
      internStep5_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s)
        (fun s => internMorSpec_props u s) (fun s => internMorSpec_props v s)
        (fun s => internProofSpec_props p s) hV hRes
    | .eval X Y, _, _, _, hV, hRes =>
      internStep2_props (fun s => internObSpec_props X s) (fun s => internObSpec_props Y s) hV hRes
    | .curry _ _ _ f, _, _, _, hV, hRes =>
      internStep1_props (fun s => internMorSpec_props f s) hV hRes
    | .zero, _, _, _, hV, hRes =>
      finishSome hV (Option.some.inj hRes) internZero_ok
    | .suc, _, _, _, hV, hRes =>
      finishSome hV (Option.some.inj hRes) internSuc_ok
    | .natRec _ z s, _, _, _, hV, hRes =>
      internStep2_props (fun st0 => internMorSpec_props z st0) (fun st0 => internMorSpec_props s st0) hV hRes
    | .true, _, _, _, hV, hRes =>
      finishSome hV (Option.some.inj hRes) internTrue_ok
    | .chi _ _ f m, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internProofSpec_props m s) hV hRes
    | .omega _ _ f m, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internProofSpec_props m s) hV hRes
    | .im _ _ p, _, _, _, hV, hRes =>
      internStep1_props (fun s => internMorSpec_props p s) hV hRes
    | .imDescParam _ _ _ _ pr f hResp, _, _, _, hV, hRes =>
      internStep3_props (fun s => internMorSpec_props pr s) (fun s => internMorSpec_props f s)
        (fun s => internProofSpec_props hResp s) hV hRes

  private theorem internProofSpec_props :
      ∀ (p : RawProof) (st : DagState) (idx : Nat) (st' : DagState),
        DagStateValid st → internProofSpec st p = some (idx, st') →
        DagStateValid st' ∧ st ⊑ᵈ st' ∧
          (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → internProofSpec st'' p = some (idx, st''))
    | .refl _ _ f, _, _, _, hV, hRes =>
      internStep1_props (fun s => internMorSpec_props f s) hV hRes
    | .sym _ _ _ _ p, _, _, _, hV, hRes =>
      internStep1_props (fun s => internProofSpec_props p s) hV hRes
    | .trans _ _ _ _ _ p q, _, _, _, hV, hRes =>
      internStep2_props (fun s => internProofSpec_props p s) (fun s => internProofSpec_props q s) hV hRes
    | .cong _ _ _ _ _ _ _ p q, _, _, _, hV, hRes =>
      internStep2_props (fun s => internProofSpec_props p s) (fun s => internProofSpec_props q s) hV hRes
    | .ass _ _ _ _ f g h, _, _, _, hV, hRes =>
      internStep3_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s)
        (fun s => internMorSpec_props h s) hV hRes
    | .leftId _ _ f, _, _, _, hV, hRes =>
      internStep1_props (fun s => internMorSpec_props f s) hV hRes
    | .rightId _ _ f, _, _, _, hV, hRes =>
      internStep1_props (fun s => internMorSpec_props f s) hV hRes
    | .term _ f g, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s) hV hRes
    | .pi1Pi2 _ _ _ f g, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s) hV hRes
    | .fib1 _ _ _ _ _ _ _ _ p, _, _, _, hV, hRes =>
      internStep1_props (fun s => internProofSpec_props p s) hV hRes
    | .fib2 _ _ _ _ _ _ _ _ p, _, _, _, hV, hRes =>
      internStep1_props (fun s => internProofSpec_props p s) hV hRes
    | .fibUnique _ _ _ _ _ _ _ _ p₁ p₂, _, _, _, hV, hRes =>
      internStep2_props (fun s => internProofSpec_props p₁ s) (fun s => internProofSpec_props p₂ s) hV hRes
    | .curryEval _ _ _ f q, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internProofSpec_props q s) hV hRes
    | .curryUnique _ _ _ f g q p, _, _, _, hV, hRes =>
      internStep4_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s)
        (fun s => internProofSpec_props q s) (fun s => internProofSpec_props p s) hV hRes
    | .recZ _ z s, _, _, _, hV, hRes =>
      internStep2_props (fun st0 => internMorSpec_props z st0) (fun st0 => internMorSpec_props s st0) hV hRes
    | .recS _ z s, _, _, _, hV, hRes =>
      internStep2_props (fun st0 => internMorSpec_props z st0) (fun st0 => internMorSpec_props s st0) hV hRes
    | .recUnique _ z s f pz ps, _, _, _, hV, hRes =>
      internStep5_props (fun st0 => internMorSpec_props z st0) (fun st0 => internMorSpec_props s st0)
        (fun st0 => internMorSpec_props f st0) (fun st0 => internProofSpec_props pz st0)
        (fun st0 => internProofSpec_props ps st0) hV hRes
    | .chiComm _ _ f m, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internProofSpec_props m s) hV hRes
    | .omegaFactor _ _ f m, _, _, _, hV, hRes =>
      internStep2_props (fun s => internMorSpec_props f s) (fun s => internProofSpec_props m s) hV hRes
    | .chiUnique _ f g u v p₁ p₂, _, _, _, hV, hRes =>
      internStep6_props (fun s => internMorSpec_props f s) (fun s => internMorSpec_props g s)
        (fun s => internMorSpec_props u s) (fun s => internMorSpec_props v s)
        (fun s => internProofSpec_props p₁ s) (fun s => internProofSpec_props p₂ s) hV hRes
    | .imIntro _ _ p, _, _, _, hV, hRes =>
      internStep1_props (fun s => internMorSpec_props p s) hV hRes
    | .imElim _ _ p ψ h, _, _, _, hV, hRes =>
      internStep3_props (fun s => internMorSpec_props p s) (fun s => internMorSpec_props ψ s)
        (fun s => internProofSpec_props h s) hV hRes
    | .imElimParam _ _ _ p ρ h, _, _, _, hV, hRes =>
      internStep3_props (fun s => internMorSpec_props p s) (fun s => internMorSpec_props ρ s)
        (fun s => internProofSpec_props h s) hV hRes
    | .imDescParamBeta _ _ _ _ p f hResp, _, _, _, hV, hRes =>
      internStep3_props (fun s => internMorSpec_props p s) (fun s => internMorSpec_props f s)
        (fun s => internProofSpec_props hResp s) hV hRes
    | .diagElim _ _ m t u h, _, _, _, hV, hRes =>
      internStep4_props (fun s => internMorSpec_props t s) (fun s => internMorSpec_props u s)
        (fun s => internProofSpec_props m s) (fun s => internProofSpec_props h s) hV hRes
    | .acNat _ _ _ _, _, _, _, _, hRes => by cases hRes
end

private def mkPtrBucketsLoop {α : Type} : Nat → Array (List α) → Array (List α)
  | 0, acc => acc
  | n + 1, acc => mkPtrBucketsLoop n (acc.push [])

private def mkPtrBuckets {α : Type} (n : Nat) : Array (List α) :=
  mkPtrBucketsLoop n (Array.mkEmpty n)

private theorem mkPtrBucketsLoop_empty {α : Type} :
    ∀ (n : Nat) (acc : Array (List α)) (b : Nat) (xs : List α),
      (∀ b' xs', arrGet? acc b' = some xs' → xs' = []) →
      arrGet? (mkPtrBucketsLoop n acc) b = some xs → xs = []
  | 0, _, b, xs, hAcc, h => hAcc b xs h
  | n + 1, acc, b, xs, hAcc, h => by
    dsimp only [mkPtrBucketsLoop] at h
    apply mkPtrBucketsLoop_empty n (acc.push []) b xs _ h
    intro b' xs' h'
    cases arrGet?_push_cases acc [] b' xs' h' with
    | inl hEq => exact hEq
    | inr hOld => exact hAcc b' xs' hOld

private theorem mkPtrBuckets_empty {α : Type} (n b : Nat) (xs : List α)
    (h : arrGet? (mkPtrBuckets n) b = some xs) : xs = [] := by
  unfold mkPtrBuckets at h
  exact mkPtrBucketsLoop_empty n (Array.mkEmpty n) b xs
    (fun b' _ h0 => by rw [mkEmpty_arrGet?] at h0; cases h0) h

private def dagPtrEqObBool (a b : RawOb) : Bool :=
  withPtrEq a b (fun () => rawObEq a b) (fun h => by subst h; exact rawObEq_refl a)

private def dagPtrEqMorBool (a b : RawMor) : Bool :=
  withPtrEq a b (fun () => rawMorEq a b) (fun h => by subst h; exact rawMorEq_refl a)

private def dagPtrEqProofBool (a b : RawProof) : Bool :=
  withPtrEq a b (fun () => rawProofEq a b) (fun h => by subst h; exact rawProofEq_refl a)

private structure PtrObEntry : Type where
  addr : USize
  ob   : RawOb
  idx  : Nat

private structure PtrMorEntry : Type where
  addr : USize
  mor  : RawMor
  idx  : Nat

private structure PtrPrfEntry : Type where
  addr : USize
  prf  : RawProof
  idx  : Nat

private structure DagPtrCache : Type where
  obBuckets  : Array (List PtrObEntry)
  morBuckets : Array (List PtrMorEntry)
  prfBuckets : Array (List PtrPrfEntry)

private def emptyDagPtrCache : DagPtrCache :=
  { obBuckets  := mkPtrBuckets 1024
    morBuckets := mkPtrBuckets 16384
    prfBuckets := mkPtrBuckets 16384 }

private def PtrObEntryOk (st : DagState) (e : PtrObEntry) : Prop :=
  ∀ st', DagStateValid st' → st ⊑ᵈ st' → internObSpec st' e.ob = some (e.idx, st')

private def PtrMorEntryOk (st : DagState) (e : PtrMorEntry) : Prop :=
  ∀ st', DagStateValid st' → st ⊑ᵈ st' → internMorSpec st' e.mor = some (e.idx, st')

private def PtrPrfEntryOk (st : DagState) (e : PtrPrfEntry) : Prop :=
  ∀ st', DagStateValid st' → st ⊑ᵈ st' → internProofSpec st' e.prf = some (e.idx, st')

private structure DagPtrCacheValid (st : DagState) (c : DagPtrCache) : Prop where
  obOk  : ∀ b xs, arrGet? c.obBuckets b = some xs → ∀ e, e ∈ xs → PtrObEntryOk st e
  morOk : ∀ b xs, arrGet? c.morBuckets b = some xs → ∀ e, e ∈ xs → PtrMorEntryOk st e
  prfOk : ∀ b xs, arrGet? c.prfBuckets b = some xs → ∀ e, e ∈ xs → PtrPrfEntryOk st e

private theorem emptyDagPtrCache_valid (st : DagState) : DagPtrCacheValid st emptyDagPtrCache :=
  { obOk := fun b xs h e hm => by
      dsimp only [emptyDagPtrCache] at h; rw [mkPtrBuckets_empty 1024 b xs h] at hm; cases hm
    morOk := fun b xs h e hm => by
      dsimp only [emptyDagPtrCache] at h; rw [mkPtrBuckets_empty 16384 b xs h] at hm; cases hm
    prfOk := fun b xs h e hm => by
      dsimp only [emptyDagPtrCache] at h; rw [mkPtrBuckets_empty 16384 b xs h] at hm; cases hm }

private theorem DagPtrCacheValid_mono {st st' : DagState} {c : DagPtrCache}
    (hExt : st ⊑ᵈ st') (hC : DagPtrCacheValid st c) : DagPtrCacheValid st' c :=
  { obOk := fun b xs hb e he st'' hV'' hExt'' => hC.obOk b xs hb e he st'' hV'' (hExt.trans hExt'')
    morOk := fun b xs hb e he st'' hV'' hExt'' => hC.morOk b xs hb e he st'' hV'' (hExt.trans hExt'')
    prfOk := fun b xs hb e he st'' hV'' hExt'' => hC.prfOk b xs hb e he st'' hV'' (hExt.trans hExt'') }

private def lookupPtrOb (u : USize) (x : RawOb) : List PtrObEntry → Option Nat
  | [] => none
  | e :: rest =>
    match e.addr == u with
    | true =>
      match dagPtrEqObBool x e.ob with
      | true => some e.idx
      | false => lookupPtrOb u x rest
    | false => lookupPtrOb u x rest

private theorem lookupPtrOb_sound {u : USize} {x : RawOb} :
    ∀ {xs : List PtrObEntry} {idx : Nat},
      lookupPtrOb u x xs = some idx → ∃ e, e ∈ xs ∧ e.ob = x ∧ e.idx = idx
  | [], _, h => by cases h
  | e :: rest, idx, h => by
    dsimp only [lookupPtrOb] at h
    cases ha : (e.addr == u) with
    | false =>
      rw [ha] at h; dsimp only at h
      have ⟨e', hm, ho, hi⟩ := lookupPtrOb_sound h
      exact ⟨e', .tail _ hm, ho, hi⟩
    | true =>
      rw [ha] at h; dsimp only at h
      cases heq : dagPtrEqObBool x e.ob with
      | true =>
        rw [heq] at h; dsimp only at h
        have hi : e.idx = idx := Option.some.inj h
        have hx : x = e.ob := rawObEq_eq heq
        exact ⟨e, .head _, hx.symm, hi⟩
      | false =>
        rw [heq] at h; dsimp only at h
        have ⟨e', hm, ho, hi⟩ := lookupPtrOb_sound h
        exact ⟨e', .tail _ hm, ho, hi⟩

private def lookupPtrMor (u : USize) (m : RawMor) : List PtrMorEntry → Option Nat
  | [] => none
  | e :: rest =>
    match e.addr == u with
    | true =>
      match dagPtrEqMorBool m e.mor with
      | true => some e.idx
      | false => lookupPtrMor u m rest
    | false => lookupPtrMor u m rest

private theorem lookupPtrMor_sound {u : USize} {m : RawMor} :
    ∀ {xs : List PtrMorEntry} {idx : Nat},
      lookupPtrMor u m xs = some idx → ∃ e, e ∈ xs ∧ e.mor = m ∧ e.idx = idx
  | [], _, h => by cases h
  | e :: rest, idx, h => by
    dsimp only [lookupPtrMor] at h
    cases ha : (e.addr == u) with
    | false =>
      rw [ha] at h; dsimp only at h
      have ⟨e', hm, ho, hi⟩ := lookupPtrMor_sound h
      exact ⟨e', .tail _ hm, ho, hi⟩
    | true =>
      rw [ha] at h; dsimp only at h
      cases heq : dagPtrEqMorBool m e.mor with
      | true =>
        rw [heq] at h; dsimp only at h
        have hi : e.idx = idx := Option.some.inj h
        have hmEq : m = e.mor := rawMorEq_eq heq
        exact ⟨e, .head _, hmEq.symm, hi⟩
      | false =>
        rw [heq] at h; dsimp only at h
        have ⟨e', hm, ho, hi⟩ := lookupPtrMor_sound h
        exact ⟨e', .tail _ hm, ho, hi⟩

private def lookupPtrPrf (u : USize) (p : RawProof) : List PtrPrfEntry → Option Nat
  | [] => none
  | e :: rest =>
    match e.addr == u with
    | true =>
      match dagPtrEqProofBool p e.prf with
      | true => some e.idx
      | false => lookupPtrPrf u p rest
    | false => lookupPtrPrf u p rest

private theorem lookupPtrPrf_sound {u : USize} {p : RawProof} :
    ∀ {xs : List PtrPrfEntry} {idx : Nat},
      lookupPtrPrf u p xs = some idx → ∃ e, e ∈ xs ∧ e.prf = p ∧ e.idx = idx
  | [], _, h => by cases h
  | e :: rest, idx, h => by
    dsimp only [lookupPtrPrf] at h
    cases ha : (e.addr == u) with
    | false =>
      rw [ha] at h; dsimp only at h
      have ⟨e', hm, ho, hi⟩ := lookupPtrPrf_sound h
      exact ⟨e', .tail _ hm, ho, hi⟩
    | true =>
      rw [ha] at h; dsimp only at h
      cases heq : dagPtrEqProofBool p e.prf with
      | true =>
        rw [heq] at h; dsimp only at h
        have hi : e.idx = idx := Option.some.inj h
        have hpEq : p = e.prf := rawProofEq_eq heq
        exact ⟨e, .head _, hpEq.symm, hi⟩
      | false =>
        rw [heq] at h; dsimp only at h
        have ⟨e', hm, ho, hi⟩ := lookupPtrPrf_sound h
        exact ⟨e', .tail _ hm, ho, hi⟩

private def insertPtrOb (c : DagPtrCache) (u : USize) (x : RawOb) (idx : Nat) : DagPtrCache :=
  let bSize := if c.obBuckets.size == 0 then 1 else c.obBuckets.size
  let bIdx := u.toNat % bSize
  { c with obBuckets := arrSet c.obBuckets bIdx (⟨u, x, idx⟩ :: (arrGet? c.obBuckets bIdx).getD []) }

private theorem insertPtrOb_valid {st : DagState} {c : DagPtrCache} {u : USize} {x : RawOb} {idx : Nat}
    (hC : DagPtrCacheValid st c)
    (hNew : ∀ st', DagStateValid st' → st ⊑ᵈ st' → internObSpec st' x = some (idx, st')) :
    DagPtrCacheValid st (insertPtrOb c u x idx) :=
  { obOk := fun b xs hb e hmem => by
      dsimp only [insertPtrOb] at hb
      let bSize := if c.obBuckets.size == 0 then 1 else c.obBuckets.size
      let bIdx := u.toNat % bSize
      change arrGet? (arrSet c.obBuckets bIdx (⟨u, x, idx⟩ :: (arrGet? c.obBuckets bIdx).getD [])) b = some xs at hb
      match Nat.decLt bIdx c.obBuckets.size with
      | isFalse hGe =>
        have hNo : arrSet c.obBuckets bIdx (⟨u, x, idx⟩ :: (arrGet? c.obBuckets bIdx).getD []) = c.obBuckets := by
          unfold arrSet; rw [dif_neg hGe]
        rw [hNo] at hb
        exact hC.obOk b xs hb e hmem
      | isTrue hLt =>
        match Nat.decEq b bIdx with
        | isFalse hne =>
          rw [arrGet?_arrSet_ne c.obBuckets bIdx b _ (fun h => hne h.symm)] at hb
          exact hC.obOk b xs hb e hmem
        | isTrue hEq =>
          subst hEq
          rw [arrGet?_arrSet_eq c.obBuckets bIdx _ hLt] at hb
          have hxs : ⟨u, x, idx⟩ :: (arrGet? c.obBuckets bIdx).getD [] = xs := Option.some.inj hb
          rw [← hxs] at hmem
          cases hmem with
          | head => exact hNew
          | tail _ hTail =>
            cases hCur : arrGet? c.obBuckets bIdx with
            | none => rw [hCur] at hTail; cases hTail
            | some cur =>
              rw [hCur] at hTail
              exact hC.obOk bIdx cur hCur e hTail
    morOk := hC.morOk
    prfOk := hC.prfOk }

private def insertPtrMor (c : DagPtrCache) (u : USize) (m : RawMor) (idx : Nat) : DagPtrCache :=
  let bSize := if c.morBuckets.size == 0 then 1 else c.morBuckets.size
  let bIdx := u.toNat % bSize
  { c with morBuckets := arrSet c.morBuckets bIdx (⟨u, m, idx⟩ :: (arrGet? c.morBuckets bIdx).getD []) }

private theorem insertPtrMor_valid {st : DagState} {c : DagPtrCache} {u : USize} {m : RawMor} {idx : Nat}
    (hC : DagPtrCacheValid st c)
    (hNew : ∀ st', DagStateValid st' → st ⊑ᵈ st' → internMorSpec st' m = some (idx, st')) :
    DagPtrCacheValid st (insertPtrMor c u m idx) :=
  { obOk := hC.obOk
    morOk := fun b xs hb e hmem => by
      dsimp only [insertPtrMor] at hb
      let bSize := if c.morBuckets.size == 0 then 1 else c.morBuckets.size
      let bIdx := u.toNat % bSize
      change arrGet? (arrSet c.morBuckets bIdx (⟨u, m, idx⟩ :: (arrGet? c.morBuckets bIdx).getD [])) b = some xs at hb
      match Nat.decLt bIdx c.morBuckets.size with
      | isFalse hGe =>
        have hNo : arrSet c.morBuckets bIdx (⟨u, m, idx⟩ :: (arrGet? c.morBuckets bIdx).getD []) = c.morBuckets := by
          unfold arrSet; rw [dif_neg hGe]
        rw [hNo] at hb
        exact hC.morOk b xs hb e hmem
      | isTrue hLt =>
        match Nat.decEq b bIdx with
        | isFalse hne =>
          rw [arrGet?_arrSet_ne c.morBuckets bIdx b _ (fun h => hne h.symm)] at hb
          exact hC.morOk b xs hb e hmem
        | isTrue hEq =>
          subst hEq
          rw [arrGet?_arrSet_eq c.morBuckets bIdx _ hLt] at hb
          have hxs : ⟨u, m, idx⟩ :: (arrGet? c.morBuckets bIdx).getD [] = xs := Option.some.inj hb
          rw [← hxs] at hmem
          cases hmem with
          | head => exact hNew
          | tail _ hTail =>
            cases hCur : arrGet? c.morBuckets bIdx with
            | none => rw [hCur] at hTail; cases hTail
            | some cur =>
              rw [hCur] at hTail
              exact hC.morOk bIdx cur hCur e hTail
    prfOk := hC.prfOk }

private def insertPtrPrf (c : DagPtrCache) (u : USize) (p : RawProof) (idx : Nat) : DagPtrCache :=
  let bSize := if c.prfBuckets.size == 0 then 1 else c.prfBuckets.size
  let bIdx := u.toNat % bSize
  { c with prfBuckets := arrSet c.prfBuckets bIdx (⟨u, p, idx⟩ :: (arrGet? c.prfBuckets bIdx).getD []) }

private theorem insertPtrPrf_valid {st : DagState} {c : DagPtrCache} {u : USize} {p : RawProof} {idx : Nat}
    (hC : DagPtrCacheValid st c)
    (hNew : ∀ st', DagStateValid st' → st ⊑ᵈ st' → internProofSpec st' p = some (idx, st')) :
    DagPtrCacheValid st (insertPtrPrf c u p idx) :=
  { obOk := hC.obOk
    morOk := hC.morOk
    prfOk := fun b xs hb e hmem => by
      dsimp only [insertPtrPrf] at hb
      let bSize := if c.prfBuckets.size == 0 then 1 else c.prfBuckets.size
      let bIdx := u.toNat % bSize
      change arrGet? (arrSet c.prfBuckets bIdx (⟨u, p, idx⟩ :: (arrGet? c.prfBuckets bIdx).getD [])) b = some xs at hb
      match Nat.decLt bIdx c.prfBuckets.size with
      | isFalse hGe =>
        have hNo : arrSet c.prfBuckets bIdx (⟨u, p, idx⟩ :: (arrGet? c.prfBuckets bIdx).getD []) = c.prfBuckets := by
          unfold arrSet; rw [dif_neg hGe]
        rw [hNo] at hb
        exact hC.prfOk b xs hb e hmem
      | isTrue hLt =>
        match Nat.decEq b bIdx with
        | isFalse hne =>
          rw [arrGet?_arrSet_ne c.prfBuckets bIdx b _ (fun h => hne h.symm)] at hb
          exact hC.prfOk b xs hb e hmem
        | isTrue hEq =>
          subst hEq
          rw [arrGet?_arrSet_eq c.prfBuckets bIdx _ hLt] at hb
          have hxs : ⟨u, p, idx⟩ :: (arrGet? c.prfBuckets bIdx).getD [] = xs := Option.some.inj hb
          rw [← hxs] at hmem
          cases hmem with
          | head => exact hNew
          | tail _ hTail =>
            cases hCur : arrGet? c.prfBuckets bIdx with
            | none => rw [hCur] at hTail; cases hTail
            | some cur =>
              rw [hCur] at hTail
              exact hC.prfOk bIdx cur hCur e hTail }

private inductive DagMark : Type where
  | ob  : USize → RawOb → DagMark
  | mor : USize → RawMor → DagMark
  | prf : USize → RawProof → DagMark

private def markToChild : DagMark → DagChild
  | .ob _ x  => .ob x
  | .mor _ m => .mor m
  | .prf _ p => .prf p

private inductive DagWork : Type where
  | ob  : RawOb → DagWork
  | mor : RawMor → DagWork
  | prf : RawProof → DagWork
  | ret : Nat → DagWork

private def workOfChild : DagChild → DagWork
  | .ob x  => .ob x
  | .mor m => .mor m
  | .prf p => .prf p

private inductive DagCont : Type where
  | frame : List DagChild → List Nat → DagFinish → DagMark → DagCont

private def evalChildSpec (st : DagState) : DagChild → Option (Nat × DagState)
  | .ob x  => internObSpec st x
  | .mor m => internMorSpec st m
  | .prf p => internProofSpec st p

private def evalMarkSpec (st : DagState) : DagMark → Option (Nat × DagState)
  | .ob _ x  => internObSpec st x
  | .mor _ m => internMorSpec st m
  | .prf _ p => internProofSpec st p

private def evalChildrenSpec (st : DagState) : List DagChild → List Nat → DagFinish → Option (Nat × DagState)
  | [], acc, fin => applyFinish fin acc st
  | c :: rest, acc, fin =>
    match evalChildSpec st c with
    | none => none
    | some (idx, st') => evalChildrenSpec st' rest (idx :: acc) fin

private def evalWork (st : DagState) : DagWork → Option (Nat × DagState)
  | .ob x    => internObSpec st x
  | .mor m   => internMorSpec st m
  | .prf p   => internProofSpec st p
  | .ret idx => some (idx, st)

private def evalConts : Option (Nat × DagState) → List DagCont → Option (Nat × DagState)
  | none, _ => none
  | some (idx, st), [] => some (idx, st)
  | some (idx, st), .frame rem acc fin _ :: ks =>
    evalConts (evalChildrenSpec st rem (idx :: acc) fin) ks

private def resToDagCert : Option (Nat × DagState) → Option DagCert
  | none => none
  | some (rootIdx, st) => some { entries := st.entries, root := rootIdx }

private def rawProofToDagSpec (st : DagState) (p : RawProof) : Option DagCert :=
  resToDagCert (internProofSpec st p)

private def insertMark (c : DagPtrCache) : DagMark → Nat → DagPtrCache
  | .ob u x, idx  => insertPtrOb c u x idx
  | .mor u m, idx => insertPtrMor c u m idx
  | .prf u p, idx => insertPtrPrf c u p idx

private theorem insertMark_valid {st : DagState} {c : DagPtrCache} {mark : DagMark} {idx : Nat}
    (hC : DagPtrCacheValid st c)
    (hNew : ∀ st', DagStateValid st' → st ⊑ᵈ st' → evalMarkSpec st' mark = some (idx, st')) :
    DagPtrCacheValid st (insertMark c mark idx) := by
  cases mark with
  | ob u x => exact insertPtrOb_valid hC hNew
  | mor u m => exact insertPtrMor_valid hC hNew
  | prf u p => exact insertPtrPrf_valid hC hNew

private def FramesOk (st : DagState) (cur : DagChild) : List DagCont → Prop
  | [] => True
  | .frame rem acc fin mark :: ks =>
    (∀ st', DagStateValid st' → st ⊑ᵈ st' →
      evalChildrenSpec st' (cur :: rem) acc fin = evalMarkSpec st' mark) ∧
    FramesOk st (markToChild mark) ks

private theorem FramesOk_mono {st st' : DagState} (hExt : st ⊑ᵈ st') :
    ∀ {cur : DagChild} {ks : List DagCont},
      FramesOk st cur ks → FramesOk st' cur ks
  | _, [], _ => trivial
  | _, .frame _ _ _ _ :: _, ⟨hHead, hTail⟩ =>
    ⟨fun s hVs hExts => hHead s hVs (hExt.trans hExts), FramesOk_mono hExt hTail⟩

private def RetOk (st : DagState) (idx : Nat) : List DagCont → Prop
  | [] => True
  | .frame rem acc fin mark :: ks =>
    (∀ st', DagStateValid st' → st ⊑ᵈ st' →
      evalChildrenSpec st' rem (idx :: acc) fin = evalMarkSpec st' mark) ∧
    FramesOk st (markToChild mark) ks

private theorem evalConts_none : ∀ (ks : List DagCont), evalConts none ks = none
  | [] => rfl
  | .frame _ _ _ _ :: _ => rfl

private theorem evalConts_push_frame (st : DagState) (c1 : DagChild) (rest : List DagChild)
    (acc : List Nat) (fin : DagFinish) (mark : DagMark) (ks : List DagCont) :
    evalConts (evalChildSpec st c1) (.frame rest acc fin mark :: ks) =
      evalConts (evalChildrenSpec st (c1 :: rest) acc fin) ks := by
  dsimp only [evalChildrenSpec]
  cases evalChildSpec st c1 with
  | none => exact (evalConts_none ks).symm
  | some p => cases p; rfl

private theorem evalConts_pop_ret (st : DagState) (idx : Nat) (rem : List DagChild)
    (acc : List Nat) (fin : DagFinish) (mark : DagMark) (ks : List DagCont) :
    evalConts (some (idx, st)) (.frame rem acc fin mark :: ks) =
      evalConts (evalChildrenSpec st rem (idx :: acc) fin) ks := rfl

private def DecompOb (st : DagState) (x : RawOb) : Type :=
  Sum
    (Σ (idx : Nat) (st' : DagState),
      PLift (internObSpec st x = some (idx, st') ∧ DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → internObSpec st'' x = some (idx, st''))))
    (Σ (c1 : DagChild) (rest : List DagChild) (fin : DagFinish),
      PLift (∀ s, evalChildrenSpec s (c1 :: rest) [] fin = internObSpec s x))

private def decomposeOb (st : DagState) (hV : DagStateValid st) : (x : RawOb) → DecompOb st x
  | .top =>
    match hr : internTop st with
    | (idx, st') =>
      have ⟨hV', hExt, hIdem⟩ := finishSome hV hr internTop_ok
      .inl ⟨idx, st', ⟨⟨congrArg some hr, hV', hExt, hIdem⟩⟩⟩
  | .nat =>
    match hr : internNat st with
    | (idx, st') =>
      have ⟨hV', hExt, hIdem⟩ := finishSome hV hr internNat_ok
      .inl ⟨idx, st', ⟨⟨congrArg some hr, hV', hExt, hIdem⟩⟩⟩
  | .omega =>
    match hr : internOmega st with
    | (idx, st') =>
      have ⟨hV', hExt, hIdem⟩ := finishSome hV hr internOmega_ok
      .inl ⟨idx, st', ⟨⟨congrArg some hr, hV', hExt, hIdem⟩⟩⟩
  | .exp Y X => .inr ⟨.ob Y, [.ob X], .exp, ⟨fun _ => rfl⟩⟩
  | .fib _ _ _ f g => .inr ⟨.mor f, [.mor g], .fibOb, ⟨fun _ => rfl⟩⟩

private def DecompMor (st : DagState) (m : RawMor) : Type :=
  Sum
    (Σ (idx : Nat) (st' : DagState),
      PLift (internMorSpec st m = some (idx, st') ∧ DagStateValid st' ∧ st ⊑ᵈ st' ∧
        (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → internMorSpec st'' m = some (idx, st''))))
    (Σ (c1 : DagChild) (rest : List DagChild) (fin : DagFinish),
      PLift (∀ s, evalChildrenSpec s (c1 :: rest) [] fin = internMorSpec s m))

private def decomposeMor (st : DagState) (hV : DagStateValid st) : (m : RawMor) → DecompMor st m
  | .zero =>
    match hr : internZero st with
    | (idx, st') =>
      have ⟨hV', hExt, hIdem⟩ := finishSome hV hr internZero_ok
      .inl ⟨idx, st', ⟨⟨congrArg some hr, hV', hExt, hIdem⟩⟩⟩
  | .suc =>
    match hr : internSuc st with
    | (idx, st') =>
      have ⟨hV', hExt, hIdem⟩ := finishSome hV hr internSuc_ok
      .inl ⟨idx, st', ⟨⟨congrArg some hr, hV', hExt, hIdem⟩⟩⟩
  | .true =>
    match hr : internTrue st with
    | (idx, st') =>
      have ⟨hV', hExt, hIdem⟩ := finishSome hV hr internTrue_ok
      .inl ⟨idx, st', ⟨⟨congrArg some hr, hV', hExt, hIdem⟩⟩⟩
  | .id X => .inr ⟨.ob X, [], .id, ⟨fun _ => rfl⟩⟩
  | .comp _ _ _ f g => .inr ⟨.mor f, [.mor g], .comp, ⟨fun _ => rfl⟩⟩
  | .bang X => .inr ⟨.ob X, [], .bang, ⟨fun _ => rfl⟩⟩
  | .pi1 _ _ _ f g => .inr ⟨.mor f, [.mor g], .pi1, ⟨fun _ => rfl⟩⟩
  | .pi2 _ _ _ f g => .inr ⟨.mor f, [.mor g], .pi2, ⟨fun _ => rfl⟩⟩
  | .fib _ _ _ _ f g u v p =>
    .inr ⟨.mor f, [.mor g, .mor u, .mor v, .prf p], .fibMor, ⟨fun _ => rfl⟩⟩
  | .eval X Y => .inr ⟨.ob X, [.ob Y], .eval, ⟨fun _ => rfl⟩⟩
  | .curry _ _ _ f => .inr ⟨.mor f, [], .curry, ⟨fun _ => rfl⟩⟩
  | .natRec _ z s => .inr ⟨.mor z, [.mor s], .natRec, ⟨fun _ => rfl⟩⟩
  | .chi _ _ f m => .inr ⟨.mor f, [.prf m], .chi, ⟨fun _ => rfl⟩⟩
  | .omega _ _ f m => .inr ⟨.mor f, [.prf m], .omegaMor, ⟨fun _ => rfl⟩⟩
  | .im _ _ p => .inr ⟨.mor p, [], .im, ⟨fun _ => rfl⟩⟩
  | .imDescParam _ _ _ _ pr f hResp =>
    .inr ⟨.mor pr, [.mor f, .prf hResp], .imDescParam, ⟨fun _ => rfl⟩⟩

private def DecompPrf (p : RawProof) : Type :=
  Sum
    (PLift (∀ s, internProofSpec s p = none))
    (Σ (c1 : DagChild) (rest : List DagChild) (fin : DagFinish),
      PLift (∀ s, evalChildrenSpec s (c1 :: rest) [] fin = internProofSpec s p))

private def decomposePrf : (p : RawProof) → DecompPrf p
  | .acNat _ _ _ _ => .inl ⟨fun _ => rfl⟩
  | .refl _ _ f => .inr ⟨.mor f, [], .refl, ⟨fun _ => rfl⟩⟩
  | .sym _ _ _ _ p => .inr ⟨.prf p, [], .sym, ⟨fun _ => rfl⟩⟩
  | .trans _ _ _ _ _ p q => .inr ⟨.prf p, [.prf q], .trans, ⟨fun _ => rfl⟩⟩
  | .cong _ _ _ _ _ _ _ p q => .inr ⟨.prf p, [.prf q], .cong, ⟨fun _ => rfl⟩⟩
  | .ass _ _ _ _ f g h => .inr ⟨.mor f, [.mor g, .mor h], .ass, ⟨fun _ => rfl⟩⟩
  | .leftId _ _ f => .inr ⟨.mor f, [], .leftId, ⟨fun _ => rfl⟩⟩
  | .rightId _ _ f => .inr ⟨.mor f, [], .rightId, ⟨fun _ => rfl⟩⟩
  | .term _ f g => .inr ⟨.mor f, [.mor g], .term, ⟨fun _ => rfl⟩⟩
  | .pi1Pi2 _ _ _ f g => .inr ⟨.mor f, [.mor g], .pi1Pi2, ⟨fun _ => rfl⟩⟩
  | .fib1 _ _ _ _ _ _ _ _ p => .inr ⟨.prf p, [], .fib1, ⟨fun _ => rfl⟩⟩
  | .fib2 _ _ _ _ _ _ _ _ p => .inr ⟨.prf p, [], .fib2, ⟨fun _ => rfl⟩⟩
  | .fibUnique _ _ _ _ _ _ _ _ p₁ p₂ => .inr ⟨.prf p₁, [.prf p₂], .fibUnique, ⟨fun _ => rfl⟩⟩
  | .curryEval _ _ _ f q => .inr ⟨.mor f, [.prf q], .curryEval, ⟨fun _ => rfl⟩⟩
  | .curryUnique _ _ _ f g q p =>
    .inr ⟨.mor f, [.mor g, .prf q, .prf p], .curryUnique, ⟨fun _ => rfl⟩⟩
  | .recZ _ z s => .inr ⟨.mor z, [.mor s], .recZ, ⟨fun _ => rfl⟩⟩
  | .recS _ z s => .inr ⟨.mor z, [.mor s], .recS, ⟨fun _ => rfl⟩⟩
  | .recUnique _ z s f pz ps =>
    .inr ⟨.mor z, [.mor s, .mor f, .prf pz, .prf ps], .recUnique, ⟨fun _ => rfl⟩⟩
  | .chiComm _ _ f m => .inr ⟨.mor f, [.prf m], .chiComm, ⟨fun _ => rfl⟩⟩
  | .omegaFactor _ _ f m => .inr ⟨.mor f, [.prf m], .omegaFactor, ⟨fun _ => rfl⟩⟩
  | .chiUnique _ f g u v p₁ p₂ =>
    .inr ⟨.mor f, [.mor g, .mor u, .mor v, .prf p₁, .prf p₂], .chiUnique, ⟨fun _ => rfl⟩⟩
  | .imIntro _ _ p => .inr ⟨.mor p, [], .imIntro, ⟨fun _ => rfl⟩⟩
  | .imElim _ _ p ψ h => .inr ⟨.mor p, [.mor ψ, .prf h], .imElim, ⟨fun _ => rfl⟩⟩
  | .imElimParam _ _ _ p ρ h => .inr ⟨.mor p, [.mor ρ, .prf h], .imElimParam, ⟨fun _ => rfl⟩⟩
  | .imDescParamBeta _ _ _ _ p f hResp =>
    .inr ⟨.mor p, [.mor f, .prf hResp], .imDescParamBeta, ⟨fun _ => rfl⟩⟩
  | .diagElim _ _ m t u h => .inr ⟨.mor t, [.mor u, .prf m, .prf h], .diagElim, ⟨fun _ => rfl⟩⟩

private theorem evalChildSpec_workOfChild (st : DagState) (c : DagChild) :
    evalWork st (workOfChild c) = evalChildSpec st c := by
  cases c <;> rfl

private def stepRet {st : DagState} {idx : Nat} {rem : List DagChild}
    {acc : List Nat} {fin : DagFinish} {mark : DagMark} {ks : List DagCont}
    (hRet : RetOk st idx (.frame rem acc fin mark :: ks)) :
    match rem with
    | cNext :: rem' =>
      PLift (evalConts (evalWork st (workOfChild cNext)) (.frame rem' (idx :: acc) fin mark :: ks) =
        evalConts (some (idx, st)) (.frame (cNext :: rem') acc fin mark :: ks)) ×
      PLift (FramesOk st cNext (.frame rem' (idx :: acc) fin mark :: ks))
    | [] =>
      PLift (evalConts (applyFinish fin (idx :: acc) st) ks =
        evalConts (some (idx, st)) (.frame [] acc fin mark :: ks)) ×
      PLift (∀ st' resIdx, DagStateValid st → applyFinish fin (idx :: acc) st = some (resIdx, st') →
        DagStateValid st' ∧ st ⊑ᵈ st' ∧ RetOk st' resIdx ks ∧
          (∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → evalMarkSpec st'' mark = some (resIdx, st''))) :=
  match rem with
  | cNext :: rem' =>
    ⟨⟨by rw [evalChildSpec_workOfChild]; exact evalConts_push_frame st cNext rem' (idx :: acc) fin mark ks⟩,
     ⟨⟨hRet.1, hRet.2⟩⟩⟩
  | [] =>
    ⟨⟨rfl⟩,
     ⟨fun st' resIdx hV hApp =>
        let ⟨hV', hExt, hIdem⟩ := applyFinish_props hV hApp
        ⟨hV', hExt,
          (match ks, hRet.2 with
           | [], _ => trivial
           | .frame r2 a2 f2 m2 :: ks2, ⟨hHead2, hTail2⟩ =>
             ⟨fun st'' hV'' hExt'' => by
                have hM : evalMarkSpec st'' mark = some (resIdx, st'') := by
                  rw [← hRet.1 st'' hV'' (hExt.trans hExt'')]
                  exact hIdem st'' hV'' hExt''
                have hTop := hHead2 st'' hV'' (hExt.trans hExt'')
                dsimp only [evalChildrenSpec] at hTop
                cases mark with
                | ob _ x =>
                  change (match internObSpec st'' x with | none => none | some (i, s) => evalChildrenSpec s r2 (i :: a2) f2) = evalMarkSpec st'' m2 at hTop
                  change internObSpec st'' x = some (resIdx, st'') at hM
                  rw [hM] at hTop
                  exact hTop
                | mor _ m =>
                  change (match internMorSpec st'' m with | none => none | some (i, s) => evalChildrenSpec s r2 (i :: a2) f2) = evalMarkSpec st'' m2 at hTop
                  change internMorSpec st'' m = some (resIdx, st'') at hM
                  rw [hM] at hTop
                  exact hTop
                | prf _ p =>
                  change (match internProofSpec st'' p with | none => none | some (i, s) => evalChildrenSpec s r2 (i :: a2) f2) = evalMarkSpec st'' m2 at hTop
                  change internProofSpec st'' p = some (resIdx, st'') at hM
                  rw [hM] at hTop
                  exact hTop,
              FramesOk_mono hExt hTail2⟩),
          fun st'' hV'' hExt'' => by
            rw [← hRet.1 st'' hV'' (hExt.trans hExt'')]
            exact hIdem st'' hV'' hExt''⟩⟩⟩

private theorem dagSubUnique {R : Option DagCert → Prop}
    (hU : ∀ a b, R a → R b → a = b) (x y : { o : Option DagCert // R o }) : x = y :=
  match x, y with
  | ⟨a, ha⟩, ⟨b, hb⟩ => by have h := hU a b ha hb; cases h; rfl

private theorem option_getD_mem_some {α : Type} {e : α} :
    ∀ {o : Option (List α)}, e ∈ o.getD [] → o = some (o.getD [])
  | some _, _ => rfl
  | none, h => by cases h

private theorem retFromChild {st' : DagState} {idx : Nat} {cCur : DagChild}
    (hExt : ∀ st'', DagStateValid st'' → st' ⊑ᵈ st'' → evalChildSpec st'' cCur = some (idx, st'')) :
    ∀ {ks : List DagCont} {st : DagState}, st ⊑ᵈ st' → FramesOk st cCur ks → RetOk st' idx ks
  | [], _, _, _ => trivial
  | .frame rem acc fin mark :: ks', _, hExt0, ⟨hHead, hTail⟩ =>
    ⟨fun st'' hV'' hExt'' => by
      have hOld := hHead st'' hV'' (hExt0.trans hExt'')
      dsimp only [evalChildrenSpec] at hOld
      rw [hExt st'' hV'' hExt''] at hOld
      exact hOld,
     FramesOk_mono hExt0 hTail⟩

private def dagLoop {R : Option DagCert → Prop} (hU : ∀ a b, R a → R b → a = b) :
    Nat → (st : DagState) → DagStateValid st → (c : DagPtrCache) → DagPtrCacheValid st c →
    (w : DagWork) → (ks : List DagCont) →
    (match w with
     | .ob x    => FramesOk st (.ob x) ks
     | .mor m   => FramesOk st (.mor m) ks
     | .prf p   => FramesOk st (.prf p) ks
     | .ret idx => RetOk st idx ks) →
    R (resToDagCert (evalConts (evalWork st w) ks)) →
    { o : Option DagCert // R o }
  | 0, st, _, _, _, w, ks, _, hR => ⟨resToDagCert (evalConts (evalWork st w) ks), hR⟩
  | _ + 1, st, _, _, _, .ret idx, [], _, hR =>
    ⟨some { entries := st.entries, root := idx }, hR⟩
  | fuel + 1, st, hV, c, hC, .ret idx, .frame (cNext :: rem') acc fin mark :: ks, hW, hR =>
    match stepRet hW with
    | ⟨⟨hEq⟩, ⟨hFrame⟩⟩ =>
      match cNext, hEq, hFrame with
      | .ob x, hEq, hFrame =>
        dagLoop hU fuel st hV c hC (.ob x) (.frame rem' (idx :: acc) fin mark :: ks) hFrame (hEq.symm ▸ hR)
      | .mor m, hEq, hFrame =>
        dagLoop hU fuel st hV c hC (.mor m) (.frame rem' (idx :: acc) fin mark :: ks) hFrame (hEq.symm ▸ hR)
      | .prf p, hEq, hFrame =>
        dagLoop hU fuel st hV c hC (.prf p) (.frame rem' (idx :: acc) fin mark :: ks) hFrame (hEq.symm ▸ hR)
  | fuel + 1, st, hV, c, hC, .ret idx, .frame [] acc fin mark :: ks, hW, hR =>
    match stepRet hW with
    | ⟨⟨hEq⟩, ⟨hProps⟩⟩ =>
      match hApp : applyFinish fin (idx :: acc) st with
      | none =>
        ⟨none, by
          have hNone : evalConts (applyFinish fin (idx :: acc) st) ks = none := by
            rw [hApp]; exact evalConts_none ks
          change R (resToDagCert (evalConts (some (idx, st)) (.frame [] acc fin mark :: ks))) at hR
          rw [← hEq, hNone] at hR
          exact hR⟩
      | some (resIdx, st') =>
        let ⟨hV', hExt, hRet', hMarkOk⟩ := hProps st' resIdx hV hApp
        let c' := insertMark c mark resIdx
        have hC' : DagPtrCacheValid st' c' :=
          insertMark_valid (DagPtrCacheValid_mono hExt hC) hMarkOk
        have hR' : R (resToDagCert (evalConts (evalWork st' (.ret resIdx)) ks)) := by
          have hStep : evalConts (some (idx, st)) (.frame [] acc fin mark :: ks) =
              evalConts (evalWork st' (.ret resIdx)) ks := by
            rw [← hEq, hApp]; rfl
          exact hStep ▸ hR
        dagLoop hU fuel st' hV' c' hC' (.ret resIdx) ks hRet' hR'
  | fuel + 1, st, hV, c, hC, .ob x, ks, hW, hR =>
    withPtrAddr x (fun u =>
      let bSize := if c.obBuckets.size == 0 then 1 else c.obBuckets.size
      let bucket := (arrGet? c.obBuckets (u.toNat % bSize)).getD []
      match hHit : lookupPtrOb u x bucket with
      | some idx =>
        have hOk : ∀ st', DagStateValid st' → st ⊑ᵈ st' →
            evalChildSpec st' (.ob x) = some (idx, st') := by
          intro st' hV' hExt'
          rcases lookupPtrOb_sound hHit with ⟨e, hMem, hObEq, hIdxEq⟩
          have hBkt := option_getD_mem_some hMem
          rw [← hObEq, ← hIdxEq]
          exact hC.obOk (u.toNat % bSize) bucket hBkt e hMem st' hV' hExt'
        have hRet : RetOk st idx ks :=
          retFromChild hOk (DagStateExtends.refl st) hW
        have hSpec : evalWork st (.ob x) = evalWork st (.ret idx) :=
          hOk st hV (DagStateExtends.refl st)
        dagLoop hU fuel st hV c hC (.ret idx) ks hRet (hSpec ▸ hR)
      | none =>
        match decomposeOb st hV x with
        | .inl ⟨idx, st', ⟨⟨hSpecOb, hV', hExt', hIdem'⟩⟩⟩ =>
          have hC' : DagPtrCacheValid st' c := DagPtrCacheValid_mono hExt' hC
          have hRet : RetOk st' idx ks :=
            retFromChild (cCur := .ob x) hIdem' hExt' hW
          have hSpec : evalWork st (.ob x) = evalWork st' (.ret idx) := hSpecOb
          dagLoop hU fuel st' hV' c hC' (.ret idx) ks hRet (hSpec ▸ hR)
        | .inr ⟨c1, rest, fin, ⟨hEq⟩⟩ =>
          let ks' := DagCont.frame rest [] fin (.ob u x) :: ks
          have hEqStep : evalConts (evalWork st (workOfChild c1)) ks' =
              evalConts (evalWork st (.ob x)) ks := by
            rw [evalChildSpec_workOfChild, evalConts_push_frame, hEq]
            rfl
          have hR' : R (resToDagCert (evalConts (evalWork st (workOfChild c1)) ks')) :=
            hEqStep.symm ▸ hR
          have hFrame : FramesOk st c1 ks' := ⟨fun st' _ _ => hEq st', hW⟩
          match c1, hFrame, hR' with
          | .ob x1, hF, hR1 => dagLoop hU fuel st hV c hC (.ob x1) ks' hF hR1
          | .mor m1, hF, hR1 => dagLoop hU fuel st hV c hC (.mor m1) ks' hF hR1
          | .prf p1, hF, hR1 => dagLoop hU fuel st hV c hC (.prf p1) ks' hF hR1)
      (fun _ _ => dagSubUnique hU _ _)
  | fuel + 1, st, hV, c, hC, .mor m, ks, hW, hR =>
    withPtrAddr m (fun u =>
      let bSize := if c.morBuckets.size == 0 then 1 else c.morBuckets.size
      let bucket := (arrGet? c.morBuckets (u.toNat % bSize)).getD []
      match hHit : lookupPtrMor u m bucket with
      | some idx =>
        have hOk : ∀ st', DagStateValid st' → st ⊑ᵈ st' →
            evalChildSpec st' (.mor m) = some (idx, st') := by
          intro st' hV' hExt'
          rcases lookupPtrMor_sound hHit with ⟨e, hMem, hMorEq, hIdxEq⟩
          have hBkt := option_getD_mem_some hMem
          rw [← hMorEq, ← hIdxEq]
          exact hC.morOk (u.toNat % bSize) bucket hBkt e hMem st' hV' hExt'
        have hRet : RetOk st idx ks :=
          retFromChild hOk (DagStateExtends.refl st) hW
        have hSpec : evalWork st (.mor m) = evalWork st (.ret idx) :=
          hOk st hV (DagStateExtends.refl st)
        dagLoop hU fuel st hV c hC (.ret idx) ks hRet (hSpec ▸ hR)
      | none =>
        match decomposeMor st hV m with
        | .inl ⟨idx, st', ⟨⟨hSpecMor, hV', hExt', hIdem'⟩⟩⟩ =>
          have hC' : DagPtrCacheValid st' c := DagPtrCacheValid_mono hExt' hC
          have hRet : RetOk st' idx ks :=
            retFromChild (cCur := .mor m) hIdem' hExt' hW
          have hSpec : evalWork st (.mor m) = evalWork st' (.ret idx) := hSpecMor
          dagLoop hU fuel st' hV' c hC' (.ret idx) ks hRet (hSpec ▸ hR)
        | .inr ⟨c1, rest, fin, ⟨hEq⟩⟩ =>
          let ks' := DagCont.frame rest [] fin (.mor u m) :: ks
          have hEqStep : evalConts (evalWork st (workOfChild c1)) ks' =
              evalConts (evalWork st (.mor m)) ks := by
            rw [evalChildSpec_workOfChild, evalConts_push_frame, hEq]
            rfl
          have hR' : R (resToDagCert (evalConts (evalWork st (workOfChild c1)) ks')) :=
            hEqStep.symm ▸ hR
          have hFrame : FramesOk st c1 ks' := ⟨fun st' _ _ => hEq st', hW⟩
          match c1, hFrame, hR' with
          | .ob x1, hF, hR1 => dagLoop hU fuel st hV c hC (.ob x1) ks' hF hR1
          | .mor m1, hF, hR1 => dagLoop hU fuel st hV c hC (.mor m1) ks' hF hR1
          | .prf p1, hF, hR1 => dagLoop hU fuel st hV c hC (.prf p1) ks' hF hR1)
      (fun _ _ => dagSubUnique hU _ _)
  | fuel + 1, st, hV, c, hC, .prf p, ks, hW, hR =>
    withPtrAddr p (fun u =>
      let bSize := if c.prfBuckets.size == 0 then 1 else c.prfBuckets.size
      let bucket := (arrGet? c.prfBuckets (u.toNat % bSize)).getD []
      match hHit : lookupPtrPrf u p bucket with
      | some idx =>
        have hOk : ∀ st', DagStateValid st' → st ⊑ᵈ st' →
            evalChildSpec st' (.prf p) = some (idx, st') := by
          intro st' hV' hExt'
          rcases lookupPtrPrf_sound hHit with ⟨e, hMem, hPrfEq, hIdxEq⟩
          have hBkt := option_getD_mem_some hMem
          rw [← hPrfEq, ← hIdxEq]
          exact hC.prfOk (u.toNat % bSize) bucket hBkt e hMem st' hV' hExt'
        have hRet : RetOk st idx ks :=
          retFromChild hOk (DagStateExtends.refl st) hW
        have hSpec : evalWork st (.prf p) = evalWork st (.ret idx) :=
          hOk st hV (DagStateExtends.refl st)
        dagLoop hU fuel st hV c hC (.ret idx) ks hRet (hSpec ▸ hR)
      | none =>
        match decomposePrf p with
        | .inl ⟨hNone⟩ =>
          ⟨none, by
            have hp : evalWork st (.prf p) = none := hNone st
            have hEvalNone : evalConts (evalWork st (.prf p)) ks = none := by
              rw [hp]; exact evalConts_none ks
            change R (resToDagCert (evalConts (evalWork st (.prf p)) ks)) at hR
            rw [hEvalNone] at hR
            exact hR⟩
        | .inr ⟨c1, rest, fin, ⟨hEq⟩⟩ =>
          let ks' := DagCont.frame rest [] fin (.prf u p) :: ks
          have hEqStep : evalConts (evalWork st (workOfChild c1)) ks' =
              evalConts (evalWork st (.prf p)) ks := by
            rw [evalChildSpec_workOfChild, evalConts_push_frame, hEq]
            rfl
          have hR' : R (resToDagCert (evalConts (evalWork st (workOfChild c1)) ks')) :=
            hEqStep.symm ▸ hR
          have hFrame : FramesOk st c1 ks' := ⟨fun st' _ _ => hEq st', hW⟩
          match c1, hFrame, hR' with
          | .ob x1, hF, hR1 => dagLoop hU fuel st hV c hC (.ob x1) ks' hF hR1
          | .mor m1, hF, hR1 => dagLoop hU fuel st hV c hC (.mor m1) ks' hF hR1
          | .prf p1, hF, hR1 => dagLoop hU fuel st hV c hC (.prf p1) ks' hF hR1)
      (fun _ _ => dagSubUnique hU _ _)

private def dagVal {R : Option DagCert → Prop} (s : { o : Option DagCert // R o }) : Option DagCert :=
  s.1

private def evalConts_root (opt : Option (Nat × DagState)) :
    evalConts opt [] = opt := by
  cases opt with
  | none => rfl
  | some p => cases p; rfl

private def runRawProofToDag (fuel : Nat) (st : DagState) (hV : DagStateValid st)
    (c : DagPtrCache) (hC : DagPtrCacheValid st c) (p : RawProof) :
    { o : Option DagCert // o = rawProofToDagSpec st p } :=
  dagLoop (R := fun o => o = rawProofToDagSpec st p) (fun _ _ ha hb => ha.trans hb.symm)
    fuel st hV c hC (.prf p) [] trivial (by rw [evalConts_root]; rfl)

/-- Pointer-cached serializer: deduplicates a `RawProof` into a compact `DagCert` by structural
    hash-consing (`seqIntern`) using a tail-recursive explicit-continuation machine (`runRawProofToDag`,
    `100_000_000`-step budget) paired with Lean 4 core's safe zero-axiom `withPtrAddr` +
    `withPtrEq` pointer primitives (whose invariants are kernel-checked within Lean's
    compiler/runtime trust boundary) and a fixed-bucket pointer cache (`DagPtrCache`: `1,024` object
    buckets and `16,384` morphism/proof buckets with linear bucket-list scans, unlike the resizing
    structural table). Within budget, shared heap subnodes are not re-traversed (subject to
    pointer-cache bucket load); distinct allocations fall back to structural hash-consing, and
    budget exhaustion falls back to the recursive reference specification `rawProofToDagSpec`
    (preserving exactness without an unconditional `O(1)` native-stack bound for the whole public
    entry point). For natively shared DAG construction without building a `RawProof` first,
    `DagBuilder` remains available. -/
def rawProofToDag (p : RawProof) : Option DagCert :=
  dagVal (runRawProofToDag 100000000 emptyDagState emptyDagState_valid
    emptyDagPtrCache (emptyDagPtrCache_valid emptyDagState) p)


-- ============================================================
-- Section 7: Zero-Axiom DAG Builder & Linear DAG-Native Verifiers
-- ============================================================

structure DagObId : Type where
  idx : Nat
  deriving Repr, DecidableEq

structure DagMorId : Type where
  idx : Nat
  deriving Repr, DecidableEq

structure DagProofId : Type where
  idx : Nat
  deriving Repr, DecidableEq

structure DagEndpointSpec : Type where
  entries : Array DagEntry
  domId   : Nat
  codId   : Nat
  lhsId   : Nat
  rhsId   : Nat
  deriving Repr

structure DagBuilder : Type where
  private mk ::
  private state : DagState

namespace DagBuilder

def empty : DagBuilder := ⟨emptyDagState⟩

def size (b : DagBuilder) : Nat := b.state.entries.size

def toDagCert (b : DagBuilder) (root : DagProofId) : DagCert :=
  { entries := b.state.entries, root := root.idx }

def toEndpointSpec (b : DagBuilder) (dom cod : DagObId) (lhs rhs : DagMorId) : DagEndpointSpec :=
  { entries := b.state.entries, domId := dom.idx, codId := cod.idx, lhsId := lhs.idx, rhsId := rhs.idx }

def obTop (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internTop b.state; (⟨i⟩, ⟨st'⟩)

def obNat (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internNat b.state; (⟨i⟩, ⟨st'⟩)

def obOmega (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internOmega b.state; (⟨i⟩, ⟨st'⟩)

def obExp (y x : DagObId) (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internExp y.idx x.idx b.state; (⟨i⟩, ⟨st'⟩)

def obFib (x y s : DagObId) (f g : DagMorId) (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internFibOb x.idx y.idx s.idx f.idx g.idx b.state; (⟨i⟩, ⟨st'⟩)

def obProd (x y : DagObId) (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internProd x.idx y.idx b.state; (⟨i⟩, ⟨st'⟩)

def obImComp (e bOb : DagObId) (p : DagMorId) (b : DagBuilder) : DagObId × DagBuilder :=
  let (i, st') := internImComp e.idx bOb.idx p.idx b.state; (⟨i⟩, ⟨st'⟩)

def morId (x : DagObId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internId x.idx b.state; (⟨i⟩, ⟨st'⟩)

def morComp (x y z : DagObId) (f g : DagMorId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internComp x.idx y.idx z.idx f.idx g.idx b.state; (⟨i⟩, ⟨st'⟩)

def morBang (x : DagObId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internBang x.idx b.state; (⟨i⟩, ⟨st'⟩)

def morPi1 (x y s : DagObId) (f g : DagMorId) (fibOb : DagObId) (b : DagBuilder) :
    DagMorId × DagBuilder :=
  let (i, st') := internPi1 x.idx y.idx s.idx f.idx g.idx fibOb.idx b.state; (⟨i⟩, ⟨st'⟩)

def morPi2 (x y s : DagObId) (f g : DagMorId) (fibOb : DagObId) (b : DagBuilder) :
    DagMorId × DagBuilder :=
  let (i, st') := internPi2 x.idx y.idx s.idx f.idx g.idx fibOb.idx b.state; (⟨i⟩, ⟨st'⟩)

def morFib (x y s z : DagObId) (f g u v : DagMorId) (p : DagProofId) (fibOb : DagObId)
    (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internFibMor x.idx y.idx s.idx z.idx f.idx g.idx u.idx v.idx p.idx fibOb.idx b.state
  (⟨i⟩, ⟨st'⟩)

def morPair (z x y : DagObId) (u v : DagMorId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internPair z.idx x.idx y.idx u.idx v.idx b.state; (⟨i⟩, ⟨st'⟩)

def morEval (x y prodExpX : DagObId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internEval x.idx y.idx prodExpX.idx b.state; (⟨i⟩, ⟨st'⟩)

def morCurry (x y z : DagObId) (f : DagMorId) (expYX : DagObId) (b : DagBuilder) :
    DagMorId × DagBuilder :=
  let (i, st') := internCurry x.idx y.idx z.idx f.idx expYX.idx b.state; (⟨i⟩, ⟨st'⟩)

def morZero (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internZero b.state; (⟨i⟩, ⟨st'⟩)

def morSuc (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internSuc b.state; (⟨i⟩, ⟨st'⟩)

def morNatRec (x : DagObId) (z s : DagMorId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internNatRec x.idx z.idx s.idx b.state; (⟨i⟩, ⟨st'⟩)

def morTrue (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internTrue b.state; (⟨i⟩, ⟨st'⟩)

def morChi (x y : DagObId) (f : DagMorId) (m : DagProofId) (b : DagBuilder) :
    DagMorId × DagBuilder :=
  let (i, st') := internChi x.idx y.idx f.idx m.idx b.state; (⟨i⟩, ⟨st'⟩)

def morOmega (x y : DagObId) (f : DagMorId) (m : DagProofId) (fibDom : DagObId)
    (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internOmegaMor x.idx y.idx f.idx m.idx fibDom.idx b.state; (⟨i⟩, ⟨st'⟩)

def morIm (e bOb : DagObId) (p : DagMorId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internIm e.idx bOb.idx p.idx b.state; (⟨i⟩, ⟨st'⟩)

def morImLift (e bOb : DagObId) (p : DagMorId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internImLift e.idx bOb.idx p.idx b.state; (⟨i⟩, ⟨st'⟩)

def morImDescParam (p e bOb z : DagObId) (pr f : DagMorId) (h : DagProofId)
    (prodImComp : DagObId) (b : DagBuilder) : DagMorId × DagBuilder :=
  let (i, st') := internImDescParam p.idx e.idx bOb.idx z.idx pr.idx f.idx h.idx prodImComp.idx b.state
  (⟨i⟩, ⟨st'⟩)

def proofNode (dom cod : DagObId) (lhs rhs : DagMorId) (rule : DagProofRule)
    (b : DagBuilder) : DagProofId × DagBuilder :=
  let (i, st') := internProofNode dom.idx cod.idx lhs.idx rhs.idx rule b.state; (⟨i⟩, ⟨st'⟩)

def proofRefl (dom cod : DagObId) (f : DagMorId) (b : DagBuilder) : DagProofId × DagBuilder :=
  b.proofNode dom cod f f (.refl f.idx)

def proofSym (dom cod : DagObId) (lhs rhs : DagMorId) (p : DagProofId)
    (b : DagBuilder) : DagProofId × DagBuilder :=
  b.proofNode dom cod rhs lhs (.sym p.idx)

def proofTrans (dom cod : DagObId) (f _g h : DagMorId) (p q : DagProofId)
    (b : DagBuilder) : DagProofId × DagBuilder :=
  b.proofNode dom cod f h (.trans p.idx q.idx)

def proofCong (x z : DagObId) (lhs rhs : DagMorId) (p q : DagProofId)
    (b : DagBuilder) : DagProofId × DagBuilder :=
  b.proofNode x z lhs rhs (.cong p.idx q.idx)

def proofAss (x u : DagObId) (f g h lhs rhs : DagMorId) (b : DagBuilder) :
    DagProofId × DagBuilder :=
  b.proofNode x u lhs rhs (.ass f.idx g.idx h.idx)

def proofLeftId (x y : DagObId) (lhs f : DagMorId) (b : DagBuilder) : DagProofId × DagBuilder :=
  b.proofNode x y lhs f (.leftId f.idx)

def proofRightId (x y : DagObId) (lhs f : DagMorId) (b : DagBuilder) : DagProofId × DagBuilder :=
  b.proofNode x y lhs f (.rightId f.idx)

def proofTerm (z : DagObId) (f g : DagMorId) (b : DagBuilder) : DagProofId × DagBuilder :=
  let (i, st') := internTerm z.idx f.idx g.idx b.state; (⟨i⟩, ⟨st'⟩)

def proofImIntro (e bOb : DagObId) (p : DagMorId) (b : DagBuilder) : DagProofId × DagBuilder :=
  let (i, st') := internImIntro e.idx bOb.idx p.idx b.state; (⟨i⟩, ⟨st'⟩)

end DagBuilder

structure CheckedEndpointSpec : Type where
  dom      : Ob
  cod      : Ob
  lhs      : dom ⟶ cod
  rhs      : dom ⟶ cod
  hDomPure : dom.isPure = true
  hCodPure : cod.isPure = true
  hLhsPure : lhs.isPure = true
  hRhsPure : rhs.isPure = true

structure VerifiedEndpointProof : Type where
  epSpec : CheckedEndpointSpec
  proof  : epSpec.lhs ≅ epSpec.rhs
  hPure  : proof.isPure = true

private def mkCheckedEndpointSpec
    (domRaw codRaw : RawOb) (lhsRaw rhsRaw : RawMor)
    (hDomWf : WfOb domRaw) (hCodWf : WfOb codRaw)
    (hLhsWf : WfMor lhsRaw domRaw codRaw) (hRhsWf : WfMor rhsRaw domRaw codRaw)
    (hDomP : domRaw.isPure = true) (hCodP : codRaw.isPure = true)
    (hLhsP : lhsRaw.isPure = true) (hRhsP : rhsRaw.isPure = true) :
    CheckedEndpointSpec :=
  let dom : Ob := Ob.ofRaw domRaw hDomWf
  let cod : Ob := Ob.ofRaw codRaw hCodWf
  let lhsRes := Mor.ofPureRawTyped (X := dom) (Y := cod) lhsRaw hLhsWf hLhsP
  let rhsRes := Mor.ofPureRawTyped (X := dom) (Y := cod) rhsRaw hRhsWf hRhsP
  { dom := dom
    cod := cod
    lhs := lhsRes.1
    rhs := rhsRes.1
    hDomPure := hDomP
    hCodPure := hCodP
    hLhsPure := lhsRes.2.2
    hRhsPure := rhsRes.2.2 }

private theorem mkCheckedEndpointSpec_eq
    {d1 d2 c1 c2 : RawOb} {l1 l2 r1 r2 : RawMor}
    (hd1 : WfOb d1) (hd2 : WfOb d2) (hc1 : WfOb c1) (hc2 : WfOb c2)
    (hl1 : WfMor l1 d1 c1) (hl2 : WfMor l2 d2 c2)
    (hr1 : WfMor r1 d1 c1) (hr2 : WfMor r2 d2 c2)
    (hdp1 : d1.isPure = true) (hdp2 : d2.isPure = true)
    (hcp1 : c1.isPure = true) (hcp2 : c2.isPure = true)
    (hlp1 : l1.isPure = true) (hlp2 : l2.isPure = true)
    (hrp1 : r1.isPure = true) (hrp2 : r2.isPure = true)
    (hdEq : d1 = d2) (hcEq : c1 = c2) (hlEq : l1 = l2) (hrEq : r1 = r2) :
    mkCheckedEndpointSpec d1 c1 l1 r1 hd1 hc1 hl1 hr1 hdp1 hcp1 hlp1 hrp1 =
    mkCheckedEndpointSpec d2 c2 l2 r2 hd2 hc2 hl2 hr2 hdp2 hcp2 hlp2 hrp2 := by
  subst hdEq; subst hcEq; subst hlEq; subst hrEq; rfl

private def checkEndpointSpecFromDag (st : CheckedDag) (domId codId lhsId rhsId : Nat) :
    Option CheckedEndpointSpec :=
  match getObCell st domId, getObCell st codId, getMorCell st lhsId, getMorCell st rhsId with
  | some cDom, some cCod, some cLhs, some cRhs =>
    match eqNat? cLhs.domIdx domId, eqNat? cLhs.codIdx codId,
          eqNat? cRhs.domIdx domId, eqNat? cRhs.codIdx codId with
    | some ⟨hLD⟩, some ⟨hLC⟩, some ⟨hRD⟩, some ⟨hRC⟩ =>
      let hLhsWf := wfMor_cast_endpoints (morDom_eq cLhs cDom hLD) (morCod_eq cLhs cCod hLC) cLhs.hWf
      let hRhsWf := wfMor_cast_endpoints (morDom_eq cRhs cDom hRD) (morCod_eq cRhs cCod hRC) cRhs.hWf
      some (mkCheckedEndpointSpec cDom.raw cCod.raw cLhs.raw cRhs.raw
        cDom.hWf cCod.hWf hLhsWf hRhsWf cDom.hPure cCod.hPure cLhs.hPure cRhs.hPure)
    | _, _, _, _ => none
  | _, _, _, _ => none

/-- Linear `O(|V_ep|)` verifier for a DAG-encoded endpoint specification (`dom`, `cod`, `lhs`, `rhs`). -/
def verifyEndpointDag (ep : DagEndpointSpec) : Option CheckedEndpointSpec :=
  match checkEntriesLoop ep.entries ep.entries.size 0 ⟨#[], arrGet?_empty⟩ with
  | none => none
  | some st => checkEndpointSpecFromDag st ep.domId ep.codId ep.lhsId ep.rhsId

-- Zero-axiom equality on `DagEntry` and prefix determinism lemmas

private def dagObEq? : (a b : DagOb) → Option (PLift (a = b))
  | .top, .top => some ⟨rfl⟩
  | .nat, .nat => some ⟨rfl⟩
  | .omega, .omega => some ⟨rfl⟩
  | .exp y1 x1, .exp y2 x2 =>
    match eqNat? y1 y2, eqNat? x1 x2 with
    | some ⟨hy⟩, some ⟨hx⟩ => some ⟨by subst hy; subst hx; rfl⟩
    | _, _ => none
  | .fib x1 y1 s1 f1 g1, .fib x2 y2 s2 f2 g2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      some ⟨by subst hx; subst hy; subst hs; subst hf; subst hg; rfl⟩
    | _, _, _, _, _ => none
  | _, _ => none

private def dagMorEq? : (a b : DagMor) → Option (PLift (a = b))
  | .id x1, .id x2 =>
    match eqNat? x1 x2 with
    | some ⟨hx⟩ => some ⟨hx ▸ rfl⟩
    | none => none
  | .comp x1 y1 z1 f1 g1, .comp x2 y2 z2 f2 g2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? z1 z2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      some ⟨by subst hx; subst hy; subst hz; subst hf; subst hg; rfl⟩
    | _, _, _, _, _ => none
  | .bang x1, .bang x2 =>
    match eqNat? x1 x2 with
    | some ⟨hx⟩ => some ⟨hx ▸ rfl⟩
    | none => none
  | .pi1 x1 y1 s1 f1 g1, .pi1 x2 y2 s2 f2 g2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      some ⟨by subst hx; subst hy; subst hs; subst hf; subst hg; rfl⟩
    | _, _, _, _, _ => none
  | .pi2 x1 y1 s1 f1 g1, .pi2 x2 y2 s2 f2 g2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      some ⟨by subst hx; subst hy; subst hs; subst hf; subst hg; rfl⟩
    | _, _, _, _, _ => none
  | .fib x1 y1 s1 z1 f1 g1 u1 v1 p1, .fib x2 y2 s2 z2 f2 g2 u2 v2 p2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? z1 z2,
          eqNat? f1 f2, eqNat? g1 g2, eqNat? u1 u2, eqNat? v1 v2, eqNat? p1 p2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hz⟩,
      some ⟨hf⟩, some ⟨hg⟩, some ⟨hu⟩, some ⟨hv⟩, some ⟨hp⟩ =>
      some ⟨by
        subst hx; subst hy; subst hs; subst hz
        subst hf; subst hg; subst hu; subst hv; subst hp; rfl⟩
    | _, _, _, _, _, _, _, _, _ => none
  | .eval x1 y1, .eval x2 y2 =>
    match eqNat? x1 x2, eqNat? y1 y2 with
    | some ⟨hx⟩, some ⟨hy⟩ => some ⟨by subst hx; subst hy; rfl⟩
    | _, _ => none
  | .curry x1 y1 z1 f1, .curry x2 y2 z2 f2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? z1 z2, eqNat? f1 f2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf⟩ =>
      some ⟨by subst hx; subst hy; subst hz; subst hf; rfl⟩
    | _, _, _, _ => none
  | .zero, .zero => some ⟨rfl⟩
  | .suc, .suc => some ⟨rfl⟩
  | .natRec x1 z1 s1, .natRec x2 z2 s2 =>
    match eqNat? x1 x2, eqNat? z1 z2, eqNat? s1 s2 with
    | some ⟨hx⟩, some ⟨hz⟩, some ⟨hs⟩ =>
      some ⟨by subst hx; subst hz; subst hs; rfl⟩
    | _, _, _ => none
  | .true, .true => some ⟨rfl⟩
  | .chi x1 y1 f1 m1, .chi x2 y2 f2 m2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2, eqNat? m1 m2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hm⟩ =>
      some ⟨by subst hx; subst hy; subst hf; subst hm; rfl⟩
    | _, _, _, _ => none
  | .omega x1 y1 f1 m1, .omega x2 y2 f2 m2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2, eqNat? m1 m2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hm⟩ =>
      some ⟨by subst hx; subst hy; subst hf; subst hm; rfl⟩
    | _, _, _, _ => none
  | .im e1 b1 p1, .im e2 b2 p2 =>
    match eqNat? e1 e2, eqNat? b1 b2, eqNat? p1 p2 with
    | some ⟨he⟩, some ⟨hb⟩, some ⟨hp⟩ =>
      some ⟨by subst he; subst hb; subst hp; rfl⟩
    | _, _, _ => none
  | .imDescParam p1 e1 b1 z1 pr1 f1 h1, .imDescParam p2 e2 b2 z2 pr2 f2 h2 =>
    match eqNat? p1 p2, eqNat? e1 e2, eqNat? b1 b2, eqNat? z1 z2,
          eqNat? pr1 pr2, eqNat? f1 f2, eqNat? h1 h2 with
    | some ⟨hp⟩, some ⟨he⟩, some ⟨hb⟩, some ⟨hz⟩, some ⟨hpr⟩, some ⟨hf⟩, some ⟨hh⟩ =>
      some ⟨by
        subst hp; subst he; subst hb; subst hz; subst hpr; subst hf; subst hh; rfl⟩
    | _, _, _, _, _, _, _ => none
  | _, _ => none

private def dagProofSkelEq? : (a b : DagProofSkel) → Option (PLift (a = b))
  | .refl x1 y1 f1, .refl x2 y2 f2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩ => some ⟨by subst hx; subst hy; subst hf; rfl⟩
    | _, _, _ => none
  | .sym x1 y1 f1 g1 p1, .sym x2 y2 f2 g2 p2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2, eqNat? g1 g2, eqNat? p1 p2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hg⟩, some ⟨hp⟩ =>
      some ⟨by subst hx; subst hy; subst hf; subst hg; subst hp; rfl⟩
    | _, _, _, _, _ => none
  | .trans x1 y1 f1 g1 h1 p1 q1, .trans x2 y2 f2 g2 h2 p2 q2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2, eqNat? g1 g2,
          eqNat? h1 h2, eqNat? p1 p2, eqNat? q1 q2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hg⟩, some ⟨hh⟩, some ⟨hp⟩, some ⟨hq⟩ =>
      some ⟨by subst hx; subst hy; subst hf; subst hg; subst hh; subst hp; subst hq; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .cong x1 y1 z1 f1a f2a g1a g2a p1 q1, .cong x2 y2 z2 f1b f2b g1b g2b p2 q2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? z1 z2, eqNat? f1a f1b,
          eqNat? f2a f2b, eqNat? g1a g1b, eqNat? g2a g2b, eqNat? p1 p2, eqNat? q1 q2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf1⟩, some ⟨hf2⟩,
      some ⟨hg1⟩, some ⟨hg2⟩, some ⟨hp⟩, some ⟨hq⟩ =>
      some ⟨by
        subst hx; subst hy; subst hz; subst hf1; subst hf2
        subst hg1; subst hg2; subst hp; subst hq; rfl⟩
    | _, _, _, _, _, _, _, _, _ => none
  | .ass x1 y1 z1 u1 f1 g1 h1, .ass x2 y2 z2 u2 f2 g2 h2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? z1 z2, eqNat? u1 u2,
          eqNat? f1 f2, eqNat? g1 g2, eqNat? h1 h2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hu⟩, some ⟨hf⟩, some ⟨hg⟩, some ⟨hh⟩ =>
      some ⟨by subst hx; subst hy; subst hz; subst hu; subst hf; subst hg; subst hh; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .leftId x1 y1 f1, .leftId x2 y2 f2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩ => some ⟨by subst hx; subst hy; subst hf; rfl⟩
    | _, _, _ => none
  | .rightId x1 y1 f1, .rightId x2 y2 f2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩ => some ⟨by subst hx; subst hy; subst hf; rfl⟩
    | _, _, _ => none
  | .term x1 f1 g1, .term x2 f2 g2 =>
    match eqNat? x1 x2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨hx⟩, some ⟨hf⟩, some ⟨hg⟩ => some ⟨by subst hx; subst hf; subst hg; rfl⟩
    | _, _, _ => none
  | .pi1Pi2 x1 y1 s1 f1 g1, .pi1Pi2 x2 y2 s2 f2 g2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hg⟩ =>
      some ⟨by subst hx; subst hy; subst hs; subst hf; subst hg; rfl⟩
    | _, _, _, _, _ => none
  | .fib1 x1 y1 s1 z1 f1 g1 u1 v1 p1, .fib1 x2 y2 s2 z2 f2 g2 u2 v2 p2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? z1 z2,
          eqNat? f1 f2, eqNat? g1 g2, eqNat? u1 u2, eqNat? v1 v2, eqNat? p1 p2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hz⟩, some ⟨hf⟩,
      some ⟨hg⟩, some ⟨hu⟩, some ⟨hv⟩, some ⟨hp⟩ =>
      some ⟨by
        subst hx; subst hy; subst hs; subst hz
        subst hf; subst hg; subst hu; subst hv; subst hp; rfl⟩
    | _, _, _, _, _, _, _, _, _ => none
  | .fib2 x1 y1 s1 z1 f1 g1 u1 v1 p1, .fib2 x2 y2 s2 z2 f2 g2 u2 v2 p2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? z1 z2,
          eqNat? f1 f2, eqNat? g1 g2, eqNat? u1 u2, eqNat? v1 v2, eqNat? p1 p2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hz⟩, some ⟨hf⟩,
      some ⟨hg⟩, some ⟨hu⟩, some ⟨hv⟩, some ⟨hp⟩ =>
      some ⟨by
        subst hx; subst hy; subst hs; subst hz
        subst hf; subst hg; subst hu; subst hv; subst hp; rfl⟩
    | _, _, _, _, _, _, _, _, _ => none
  | .fibUnique x1 y1 s1 z1 f1 g1 a1 b1 p1a p2a,
    .fibUnique x2 y2 s2 z2 f2 g2 a2 b2 p1b p2b =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? s1 s2, eqNat? z1 z2,
          eqNat? f1 f2, eqNat? g1 g2, eqNat? a1 a2, eqNat? b1 b2,
          eqNat? p1a p1b, eqNat? p2a p2b with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hs⟩, some ⟨hz⟩, some ⟨hf⟩,
      some ⟨hg⟩, some ⟨ha⟩, some ⟨hb⟩, some ⟨hp1⟩, some ⟨hp2⟩ =>
      some ⟨by
        subst hx; subst hy; subst hs; subst hz
        subst hf; subst hg; subst ha; subst hb; subst hp1; subst hp2; rfl⟩
    | _, _, _, _, _, _, _, _, _, _ => none
  | .curryEval x1 y1 z1 f1 q1, .curryEval x2 y2 z2 f2 q2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? z1 z2, eqNat? f1 f2, eqNat? q1 q2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf⟩, some ⟨hq⟩ =>
      some ⟨by subst hx; subst hy; subst hz; subst hf; subst hq; rfl⟩
    | _, _, _, _, _ => none
  | .curryUnique x1 y1 z1 f1 g1 q1 p1, .curryUnique x2 y2 z2 f2 g2 q2 p2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? z1 z2, eqNat? f1 f2,
          eqNat? g1 g2, eqNat? q1 q2, eqNat? p1 p2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hz⟩, some ⟨hf⟩, some ⟨hg⟩, some ⟨hq⟩, some ⟨hp⟩ =>
      some ⟨by subst hx; subst hy; subst hz; subst hf; subst hg; subst hq; subst hp; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .recZ x1 z1 s1, .recZ x2 z2 s2 =>
    match eqNat? x1 x2, eqNat? z1 z2, eqNat? s1 s2 with
    | some ⟨hx⟩, some ⟨hz⟩, some ⟨hs⟩ => some ⟨by subst hx; subst hz; subst hs; rfl⟩
    | _, _, _ => none
  | .recS x1 z1 s1, .recS x2 z2 s2 =>
    match eqNat? x1 x2, eqNat? z1 z2, eqNat? s1 s2 with
    | some ⟨hx⟩, some ⟨hz⟩, some ⟨hs⟩ => some ⟨by subst hx; subst hz; subst hs; rfl⟩
    | _, _, _ => none
  | .recUnique x1 z1 s1 f1 pz1 ps1, .recUnique x2 z2 s2 f2 pz2 ps2 =>
    match eqNat? x1 x2, eqNat? z1 z2, eqNat? s1 s2, eqNat? f1 f2,
          eqNat? pz1 pz2, eqNat? ps1 ps2 with
    | some ⟨hx⟩, some ⟨hz⟩, some ⟨hs⟩, some ⟨hf⟩, some ⟨hpz⟩, some ⟨hps⟩ =>
      some ⟨by subst hx; subst hz; subst hs; subst hf; subst hpz; subst hps; rfl⟩
    | _, _, _, _, _, _ => none
  | .chiComm x1 y1 f1 m1, .chiComm x2 y2 f2 m2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2, eqNat? m1 m2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hm⟩ =>
      some ⟨by subst hx; subst hy; subst hf; subst hm; rfl⟩
    | _, _, _, _ => none
  | .omegaFactor x1 y1 f1 m1, .omegaFactor x2 y2 f2 m2 =>
    match eqNat? x1 x2, eqNat? y1 y2, eqNat? f1 f2, eqNat? m1 m2 with
    | some ⟨hx⟩, some ⟨hy⟩, some ⟨hf⟩, some ⟨hm⟩ =>
      some ⟨by subst hx; subst hy; subst hf; subst hm; rfl⟩
    | _, _, _, _ => none
  | .chiUnique y1 f1 g1 u1 v1 p1a p2a, .chiUnique y2 f2 g2 u2 v2 p1b p2b =>
    match eqNat? y1 y2, eqNat? f1 f2, eqNat? g1 g2, eqNat? u1 u2,
          eqNat? v1 v2, eqNat? p1a p1b, eqNat? p2a p2b with
    | some ⟨hy⟩, some ⟨hf⟩, some ⟨hg⟩, some ⟨hu⟩, some ⟨hv⟩, some ⟨hp1⟩, some ⟨hp2⟩ =>
      some ⟨by subst hy; subst hf; subst hg; subst hu; subst hv; subst hp1; subst hp2; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .imIntro e1 b1 p1, .imIntro e2 b2 p2 =>
    match eqNat? e1 e2, eqNat? b1 b2, eqNat? p1 p2 with
    | some ⟨he⟩, some ⟨hb⟩, some ⟨hp⟩ => some ⟨by subst he; subst hb; subst hp; rfl⟩
    | _, _, _ => none
  | .imElim e1 b1 p1 psi1 h1, .imElim e2 b2 p2 psi2 h2 =>
    match eqNat? e1 e2, eqNat? b1 b2, eqNat? p1 p2, eqNat? psi1 psi2, eqNat? h1 h2 with
    | some ⟨he⟩, some ⟨hb⟩, some ⟨hp⟩, some ⟨hpsi⟩, some ⟨hh⟩ =>
      some ⟨by subst he; subst hb; subst hp; subst hpsi; subst hh; rfl⟩
    | _, _, _, _, _ => none
  | .imElimParam pOb1 e1 b1 pr1 rho1 h1, .imElimParam pOb2 e2 b2 pr2 rho2 h2 =>
    match eqNat? pOb1 pOb2, eqNat? e1 e2, eqNat? b1 b2,
          eqNat? pr1 pr2, eqNat? rho1 rho2, eqNat? h1 h2 with
    | some ⟨hp⟩, some ⟨he⟩, some ⟨hb⟩, some ⟨hpr⟩, some ⟨hrho⟩, some ⟨hh⟩ =>
      some ⟨by subst hp; subst he; subst hb; subst hpr; subst hrho; subst hh; rfl⟩
    | _, _, _, _, _, _ => none
  | .imDescParamBeta pOb1 e1 b1 z1 pr1 f1 hResp1,
    .imDescParamBeta pOb2 e2 b2 z2 pr2 f2 hResp2 =>
    match eqNat? pOb1 pOb2, eqNat? e1 e2, eqNat? b1 b2, eqNat? z1 z2,
          eqNat? pr1 pr2, eqNat? f1 f2, eqNat? hResp1 hResp2 with
    | some ⟨hp⟩, some ⟨he⟩, some ⟨hb⟩, some ⟨hz⟩, some ⟨hpr⟩, some ⟨hf⟩, some ⟨hh⟩ =>
      some ⟨by subst hp; subst he; subst hb; subst hz; subst hpr; subst hf; subst hh; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .diagElim g1 x1 m1 t1 u1 h1, .diagElim g2 x2 m2 t2 u2 h2 =>
    match eqNat? g1 g2, eqNat? x1 x2, eqNat? m1 m2, eqNat? t1 t2, eqNat? u1 u2, eqNat? h1 h2 with
    | some ⟨hg⟩, some ⟨hx⟩, some ⟨hm⟩, some ⟨ht⟩, some ⟨hu⟩, some ⟨hh⟩ =>
      some ⟨by subst hg; subst hx; subst hm; subst ht; subst hu; subst hh; rfl⟩
    | _, _, _, _, _, _ => none
  | _, _ => none

private def dagProofRuleEq? : (a b : DagProofRule) → Option (PLift (a = b))
  | .refl a1, .refl a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .sym a1, .sym a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .trans a1 b1, .trans a2 b2 =>
    match eqNat? a1 a2, eqNat? b1 b2 with
    | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by subst h1; subst h2; rfl⟩
    | _, _ => none
  | .cong a1 b1, .cong a2 b2 =>
    match eqNat? a1 a2, eqNat? b1 b2 with
    | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by subst h1; subst h2; rfl⟩
    | _, _ => none
  | .ass a1 b1 c1, .ass a2 b2 c2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩ => some ⟨by subst h1; subst h2; subst h3; rfl⟩
    | _, _, _ => none
  | .leftId a1, .leftId a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .rightId a1, .rightId a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .term a1 b1 c1, .term a2 b2 c2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩ => some ⟨by subst h1; subst h2; subst h3; rfl⟩
    | _, _, _ => none
  | .pi1Pi2 a1 b1, .pi1Pi2 a2 b2 =>
    match eqNat? a1 a2, eqNat? b1 b2 with
    | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by subst h1; subst h2; rfl⟩
    | _, _ => none
  | .fib1 a1, .fib1 a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .fib2 a1, .fib2 a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .fibUnique a1 b1 c1 d1 e1 f1, .fibUnique a2 b2 c2 d2 e2 f2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2, eqNat? e1 e2, eqNat? f1 f2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩, some ⟨h6⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl⟩
    | _, _, _, _, _, _ => none
  | .curryEval a1 b1 c1 d1 e1, .curryEval a2 b2 c2 d2 e2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2, eqNat? e1 e2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; rfl⟩
    | _, _, _, _, _ => none
  | .curryUnique a1 b1 c1 d1 e1 f1 g1, .curryUnique a2 b2 c2 d2 e2 f2 g2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2,
          eqNat? e1 e2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩, some ⟨h6⟩, some ⟨h7⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .recZ a1 b1 c1, .recZ a2 b2 c2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩ => some ⟨by subst h1; subst h2; subst h3; rfl⟩
    | _, _, _ => none
  | .recS a1 b1 c1, .recS a2 b2 c2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩ => some ⟨by subst h1; subst h2; subst h3; rfl⟩
    | _, _, _ => none
  | .recUnique a1 b1 c1 d1 e1 f1, .recUnique a2 b2 c2 d2 e2 f2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2, eqNat? e1 e2, eqNat? f1 f2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩, some ⟨h6⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl⟩
    | _, _, _, _, _, _ => none
  | .chiComm a1 b1, .chiComm a2 b2 =>
    match eqNat? a1 a2, eqNat? b1 b2 with
    | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by subst h1; subst h2; rfl⟩
    | _, _ => none
  | .omegaFactor a1 b1, .omegaFactor a2 b2 =>
    match eqNat? a1 a2, eqNat? b1 b2 with
    | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by subst h1; subst h2; rfl⟩
    | _, _ => none
  | .chiUnique a1 b1 c1 d1 e1 f1 g1, .chiUnique a2 b2 c2 d2 e2 f2 g2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2,
          eqNat? e1 e2, eqNat? f1 f2, eqNat? g1 g2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩, some ⟨h6⟩, some ⟨h7⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl⟩
    | _, _, _, _, _, _, _ => none
  | .imIntro a1, .imIntro a2 =>
    match eqNat? a1 a2 with
    | some ⟨h1⟩ => some ⟨h1 ▸ rfl⟩
    | none => none
  | .imElim a1 b1 c1, .imElim a2 b2 c2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩ => some ⟨by subst h1; subst h2; subst h3; rfl⟩
    | _, _, _ => none
  | .imElimParam a1 b1 c1 d1, .imElimParam a2 b2 c2 d2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; rfl⟩
    | _, _, _, _ => none
  | .imDescParamBeta a1 b1 c1 d1 e1, .imDescParamBeta a2 b2 c2 d2 e2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2, eqNat? e1 e2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; rfl⟩
    | _, _, _, _, _ => none
  | .diagElim a1 b1 c1 d1 e1 f1, .diagElim a2 b2 c2 d2 e2 f2 =>
    match eqNat? a1 a2, eqNat? b1 b2, eqNat? c1 c2, eqNat? d1 d2, eqNat? e1 e2, eqNat? f1 f2 with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩, some ⟨h5⟩, some ⟨h6⟩ =>
      some ⟨by subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl⟩
    | _, _, _, _, _, _ => none
  | _, _ => none

private def dagEntryEq? : (a b : DagEntry) → Option (PLift (a = b))
  | .ob o1, .ob o2 =>
    match dagObEq? o1 o2 with
    | some ⟨ho⟩ => some ⟨congrArg DagEntry.ob ho⟩
    | none => none
  | .mor ⟨d1, c1, op1⟩, .mor ⟨d2, c2, op2⟩ =>
    match eqNat? d1 d2, eqNat? c1 c2, dagMorEq? op1 op2 with
    | some ⟨hd⟩, some ⟨hc⟩, some ⟨hop⟩ =>
      some ⟨by subst hd; subst hc; subst hop; rfl⟩
    | _, _, _ => none
  | .proof ⟨d1, c1, l1, r1, rl1⟩, .proof ⟨d2, c2, l2, r2, rl2⟩ =>
    match eqNat? d1 d2, eqNat? c1 c2, eqNat? l1 l2, eqNat? r1 r2, dagProofRuleEq? rl1 rl2 with
    | some ⟨hd⟩, some ⟨hc⟩, some ⟨hl⟩, some ⟨hr⟩, some ⟨hrl⟩ =>
      some ⟨by subst hd; subst hc; subst hl; subst hr; subst hrl; rfl⟩
    | _, _, _, _, _ => none
  | _, _ => none

private def arrayPrefixGo (pref full : Array DagEntry) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i =>
    match arrGet? pref i, arrGet? full i with
    | some e1, some e2 =>
      match dagEntryEq? e1 e2 with
      | some _ => arrayPrefixGo pref full n (i + 1)
      | none => false
    | _, _ => false

private theorem arrayPrefixGo_sound (pref full : Array DagEntry) :
    ∀ (n i k : Nat), arrayPrefixGo pref full n i = true →
      i ≤ k → k < i + n → arrGet? full k = arrGet? pref k
  | 0, i, k, _, hle, hlt =>
    False.elim (Nat.not_lt_of_ge hle hlt)
  | n + 1, i, k, h, hle, hlt => by
    dsimp only [arrayPrefixGo] at h
    cases hp : arrGet? pref i with
    | none => rw [hp] at h; cases h
    | some e1 =>
      rw [hp] at h
      cases hf : arrGet? full i with
      | none => rw [hf] at h; cases h
      | some e2 =>
        rw [hf] at h
        dsimp only at h
        cases heq : dagEntryEq? e1 e2 with
        | none => rw [heq] at h; cases h
        | some eqP =>
          rw [heq] at h
          dsimp only at h
          rcases Nat.eq_or_lt_of_le hle with rfl | hgt
          · rw [hf, hp, eqP.down]
          · exact arrayPrefixGo_sound pref full n (i + 1) k h hgt (Nat.add_right_comm i 1 n ▸ hlt)

def arrayPrefixEq (pref full : Array DagEntry) : Bool :=
  if pref.size ≤ full.size then arrayPrefixGo pref full pref.size 0 else false

theorem arrayPrefixEq_sound {pref full : Array DagEntry}
    (h : arrayPrefixEq pref full = true) :
    pref.size ≤ full.size ∧ ∀ k : Nat, k < pref.size → arrGet? full k = arrGet? pref k := by
  unfold arrayPrefixEq at h
  split at h
  · rename_i hle
    exact ⟨hle, fun k hk =>
      arrayPrefixGo_sound pref full pref.size 0 k h (Nat.zero_le k) ((Nat.zero_add pref.size).symm ▸ hk)⟩
  · cases h

private theorem checkEntriesLoop_split (entries : Array DagEntry) :
    ∀ (a b i : Nat) (st : CheckedDag),
      checkEntriesLoop entries (a + b) i st =
      match checkEntriesLoop entries a i st with
      | none => none
      | some st' => checkEntriesLoop entries b (i + a) st'
  | 0, b, i, st => by
    rw [Nat.zero_add, Nat.add_zero]
    rfl
  | a + 1, b, i, st => by
    have hSum : a + 1 + b = (a + b) + 1 := Nat.succ_add a b
    rw [hSum]
    dsimp only [checkEntriesLoop]
    cases hGet : arrGet? entries i with
    | none => rfl
    | some entry =>
      dsimp only
      cases hChk : checkDagEntry st entry with
      | none => rfl
      | some step =>
        dsimp only
        rw [checkEntriesLoop_split entries a b (i + 1) (st.push step.entry step.hCons)]
        cases checkEntriesLoop entries a (i + 1) (st.push step.entry step.hCons) with
        | none => rfl
        | some st' =>
          have hIdx : i + 1 + a = i + (a + 1) := Nat.add_right_comm i 1 a
          rw [hIdx]

private theorem checkEntriesLoop_prefix_eq (pref full : Array DagEntry) :
    ∀ (fuel i : Nat) (st : CheckedDag),
      (∀ k : Nat, k < i + fuel → arrGet? full k = arrGet? pref k) →
      checkEntriesLoop full fuel i st = checkEntriesLoop pref fuel i st
  | 0, _, _, _ => rfl
  | fuel + 1, i, st, hPref => by
    dsimp only [checkEntriesLoop]
    have hHere : arrGet? full i = arrGet? pref i :=
      hPref i (Nat.lt_of_le_of_lt (Nat.le_add_right i fuel) (Nat.lt_succ_self (i + fuel)))
    rw [hHere]
    cases arrGet? pref i with
    | none => rfl
    | some entry =>
      dsimp only
      cases checkDagEntry st entry with
      | none => rfl
      | some step =>
        apply checkEntriesLoop_prefix_eq pref full fuel (i + 1) (st.push step.entry step.hCons)
        intro k hk
        exact hPref k (Nat.add_right_comm i 1 fuel ▸ hk)

private theorem checkEntriesLoop_mono (entries : Array DagEntry) :
    ∀ (fuel i : Nat) (st st' : CheckedDag),
      checkEntriesLoop entries fuel i st = some st' →
      ∀ k e, arrGet? st.arr k = some e → arrGet? st'.arr k = some e
  | 0, _, st, st', h, k, e, hk => by
    cases (Option.some.inj h); exact hk
  | fuel + 1, i, st, st', h, k, e, hk => by
    dsimp only [checkEntriesLoop] at h
    cases hGet : arrGet? entries i with
    | none => rw [hGet] at h; cases h
    | some entry =>
      rw [hGet] at h
      dsimp only at h
      cases hStep : checkDagEntry st entry with
      | none => rw [hStep] at h; cases h
      | some step =>
        rw [hStep] at h
        exact checkEntriesLoop_mono entries fuel (i + 1)
          (st.push step.entry step.hCons) st' h k e
          (arrGet?_push_of_some st.arr step.entry k e hk)

private theorem natAddSubOfLe : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => by rw [Nat.sub_zero, Nat.zero_add]
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (natAddSubOfLe (Nat.le_of_succ_le_succ h))

private theorem checkEntriesLoop_prefix_agree
    {pref full : Array DagEntry} {epDag certDag : CheckedDag}
    (hPref : arrayPrefixEq pref full = true)
    (hEp : checkEntriesLoop pref pref.size 0 ⟨#[], arrGet?_empty⟩ = some epDag)
    (hCert : checkEntriesLoop full full.size 0 ⟨#[], arrGet?_empty⟩ = some certDag) :
    ∀ k e, arrGet? epDag.arr k = some e → arrGet? certDag.arr k = some e := by
  have ⟨hLe, hEq⟩ := arrayPrefixEq_sound hPref
  have hSize : full.size = pref.size + (full.size - pref.size) := (natAddSubOfLe hLe).symm
  rw [hSize] at hCert
  rw [checkEntriesLoop_split full pref.size (full.size - pref.size) 0 ⟨#[], arrGet?_empty⟩] at hCert
  have hSub : checkEntriesLoop full pref.size 0 ⟨#[], arrGet?_empty⟩ = some epDag := by
    rw [checkEntriesLoop_prefix_eq pref full pref.size 0 ⟨#[], arrGet?_empty⟩]
    · exact hEp
    · intro k hk; exact hEq k ((Nat.zero_add pref.size) ▸ hk)
  rw [hSub] at hCert
  dsimp only at hCert
  exact checkEntriesLoop_mono full (full.size - pref.size) (0 + pref.size) epDag certDag hCert

/-- Zero-axiom `O(|V_cert|)` prefix certificate verifier:
    requires self-contained endpoint bounds inside `ep.entries`, checks that `ep.entries` is a
    prefix of `cert.entries`, and verifies `cert.entries` in a single linear pass without tree decoding. -/
def verifyDagCertPrefix (ep : DagEndpointSpec) (cert : DagCert) :
    Option VerifiedEndpointProof :=
  if ep.domId < ep.entries.size then
    if ep.codId < ep.entries.size then
      if ep.lhsId < ep.entries.size then
        if ep.rhsId < ep.entries.size then
          if arrayPrefixEq ep.entries cert.entries then
            match checkEntriesLoop cert.entries cert.entries.size 0 ⟨#[], arrGet?_empty⟩ with
            | none => none
            | some certDag =>
              match getObCell certDag ep.domId, getObCell certDag ep.codId,
                    getMorCell certDag ep.lhsId, getMorCell certDag ep.rhsId,
                    getProofCell certDag cert.root with
              | some cDom, some cCod, some cLhs, some cRhs, some cp =>
                match eqNat? cLhs.domIdx ep.domId, eqNat? cLhs.codIdx ep.codId,
                      eqNat? cRhs.domIdx ep.domId, eqNat? cRhs.codIdx ep.codId,
                      eqNat? cp.domIdx ep.domId, eqNat? cp.codIdx ep.codId,
                      eqNat? cp.lhsIdx ep.lhsId, eqNat? cp.rhsIdx ep.rhsId with
                | some ⟨hLD⟩, some ⟨hLC⟩, some ⟨hRD⟩, some ⟨hRC⟩,
                  some ⟨hD⟩, some ⟨hC⟩, some ⟨hL⟩, some ⟨hR⟩ =>
                  let hLhsWf := wfMor_cast_endpoints (morDom_eq cLhs cDom hLD) (morCod_eq cLhs cCod hLC) cLhs.hWf
                  let hRhsWf := wfMor_cast_endpoints (morDom_eq cRhs cDom hRD) (morCod_eq cRhs cCod hRC) cRhs.hWf
                  let epSpec := mkCheckedEndpointSpec cDom.raw cCod.raw cLhs.raw cRhs.raw
                    cDom.hWf cCod.hWf hLhsWf hRhsWf cDom.hPure cCod.hPure cLhs.hPure cRhs.hPure
                  let hProofWf := wfProof_cast_endpoints
                    (proofDom_eq cp cDom hD) (proofCod_eq cp cCod hC)
                    (proofLhs_eq cp cLhs hL) (proofRhs_eq cp cRhs hR) cp.hWf
                  let res := Proof.ofPureRawTyped (X := epSpec.dom) (Y := epSpec.cod)
                    (f := epSpec.lhs) (g := epSpec.rhs) cp.raw hProofWf cp.hPure
                  some { epSpec := epSpec, proof := res.1, hPure := res.2.2 }
                | _, _, _, _, _, _, _, _ => none
              | _, _, _, _, _ => none
          else none
        else none
      else none
    else none
  else none

private theorem checkEntriesLoop_size (entries : Array DagEntry) :
    ∀ (fuel i : Nat) (st st' : CheckedDag),
      checkEntriesLoop entries fuel i st = some st' →
      st'.arr.size = st.arr.size + fuel
  | 0, _, st, st', h => by
    cases (Option.some.inj h)
    exact (Nat.add_zero st.arr.size).symm
  | fuel + 1, i, st, st', h => by
    dsimp only [checkEntriesLoop] at h
    cases hGet : arrGet? entries i with
    | none => rw [hGet] at h; cases h
    | some entry =>
      rw [hGet] at h
      dsimp only at h
      cases hStep : checkDagEntry st entry with
      | none => rw [hStep] at h; cases h
      | some step =>
        rw [hStep] at h
        have hSub := checkEntriesLoop_size entries fuel (i + 1) (st.push step.entry step.hCons) st' h
        change st'.arr.size = (st.arr.push step.entry).size + fuel at hSub
        have hPush : (st.arr.push step.entry).size = st.arr.size + 1 := by
          cases st.arr with
          | mk xs => exact list_concat_length xs step.entry
        rw [hPush, Nat.add_assoc, Nat.add_comm 1 fuel] at hSub
        exact hSub

private theorem checkEntriesLoop_prefix_some
    {pref full : Array DagEntry} {certDag : CheckedDag}
    (hPref : arrayPrefixEq pref full = true)
    (hCert : checkEntriesLoop full full.size 0 ⟨#[], arrGet?_empty⟩ = some certDag) :
    ∃ epDag : CheckedDag,
      checkEntriesLoop pref pref.size 0 ⟨#[], arrGet?_empty⟩ = some epDag := by
  have ⟨hLe, hEq⟩ := arrayPrefixEq_sound hPref
  have hSize : full.size = pref.size + (full.size - pref.size) := (natAddSubOfLe hLe).symm
  rw [hSize] at hCert
  rw [checkEntriesLoop_split full pref.size (full.size - pref.size) 0 ⟨#[], arrGet?_empty⟩] at hCert
  cases hSub : checkEntriesLoop full pref.size 0 ⟨#[], arrGet?_empty⟩ with
  | none => rw [hSub] at hCert; cases hCert
  | some epDag =>
    rw [checkEntriesLoop_prefix_eq pref full pref.size 0 ⟨#[], arrGet?_empty⟩] at hSub
    · exact ⟨epDag, hSub⟩
    · intro k hk; exact hEq k ((Nat.zero_add pref.size) ▸ hk)

private theorem arrGet?_isSome_of_lt {α : Type} {a : Array α} {i : Nat} (h : i < a.size) :
    ∃ x, arrGet? a i = some x := by
  unfold arrGet?
  exact ⟨a[i], dif_pos h⟩

private theorem eqNat?_of_eq {a b : Nat} (h : a = b) :
    ∃ pf : a = b, eqNat? a b = some ⟨pf⟩ := by
  subst h
  unfold eqNat?
  cases Nat.decEq a a with
  | isTrue pf => exact ⟨pf, rfl⟩
  | isFalse hn => exact False.elim (hn rfl)

private theorem obCell_of_agree {epDag certDag : CheckedDag} {i : Nat}
    (hLt : i < epDag.arr.size)
    (hAgree : ∀ k e, arrGet? epDag.arr k = some e → arrGet? certDag.arr k = some e)
    {cCert : ObCell certDag.arr i} (hCertCell : getObCell certDag i = some cCert) :
    ∃ cEp : ObCell epDag.arr i, getObCell epDag i = some cEp ∧ cEp.raw = cCert.raw := by
  rcases arrGet?_isSome_of_lt hLt with ⟨eEp, hEpGet⟩
  have hCertGet := hAgree i eEp hEpGet
  unfold getObCell at hCertCell ⊢
  split at hCertCell
  · rename_i r sk w hp hgetC
    rw [hCertGet] at hgetC
    cases (Option.some.inj hgetC)
    cases (Option.some.inj hCertCell)
    split
    · rename_i r2 sk2 w2 hp2 hgetE
      rw [hEpGet] at hgetE
      cases (Option.some.inj hgetE)
      exact ⟨_, rfl, rfl⟩
    · rename_i hgetE; rw [hEpGet] at hgetE; cases hgetE
    · rename_i hgetE; rw [hEpGet] at hgetE; cases hgetE
    · rename_i hgetE; rw [hEpGet] at hgetE; cases hgetE
  · cases hCertCell
  · cases hCertCell
  · cases hCertCell

private theorem morCell_of_agree {epDag certDag : CheckedDag} {i : Nat}
    (hLt : i < epDag.arr.size)
    (hAgree : ∀ k e, arrGet? epDag.arr k = some e → arrGet? certDag.arr k = some e)
    {cCert : MorCell certDag.arr i} (hCertCell : getMorCell certDag i = some cCert) :
    ∃ cEp : MorCell epDag.arr i, getMorCell epDag i = some cEp ∧
      cEp.raw = cCert.raw ∧ cEp.domIdx = cCert.domIdx ∧ cEp.codIdx = cCert.codIdx := by
  rcases arrGet?_isSome_of_lt hLt with ⟨eEp, hEpGet⟩
  have hCertGet := hAgree i eEp hEpGet
  unfold getMorCell at hCertCell ⊢
  split at hCertCell
  · rename_i r sk d c dom cod w hp hgetC
    rw [hCertGet] at hgetC
    cases (Option.some.inj hgetC)
    cases (Option.some.inj hCertCell)
    split
    · rename_i r2 sk2 d2 c2 dom2 cod2 w2 hp2 hgetE
      rw [hEpGet] at hgetE
      cases (Option.some.inj hgetE)
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · rename_i hgetE; rw [hEpGet] at hgetE; cases hgetE
    · rename_i hgetE; rw [hEpGet] at hgetE; cases hgetE
    · rename_i hgetE; rw [hEpGet] at hgetE; cases hgetE
  · cases hCertCell
  · cases hCertCell
  · cases hCertCell

/-- Standalone `verifyDagCertPrefix` success entails self-contained `verifyEndpointDag` validity
    and agreement with `vp.epSpec`. -/
theorem verifyDagCertPrefix_implies_endpoint_valid {ep : DagEndpointSpec} {cert : DagCert}
    {vp : VerifiedEndpointProof} (hCert : verifyDagCertPrefix ep cert = some vp) :
    verifyEndpointDag ep = some vp.epSpec := by
  dsimp only [verifyDagCertPrefix] at hCert
  split at hCert
  · rename_i hDomLt
    split at hCert
    · rename_i hCodLt
      split at hCert
      · rename_i hLhsLt
        split at hCert
        · rename_i hRhsLt
          split at hCert
          · rename_i hPref
            cases hLoopCert : checkEntriesLoop cert.entries cert.entries.size 0 ⟨#[], arrGet?_empty⟩ with
            | none => rw [hLoopCert] at hCert; cases hCert
            | some certDag =>
              rw [hLoopCert] at hCert
              dsimp only at hCert
              cases hCDom : getObCell certDag ep.domId with
              | none => rw [hCDom] at hCert; cases hCert
              | some cDom =>
                cases hCCod : getObCell certDag ep.codId with
                | none => rw [hCDom, hCCod] at hCert; cases hCert
                | some cCod =>
                  cases hCLhs : getMorCell certDag ep.lhsId with
                  | none => rw [hCDom, hCCod, hCLhs] at hCert; cases hCert
                  | some cLhs =>
                    cases hCRhs : getMorCell certDag ep.rhsId with
                    | none => rw [hCDom, hCCod, hCLhs, hCRhs] at hCert; cases hCert
                    | some cRhs =>
                      cases hCp : getProofCell certDag cert.root with
                      | none => rw [hCDom, hCCod, hCLhs, hCRhs, hCp] at hCert; cases hCert
                      | some cp =>
                        rw [hCDom, hCCod, hCLhs, hCRhs, hCp] at hCert
                        dsimp only at hCert
                        cases q1 : eqNat? cLhs.domIdx ep.domId with
                        | none => rw [q1] at hCert; cases hCert
                        | some w1 =>
                          rcases w1 with ⟨hLD⟩
                          cases q2 : eqNat? cLhs.codIdx ep.codId with
                          | none => rw [q1, q2] at hCert; cases hCert
                          | some w2 =>
                            rcases w2 with ⟨hLC⟩
                            cases q3 : eqNat? cRhs.domIdx ep.domId with
                            | none => rw [q1, q2, q3] at hCert; cases hCert
                            | some w3 =>
                              rcases w3 with ⟨hRD⟩
                              cases q4 : eqNat? cRhs.codIdx ep.codId with
                              | none => rw [q1, q2, q3, q4] at hCert; cases hCert
                              | some w4 =>
                                rcases w4 with ⟨hRC⟩
                                cases q5 : eqNat? cp.domIdx ep.domId with
                                | none => rw [q1, q2, q3, q4, q5] at hCert; cases hCert
                                | some w5 =>
                                  rcases w5 with ⟨_⟩
                                  cases q6 : eqNat? cp.codIdx ep.codId with
                                  | none => rw [q1, q2, q3, q4, q5, q6] at hCert; cases hCert
                                  | some w6 =>
                                    rcases w6 with ⟨_⟩
                                    cases q7 : eqNat? cp.lhsIdx ep.lhsId with
                                    | none => rw [q1, q2, q3, q4, q5, q6, q7] at hCert; cases hCert
                                    | some w7 =>
                                      rcases w7 with ⟨_⟩
                                      cases q8 : eqNat? cp.rhsIdx ep.rhsId with
                                      | none => rw [q1, q2, q3, q4, q5, q6, q7, q8] at hCert; cases hCert
                                      | some w8 =>
                                        rcases w8 with ⟨_⟩
                                        rw [q1, q2, q3, q4, q5, q6, q7, q8] at hCert
                                        dsimp only at hCert
                                        have hCertEq := Option.some.inj hCert
                                        rcases checkEntriesLoop_prefix_some hPref hLoopCert with ⟨epDag, hLoopEp⟩
                                        have hAgree := checkEntriesLoop_prefix_agree hPref hLoopEp hLoopCert
                                        have hEpSize := checkEntriesLoop_size ep.entries ep.entries.size 0
                                          ⟨#[], arrGet?_empty⟩ epDag hLoopEp
                                        change epDag.arr.size = 0 + ep.entries.size at hEpSize
                                        rw [Nat.zero_add] at hEpSize
                                        rcases obCell_of_agree (hEpSize.symm ▸ hDomLt) hAgree hCDom with
                                          ⟨eDom, hEDom, hDomEq⟩
                                        rcases obCell_of_agree (hEpSize.symm ▸ hCodLt) hAgree hCCod with
                                          ⟨eCod, hECod, hCodEq⟩
                                        rcases morCell_of_agree (hEpSize.symm ▸ hLhsLt) hAgree hCLhs with
                                          ⟨eLhs, hELhs, hLhsEq, hLhsD, hLhsC⟩
                                        rcases morCell_of_agree (hEpSize.symm ▸ hRhsLt) hAgree hCRhs with
                                          ⟨eRhs, hERhs, hRhsEq, hRhsD, hRhsC⟩
                                        rcases eqNat?_of_eq (hLhsD.trans hLD) with ⟨hLD', hEq1⟩
                                        rcases eqNat?_of_eq (hLhsC.trans hLC) with ⟨hLC', hEq2⟩
                                        rcases eqNat?_of_eq (hRhsD.trans hRD) with ⟨hRD', hEq3⟩
                                        rcases eqNat?_of_eq (hRhsC.trans hRC) with ⟨hRC', hEq4⟩
                                        dsimp only [verifyEndpointDag, checkEndpointSpecFromDag]
                                        rw [hLoopEp]
                                        dsimp only
                                        rw [hEDom, hECod, hELhs, hERhs]
                                        dsimp only
                                        rw [hEq1, hEq2, hEq3, hEq4]
                                        dsimp only
                                        rw [← hCertEq]
                                        dsimp only
                                        exact congrArg Option.some
                                          (mkCheckedEndpointSpec_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                            hDomEq hCodEq hLhsEq hRhsEq)
          · cases hCert
        · cases hCert
      · cases hCert
    · cases hCert
  · cases hCert

theorem verifyDagCertPrefix_spec_eq {ep : DagEndpointSpec} {cert : DagCert}
    {epSpec : CheckedEndpointSpec} {vp : VerifiedEndpointProof}
    (hEp : verifyEndpointDag ep = some epSpec)
    (hCert : verifyDagCertPrefix ep cert = some vp) :
    vp.epSpec = epSpec := by
  have h1 := verifyDagCertPrefix_implies_endpoint_valid hCert
  exact Option.some.inj (h1.symm.trans hEp)

def verifyDagCertPrefixFor (ep : DagEndpointSpec) (epSpec : CheckedEndpointSpec)
    (hEp : verifyEndpointDag ep = some epSpec) (cert : DagCert) :
    Option { p : epSpec.lhs ≅ epSpec.rhs // p.isPure = true } :=
  match h : verifyDagCertPrefix ep cert with
  | none => none
  | some vp =>
    let hEq : vp.epSpec = epSpec := verifyDagCertPrefix_spec_eq hEp h
    some ⟨hEq ▸ vp.proof, by cases hEq; exact vp.hPure⟩

-- ============================================================
-- Independent-DAG Hash-Consed Canonical Bisimulation Verifier
-- ============================================================

private inductive CanonKey : Type where
  | ob    : DagOb → CanonKey
  | mor   : Nat → Nat → DagMor → CanonKey
  | proof : Nat → Nat → Nat → Nat → DagProofSkel → CanonKey

private inductive CanonVal : Type where
  | ob    : RawOb → CanonVal
  | mor   : RawMor → RawOb → RawOb → CanonVal
  | proof : RawProof → RawOb → RawOb → RawMor → RawMor → CanonVal

private def hashCanonKey : CanonKey → Nat
  | .ob o => mix1 100 (hashDagOb o)
  | .mor d c op => mix3 101 d c (hashDagMor op)
  | .proof d c l r skel => mix5 102 d c l r (hashDagProofSkel skel)

private def canonVal? (canon : Array (CanonKey × CanonVal)) (cid : Nat) : Option CanonVal :=
  match arrGet? canon cid with
  | some (_, v) => some v
  | none => none

private def canonOb? (canon : Array (CanonKey × CanonVal)) (cid : Nat) : Option RawOb :=
  match canonVal? canon cid with
  | some (.ob r) => some r
  | _ => none

private def canonMor? (canon : Array (CanonKey × CanonVal)) (cid : Nat) : Option RawMor :=
  match canonVal? canon cid with
  | some (.mor r _ _) => some r
  | _ => none

private def canonProof? (canon : Array (CanonKey × CanonVal)) (cid : Nat) : Option RawProof :=
  match canonVal? canon cid with
  | some (.proof r _ _ _ _) => some r
  | _ => none

private def decodeCanonOb (canon : Array (CanonKey × CanonVal)) : DagOb → Option RawOb
  | .top => some .top
  | .nat => some .nat
  | .omega => some .omega
  | .exp yIdx xIdx =>
    match canonOb? canon yIdx, canonOb? canon xIdx with
    | some Y, some X => some (.exp Y X)
    | _, _ => none
  | .fib xIdx yIdx sIdx fIdx gIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonOb? canon sIdx,
          canonMor? canon fIdx, canonMor? canon gIdx with
    | some X, some Y, some S, some f, some g => some (.fib X Y S f g)
    | _, _, _, _, _ => none

private def decodeCanonMor (canon : Array (CanonKey × CanonVal)) : DagMor → Option RawMor
  | .id xIdx =>
    match canonOb? canon xIdx with
    | some X => some (.id X)
    | none => none
  | .comp xIdx yIdx zIdx fIdx gIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonOb? canon zIdx,
          canonMor? canon fIdx, canonMor? canon gIdx with
    | some X, some Y, some Z, some f, some g => some (.comp X Y Z f g)
    | _, _, _, _, _ => none
  | .bang xIdx =>
    match canonOb? canon xIdx with
    | some X => some (.bang X)
    | none => none
  | .pi1 xIdx yIdx sIdx fIdx gIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonOb? canon sIdx,
          canonMor? canon fIdx, canonMor? canon gIdx with
    | some X, some Y, some S, some f, some g => some (.pi1 X Y S f g)
    | _, _, _, _, _ => none
  | .pi2 xIdx yIdx sIdx fIdx gIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonOb? canon sIdx,
          canonMor? canon fIdx, canonMor? canon gIdx with
    | some X, some Y, some S, some f, some g => some (.pi2 X Y S f g)
    | _, _, _, _, _ => none
  | .fib xIdx yIdx sIdx zIdx fIdx gIdx uIdx vIdx pIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonOb? canon sIdx,
          canonOb? canon zIdx, canonMor? canon fIdx, canonMor? canon gIdx,
          canonMor? canon uIdx, canonMor? canon vIdx, canonProof? canon pIdx with
    | some X, some Y, some S, some Z, some f, some g, some u, some v, some p =>
      some (.fib X Y S Z f g u v p)
    | _, _, _, _, _, _, _, _, _ => none
  | .eval xIdx yIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx with
    | some X, some Y => some (.eval X Y)
    | _, _ => none
  | .curry xIdx yIdx zIdx fIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonOb? canon zIdx, canonMor? canon fIdx with
    | some X, some Y, some Z, some f => some (.curry X Y Z f)
    | _, _, _, _ => none
  | .zero => some .zero
  | .suc => some .suc
  | .natRec xIdx zIdx sIdx =>
    match canonOb? canon xIdx, canonMor? canon zIdx, canonMor? canon sIdx with
    | some X, some z, some s => some (.natRec X z s)
    | _, _, _ => none
  | .true => some .true
  | .chi xIdx yIdx fIdx mIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonMor? canon fIdx, canonProof? canon mIdx with
    | some X, some Y, some f, some m => some (.chi X Y f m)
    | _, _, _, _ => none
  | .omega xIdx yIdx fIdx mIdx =>
    match canonOb? canon xIdx, canonOb? canon yIdx, canonMor? canon fIdx, canonProof? canon mIdx with
    | some X, some Y, some f, some m => some (.omega X Y f m)
    | _, _, _, _ => none
  | .im eIdx bIdx pIdx =>
    match canonOb? canon eIdx, canonOb? canon bIdx, canonMor? canon pIdx with
    | some E, some B, some p => some (.im E B p)
    | _, _, _ => none
  | .imDescParam pIdx eIdx bIdx zIdx prIdx fIdx hIdx =>
    match canonOb? canon pIdx, canonOb? canon eIdx, canonOb? canon bIdx, canonOb? canon zIdx,
          canonMor? canon prIdx, canonMor? canon fIdx, canonProof? canon hIdx with
    | some P, some E, some B, some Z, some pr, some f, some h =>
      some (.imDescParam P E B Z pr f h)
    | _, _, _, _, _, _, _ => none

private def decodeCanonProof (canon : Array (CanonKey × CanonVal)) (s : DagProofSkel) :
    Option RawProof :=
  decodeProofWith (canonOb? canon) (canonMor? canon) (canonProof? canon) s

private def CanonKeyOk (canon : Array (CanonKey × CanonVal)) : CanonKey → CanonVal → Prop
  | .ob skel, .ob raw => decodeCanonOb canon skel = some raw
  | .mor d c op, .mor raw dom cod =>
    canonOb? canon d = some dom ∧ canonOb? canon c = some cod ∧ decodeCanonMor canon op = some raw
  | .proof d c l r skel, .proof raw dom cod lhs rhs =>
    canonOb? canon d = some dom ∧ canonOb? canon c = some cod ∧
    canonMor? canon l = some lhs ∧ canonMor? canon r = some rhs ∧
    decodeCanonProof canon skel = some raw
  | _, _ => False

private theorem canonVal?_push_of_some {canon : Array (CanonKey × CanonVal)} {kv : CanonKey × CanonVal}
    {cid : Nat} {v : CanonVal} (h : canonVal? canon cid = some v) :
    canonVal? (canon.push kv) cid = some v := by
  unfold canonVal? at h ⊢
  cases hget : arrGet? canon cid with
  | none => rw [hget] at h; cases h
  | some p => rw [hget] at h; rw [arrGet?_push_of_some canon kv cid p hget]; exact h

private theorem canonOb?_push_of_some {canon : Array (CanonKey × CanonVal)} {kv : CanonKey × CanonVal}
    {cid : Nat} {r : RawOb} (h : canonOb? canon cid = some r) :
    canonOb? (canon.push kv) cid = some r := by
  unfold canonOb? at h ⊢
  cases hv : canonVal? canon cid with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; rw [canonVal?_push_of_some hv]; exact h

private theorem canonMor?_push_of_some {canon : Array (CanonKey × CanonVal)} {kv : CanonKey × CanonVal}
    {cid : Nat} {r : RawMor} (h : canonMor? canon cid = some r) :
    canonMor? (canon.push kv) cid = some r := by
  unfold canonMor? at h ⊢
  cases hv : canonVal? canon cid with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; rw [canonVal?_push_of_some hv]; exact h

private theorem canonProof?_push_of_some {canon : Array (CanonKey × CanonVal)} {kv : CanonKey × CanonVal}
    {cid : Nat} {r : RawProof} (h : canonProof? canon cid = some r) :
    canonProof? (canon.push kv) cid = some r := by
  unfold canonProof? at h ⊢
  cases hv : canonVal? canon cid with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; rw [canonVal?_push_of_some hv]; exact h

private theorem decodeCanonProof_push_of_some {canon : Array (CanonKey × CanonVal)}
    {kv : CanonKey × CanonVal} {s : DagProofSkel} {r : RawProof} :
    decodeCanonProof canon s = some r → decodeCanonProof (canon.push kv) s = some r :=
  decodeProofWith_mono
    (fun _ _ h => canonOb?_push_of_some h)
    (fun _ _ h => canonMor?_push_of_some h)
    (fun _ _ h => canonProof?_push_of_some h)

private theorem decodeCanonOb_push_of_some {canon : Array (CanonKey × CanonVal)}
    {kv : CanonKey × CanonVal} :
    ∀ {s : DagOb} {r : RawOb}, decodeCanonOb canon s = some r →
      decodeCanonOb (canon.push kv) s = some r
  | .top, _, h => h
  | .nat, _, h => h
  | .omega, _, h => h
  | .exp y x, _, h => by
    dsimp only [decodeCanonOb] at h ⊢
    cases hy : canonOb? canon y with
    | none => rw [hy] at h; cases h
    | some Y =>
      cases hx : canonOb? canon x with
      | none => rw [hy, hx] at h; cases h
      | some X =>
        rw [hy, hx] at h
        rw [canonOb?_push_of_some hy, canonOb?_push_of_some hx]
        exact h
  | .fib x y s f g, _, h => by
    dsimp only [decodeCanonOb] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some X =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some Y =>
        cases hs : canonOb? canon s with
        | none => rw [hx, hy, hs] at h; cases h
        | some S =>
          cases hf : canonMor? canon f with
          | none => rw [hx, hy, hs, hf] at h; cases h
          | some fR =>
            cases hg : canonMor? canon g with
            | none => rw [hx, hy, hs, hf, hg] at h; cases h
            | some gR =>
              rw [hx, hy, hs, hf, hg] at h
              rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy, canonOb?_push_of_some hs,
                canonMor?_push_of_some hf, canonMor?_push_of_some hg]
              exact h

private theorem decodeCanonMor_push_of_some {canon : Array (CanonKey × CanonVal)}
    {kv : CanonKey × CanonVal} :
    ∀ {s : DagMor} {r : RawMor}, decodeCanonMor canon s = some r →
      decodeCanonMor (canon.push kv) s = some r
  | .zero, _, h => h
  | .suc, _, h => h
  | .true, _, h => h
  | .id x, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; rw [canonOb?_push_of_some hx]; exact h
  | .bang x, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; rw [canonOb?_push_of_some hx]; exact h
  | .comp x y z f g, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hz : canonOb? canon z with
        | none => rw [hx, hy, hz] at h; cases h
        | some _ =>
          cases hf : canonMor? canon f with
          | none => rw [hx, hy, hz, hf] at h; cases h
          | some _ =>
            cases hg : canonMor? canon g with
            | none => rw [hx, hy, hz, hf, hg] at h; cases h
            | some _ =>
              rw [hx, hy, hz, hf, hg] at h
              rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy, canonOb?_push_of_some hz,
                canonMor?_push_of_some hf, canonMor?_push_of_some hg]; exact h
  | .pi1 x y s f g, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hs : canonOb? canon s with
        | none => rw [hx, hy, hs] at h; cases h
        | some _ =>
          cases hf : canonMor? canon f with
          | none => rw [hx, hy, hs, hf] at h; cases h
          | some _ =>
            cases hg : canonMor? canon g with
            | none => rw [hx, hy, hs, hf, hg] at h; cases h
            | some _ =>
              rw [hx, hy, hs, hf, hg] at h
              rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy, canonOb?_push_of_some hs,
                canonMor?_push_of_some hf, canonMor?_push_of_some hg]; exact h
  | .pi2 x y s f g, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hs : canonOb? canon s with
        | none => rw [hx, hy, hs] at h; cases h
        | some _ =>
          cases hf : canonMor? canon f with
          | none => rw [hx, hy, hs, hf] at h; cases h
          | some _ =>
            cases hg : canonMor? canon g with
            | none => rw [hx, hy, hs, hf, hg] at h; cases h
            | some _ =>
              rw [hx, hy, hs, hf, hg] at h
              rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy, canonOb?_push_of_some hs,
                canonMor?_push_of_some hf, canonMor?_push_of_some hg]; exact h
  | .fib x y s z f g u v p, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hs : canonOb? canon s with
        | none => rw [hx, hy, hs] at h; cases h
        | some _ =>
          cases hz : canonOb? canon z with
          | none => rw [hx, hy, hs, hz] at h; cases h
          | some _ =>
            cases hf : canonMor? canon f with
            | none => rw [hx, hy, hs, hz, hf] at h; cases h
            | some _ =>
              cases hg : canonMor? canon g with
              | none => rw [hx, hy, hs, hz, hf, hg] at h; cases h
              | some _ =>
                cases hu : canonMor? canon u with
                | none => rw [hx, hy, hs, hz, hf, hg, hu] at h; cases h
                | some _ =>
                  cases hv : canonMor? canon v with
                  | none => rw [hx, hy, hs, hz, hf, hg, hu, hv] at h; cases h
                  | some _ =>
                    cases hp : canonProof? canon p with
                    | none => rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at h; cases h
                    | some _ =>
                      rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at h
                      rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy, canonOb?_push_of_some hs,
                        canonOb?_push_of_some hz, canonMor?_push_of_some hf, canonMor?_push_of_some hg,
                        canonMor?_push_of_some hu, canonMor?_push_of_some hv, canonProof?_push_of_some hp]
                      exact h
  | .eval x y, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ => rw [hx, hy] at h; rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy]; exact h
  | .curry x y z f, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hz : canonOb? canon z with
        | none => rw [hx, hy, hz] at h; cases h
        | some _ =>
          cases hf : canonMor? canon f with
          | none => rw [hx, hy, hz, hf] at h; cases h
          | some _ =>
            rw [hx, hy, hz, hf] at h
            rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy, canonOb?_push_of_some hz,
              canonMor?_push_of_some hf]; exact h
  | .natRec x z s, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hz : canonMor? canon z with
      | none => rw [hx, hz] at h; cases h
      | some _ =>
        cases hs : canonMor? canon s with
        | none => rw [hx, hz, hs] at h; cases h
        | some _ =>
          rw [hx, hz, hs] at h
          rw [canonOb?_push_of_some hx, canonMor?_push_of_some hz, canonMor?_push_of_some hs]; exact h
  | .chi x y f m, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hf : canonMor? canon f with
        | none => rw [hx, hy, hf] at h; cases h
        | some _ =>
          cases hm : canonProof? canon m with
          | none => rw [hx, hy, hf, hm] at h; cases h
          | some _ =>
            rw [hx, hy, hf, hm] at h
            rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy,
              canonMor?_push_of_some hf, canonProof?_push_of_some hm]; exact h
  | .omega x y f m, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hx : canonOb? canon x with
    | none => rw [hx] at h; cases h
    | some _ =>
      cases hy : canonOb? canon y with
      | none => rw [hx, hy] at h; cases h
      | some _ =>
        cases hf : canonMor? canon f with
        | none => rw [hx, hy, hf] at h; cases h
        | some _ =>
          cases hm : canonProof? canon m with
          | none => rw [hx, hy, hf, hm] at h; cases h
          | some _ =>
            rw [hx, hy, hf, hm] at h
            rw [canonOb?_push_of_some hx, canonOb?_push_of_some hy,
              canonMor?_push_of_some hf, canonProof?_push_of_some hm]; exact h
  | .im e b p, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases he : canonOb? canon e with
    | none => rw [he] at h; cases h
    | some _ =>
      cases hb : canonOb? canon b with
      | none => rw [he, hb] at h; cases h
      | some _ =>
        cases hp : canonMor? canon p with
        | none => rw [he, hb, hp] at h; cases h
        | some _ =>
          rw [he, hb, hp] at h
          rw [canonOb?_push_of_some he, canonOb?_push_of_some hb, canonMor?_push_of_some hp]; exact h
  | .imDescParam p e b z pr f hM, _, h => by
    dsimp only [decodeCanonMor] at h ⊢
    cases hp : canonOb? canon p with
    | none => rw [hp] at h; cases h
    | some _ =>
      cases he : canonOb? canon e with
      | none => rw [hp, he] at h; cases h
      | some _ =>
        cases hb : canonOb? canon b with
        | none => rw [hp, he, hb] at h; cases h
        | some _ =>
          cases hz : canonOb? canon z with
          | none => rw [hp, he, hb, hz] at h; cases h
          | some _ =>
            cases hpr : canonMor? canon pr with
            | none => rw [hp, he, hb, hz, hpr] at h; cases h
            | some _ =>
              cases hf : canonMor? canon f with
              | none => rw [hp, he, hb, hz, hpr, hf] at h; cases h
              | some _ =>
                cases hh : canonProof? canon hM with
                | none => rw [hp, he, hb, hz, hpr, hf, hh] at h; cases h
                | some _ =>
                  rw [hp, he, hb, hz, hpr, hf, hh] at h
                  rw [canonOb?_push_of_some hp, canonOb?_push_of_some he, canonOb?_push_of_some hb,
                    canonOb?_push_of_some hz, canonMor?_push_of_some hpr, canonMor?_push_of_some hf,
                    canonProof?_push_of_some hh]; exact h

private theorem canonKeyOk_push (canon : Array (CanonKey × CanonVal)) (kv newKv : CanonKey × CanonVal)
    (h : CanonKeyOk canon kv.1 kv.2) : CanonKeyOk (canon.push newKv) kv.1 kv.2 := by
  rcases kv with ⟨k, v⟩
  cases k with
  | ob skel =>
    cases v <;> dsimp only [CanonKeyOk] at h ⊢
    exact decodeCanonOb_push_of_some h
  | mor d c op =>
    cases v <;> dsimp only [CanonKeyOk] at h ⊢
    exact ⟨canonOb?_push_of_some h.1, canonOb?_push_of_some h.2.1, decodeCanonMor_push_of_some h.2.2⟩
  | proof d c l r skel =>
    cases v <;> dsimp only [CanonKeyOk] at h ⊢
    exact ⟨canonOb?_push_of_some h.1, canonOb?_push_of_some h.2.1,
      canonMor?_push_of_some h.2.2.1, canonMor?_push_of_some h.2.2.2.1,
      decodeCanonProof_push_of_some h.2.2.2.2⟩

private structure CanonState : Type where
  entries : Array (CanonKey × CanonVal)
  buckets : Array (List Nat)
  hEntOk  : ∀ cid kv, arrGet? entries cid = some kv → CanonKeyOk entries kv.1 kv.2

private def mkCanonBucketsLoop : Nat → Array (List Nat) → Array (List Nat)
  | 0, acc => acc
  | n + 1, acc => mkCanonBucketsLoop n (acc.push [])

private def mkCanonBuckets (n : Nat) : Array (List Nat) :=
  mkCanonBucketsLoop n (Array.mkEmpty n)

private def emptyCanonState : CanonState :=
  { entries := #[]
    buckets := mkCanonBuckets 1024
    hEntOk := fun cid _ h => by
      unfold arrGet? at h
      change (if _ : cid < 0 then _ else none) = some _ at h
      split at h
      · exact False.elim (Nat.not_lt_zero cid ‹_›)
      · cases h }

private def insertCanonBucket (buckets : Array (List Nat)) (k : CanonKey) (cid : Nat) :
    Array (List Nat) :=
  if buckets.size == 0 then buckets
  else
    let bIdx := (hashCanonKey k) % buckets.size
    let cur := (arrGet? buckets bIdx).getD []
    arrSet buckets bIdx (cid :: cur)

private def rehashCanonLoop (entries : Array (CanonKey × CanonVal)) (buckets : Array (List Nat)) :
    Nat → Nat → Array (List Nat)
  | 0, _ => buckets
  | fuel + 1, i =>
    match arrGet? entries i with
    | none => buckets
    | some (k, _) => rehashCanonLoop entries (insertCanonBucket buckets k i) fuel (i + 1)

private def canonKeyEq? : (a b : CanonKey) → Option (PLift (a = b))
  | .ob o1, .ob o2 =>
    match dagObEq? o1 o2 with
    | some ⟨ho⟩ => some ⟨congrArg CanonKey.ob ho⟩
    | none => none
  | .mor d1 c1 op1, .mor d2 c2 op2 =>
    match eqNat? d1 d2, eqNat? c1 c2, dagMorEq? op1 op2 with
    | some ⟨hd⟩, some ⟨hc⟩, some ⟨hop⟩ =>
      some ⟨by subst hd; subst hc; subst hop; rfl⟩
    | _, _, _ => none
  | .proof d1 c1 l1 r1 s1, .proof d2 c2 l2 r2 s2 =>
    match eqNat? d1 d2, eqNat? c1 c2, eqNat? l1 l2, eqNat? r1 r2, dagProofSkelEq? s1 s2 with
    | some ⟨hd⟩, some ⟨hc⟩, some ⟨hl⟩, some ⟨hr⟩, some ⟨hs⟩ =>
      some ⟨by subst hd; subst hc; subst hl; subst hr; subst hs; rfl⟩
    | _, _, _, _, _ => none
  | _, _ => none

private def matchCanonVal (canon : Array (CanonKey × CanonVal))
    (k : CanonKey) (v1 v2 : CanonVal)
    (h1 : CanonKeyOk canon k v1) (h2 : CanonKeyOk canon k v2) :
    Option (PLift (v1 = v2)) :=
  match k, v1, v2 with
  | .ob _, .ob _, .ob _ =>
    some ⟨congrArg CanonVal.ob (Option.some.inj (h1.symm.trans h2))⟩
  | .mor _ _ _, .mor _ _ _, .mor _ _ _ =>
    some ⟨by
      have hr := Option.some.inj (h1.2.2.symm.trans h2.2.2)
      have hd := Option.some.inj (h1.1.symm.trans h2.1)
      have hc := Option.some.inj (h1.2.1.symm.trans h2.2.1)
      rw [hr, hd, hc]⟩
  | .proof _ _ _ _ _, .proof _ _ _ _ _, .proof _ _ _ _ _ =>
    some ⟨by
      have hd := Option.some.inj (h1.1.symm.trans h2.1)
      have hc := Option.some.inj (h1.2.1.symm.trans h2.2.1)
      have hl := Option.some.inj (h1.2.2.1.symm.trans h2.2.2.1)
      have hr := Option.some.inj (h1.2.2.2.1.symm.trans h2.2.2.2.1)
      have hraw := Option.some.inj (h1.2.2.2.2.symm.trans h2.2.2.2.2)
      rw [hraw, hd, hc, hl, hr]⟩
  | _, _, _ => none

private def findCanonBucket (cs : CanonState)
    (k : CanonKey) (v : CanonVal) (hk : CanonKeyOk cs.entries k v) :
    List Nat → Option (Σ cid : Nat, PLift (canonVal? cs.entries cid = some v))
  | [] => none
  | cid :: rest =>
    match hget : arrGet? cs.entries cid with
    | none => findCanonBucket cs k v hk rest
    | some (k', v') =>
      match canonKeyEq? k k' with
      | none => findCanonBucket cs k v hk rest
      | some ⟨hkEq⟩ =>
        have hk' : CanonKeyOk cs.entries k v' := hkEq ▸ (cs.hEntOk cid (k', v') hget)
        match matchCanonVal cs.entries k v' v hk' hk with
        | none => findCanonBucket cs k v hk rest
        | some ⟨hv⟩ =>
          some ⟨cid, ⟨by unfold canonVal?; rw [hget, hv]⟩⟩

private theorem arrGet?_push_self {α : Type} (a : Array α) (x : α) :
    arrGet? (a.push x) a.size = some x := by
  unfold arrGet?
  cases a with
  | mk xs =>
    change (if h : xs.length < (xs.concat x).length then
        some ((xs.concat x)[xs.length]'h) else none) = some x
    have hlen : xs.length < (xs.concat x).length := by
      rw [list_concat_length]; exact Nat.lt_succ_self xs.length
    rw [dif_pos hlen, list_getElem_concat_self xs x hlen]

private def internCanon (cs : CanonState)
    (k : CanonKey) (v : CanonVal) (hk : CanonKeyOk cs.entries k v) :
    Σ res : Nat × CanonState,
      PLift (canonVal? res.2.entries res.1 = some v ∧
        ∀ c u, canonVal? cs.entries c = some u → canonVal? res.2.entries c = some u) :=
  let bSize := if cs.buckets.size == 0 then 1 else cs.buckets.size
  let bIdx := (hashCanonKey k) % bSize
  let bucket := (arrGet? cs.buckets bIdx).getD []
  match findCanonBucket cs k v hk bucket with
  | some ⟨cid, ⟨hc⟩⟩ =>
    ⟨(cid, cs), ⟨hc, fun _ _ h => h⟩⟩
  | none =>
    let cid := cs.entries.size
    let entries' := cs.entries.push (k, v)
    let buckets' :=
      if entries'.size * 2 ≥ bSize then
        rehashCanonLoop entries' (mkCanonBuckets (bSize * 2)) entries'.size 0
      else
        arrSet cs.buckets bIdx (cid :: bucket)
    let hEnt' : ∀ i kv, arrGet? entries' i = some kv → CanonKeyOk entries' kv.1 kv.2 := by
      intro i kv hi
      cases arrGet?_push_cases cs.entries (k, v) i kv hi with
      | inl hEq => rw [hEq]; exact canonKeyOk_push cs.entries (k, v) (k, v) hk
      | inr hOld => exact canonKeyOk_push cs.entries kv (k, v) (cs.hEntOk i kv hOld)
    let hSelf : canonVal? entries' cid = some v := by
      unfold canonVal? entries'
      rw [arrGet?_push_self cs.entries (k, v)]
    ⟨(cid, ⟨entries', buckets', hEnt'⟩), ⟨hSelf, fun c u hc => canonVal?_push_of_some hc⟩⟩

private def canonMatchEntryVal (v : CanonVal) : CheckedEntry → Prop
  | .ob raw .. => v = .ob raw
  | .mor raw _ _ _ dom cod .. => v = .mor raw dom cod
  | .proof raw _ _ _ _ _ dom cod lhs rhs .. => v = .proof raw dom cod lhs rhs

private def MapSound (dagArr : Array CheckedEntry) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) : Prop :=
  ∀ (j : Nat) (cid : Nat), arrGet? idxMap j = some cid →
    ∃ e v, arrGet? dagArr j = some e ∧ canonVal? canon cid = some v ∧ canonMatchEntryVal v e

private theorem mapSound_canonPush {dagArr : Array CheckedEntry} {idxMap : Array Nat}
    {c1 c2 : Array (CanonKey × CanonVal)}
    (hMono : ∀ cid v, canonVal? c1 cid = some v → canonVal? c2 cid = some v)
    (hMap : MapSound dagArr idxMap c1) :
    MapSound dagArr idxMap c2 := by
  intro j cid hj
  rcases hMap j cid hj with ⟨e, v, he, hv, hm⟩
  exact ⟨e, v, he, hMono cid v hv, hm⟩

private def lookupRemapOb (dagArr : Array CheckedEntry) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dagArr idxMap canon)
    (idx : Nat) (raw : RawOb) (hRaw : getObRaw? dagArr idx = some raw) :
    Option (Σ cid : Nat, PLift (arrGet? idxMap idx = some cid ∧ canonOb? canon cid = some raw)) :=
  match hGet : arrGet? idxMap idx with
  | none => none
  | some cid =>
    have hFound : ∃ e v, arrGet? dagArr idx = some e ∧ canonVal? canon cid = some v ∧ canonMatchEntryVal v e :=
      hMap idx cid hGet
    some ⟨cid, ⟨by
      refine ⟨rfl, ?_⟩
      rcases hFound with ⟨e, v, he, hv, hm⟩
      unfold getObRaw? at hRaw
      rw [he] at hRaw
      cases e with
      | ob r _ _ _ =>
        rw [hm] at hv
        unfold canonOb?
        rw [hv, Option.some.inj hRaw]
      | mor _ _ _ _ _ _ _ _ => cases hRaw
      | proof _ _ _ _ _ _ _ _ _ _ _ _ => cases hRaw⟩⟩

private def lookupRemapMor (dagArr : Array CheckedEntry) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dagArr idxMap canon)
    (idx : Nat) (raw : RawMor) (hRaw : getMorRaw? dagArr idx = some raw) :
    Option (Σ cid : Nat, PLift (arrGet? idxMap idx = some cid ∧ canonMor? canon cid = some raw)) :=
  match hGet : arrGet? idxMap idx with
  | none => none
  | some cid =>
    have hFound := hMap idx cid hGet
    some ⟨cid, ⟨by
      refine ⟨rfl, ?_⟩
      rcases hFound with ⟨e, v, he, hv, hm⟩
      unfold getMorRaw? at hRaw
      rw [he] at hRaw
      cases e with
      | mor r _ _ _ _ _ _ _ =>
        rw [hm] at hv
        unfold canonMor?
        rw [hv, Option.some.inj hRaw]
      | ob _ _ _ _ => cases hRaw
      | proof _ _ _ _ _ _ _ _ _ _ _ _ => cases hRaw⟩⟩

private theorem mapSound_ob {dagArr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound dagArr idxMap canon)
    {idx cid : Nat} {raw : RawOb}
    (hRem : arrGet? idxMap idx = some cid) (hRaw : getObRaw? dagArr idx = some raw) :
    canonOb? canon cid = some raw := by
  rcases hMap idx cid hRem with ⟨e, v, he, hv, hm⟩
  unfold getObRaw? at hRaw
  rw [he] at hRaw
  cases e with
  | ob r _ _ _ =>
    rw [hm] at hv
    unfold canonOb?
    rw [hv, Option.some.inj hRaw]
  | mor _ _ _ _ _ _ _ _ => cases hRaw
  | proof _ _ _ _ _ _ _ _ _ _ _ _ => cases hRaw

private theorem mapSound_mor {dagArr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound dagArr idxMap canon)
    {idx cid : Nat} {raw : RawMor}
    (hRem : arrGet? idxMap idx = some cid) (hRaw : getMorRaw? dagArr idx = some raw) :
    canonMor? canon cid = some raw := by
  rcases hMap idx cid hRem with ⟨e, v, he, hv, hm⟩
  unfold getMorRaw? at hRaw
  rw [he] at hRaw
  cases e with
  | mor r _ _ _ _ _ _ _ =>
    rw [hm] at hv
    unfold canonMor?
    rw [hv, Option.some.inj hRaw]
  | ob _ _ _ _ => cases hRaw
  | proof _ _ _ _ _ _ _ _ _ _ _ _ => cases hRaw

private theorem mapSound_proof {dagArr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound dagArr idxMap canon)
    {idx cid : Nat} {raw : RawProof}
    (hRem : arrGet? idxMap idx = some cid) (hRaw : getProofRaw? dagArr idx = some raw) :
    canonProof? canon cid = some raw := by
  rcases hMap idx cid hRem with ⟨e, v, he, hv, hm⟩
  unfold getProofRaw? at hRaw
  rw [he] at hRaw
  cases e with
  | proof r _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hm] at hv
    unfold canonProof?
    rw [hv, Option.some.inj hRaw]
  | ob _ _ _ _ => cases hRaw
  | mor _ _ _ _ _ _ _ _ => cases hRaw

private theorem bOpt_eq {α β : Type} {o : Option α} {a : α} {k : α → Option β} {y : β}
    (ho : o = some a) (hk : k a = some y) : bOpt o k = some y := by
  rw [ho]; exact hk

private theorem split_ob {arr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound arr idxMap canon)
    {idx : Nat} {α : Type} {kRem : Nat → Option α} {vRem : α}
    {kDec : RawOb → Option RawProof} {raw : RawProof}
    (hRem : bOpt (arrGet? idxMap idx) kRem = some vRem)
    (hDec : bOpt (getObRaw? arr idx) kDec = some raw) :
    ∃ cid r, canonOb? canon cid = some r ∧ kRem cid = some vRem ∧ kDec r = some raw := by
  cases h1 : arrGet? idxMap idx with
  | none => rw [h1] at hRem; cases hRem
  | some cid =>
    cases h2 : getObRaw? arr idx with
    | none => rw [h2] at hDec; cases hDec
    | some r =>
      rw [h1] at hRem; rw [h2] at hDec
      exact ⟨cid, r, mapSound_ob hMap h1 h2, hRem, hDec⟩

private theorem split_mor {arr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound arr idxMap canon)
    {idx : Nat} {α : Type} {kRem : Nat → Option α} {vRem : α}
    {kDec : RawMor → Option RawProof} {raw : RawProof}
    (hRem : bOpt (arrGet? idxMap idx) kRem = some vRem)
    (hDec : bOpt (getMorRaw? arr idx) kDec = some raw) :
    ∃ cid r, canonMor? canon cid = some r ∧ kRem cid = some vRem ∧ kDec r = some raw := by
  cases h1 : arrGet? idxMap idx with
  | none => rw [h1] at hRem; cases hRem
  | some cid =>
    cases h2 : getMorRaw? arr idx with
    | none => rw [h2] at hDec; cases hDec
    | some r =>
      rw [h1] at hRem; rw [h2] at hDec
      exact ⟨cid, r, mapSound_mor hMap h1 h2, hRem, hDec⟩

private theorem split_pr {arr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound arr idxMap canon)
    {idx : Nat} {α : Type} {kRem : Nat → Option α} {vRem : α}
    {kDec : RawProof → Option RawProof} {raw : RawProof}
    (hRem : bOpt (arrGet? idxMap idx) kRem = some vRem)
    (hDec : bOpt (getProofRaw? arr idx) kDec = some raw) :
    ∃ cid r, canonProof? canon cid = some r ∧ kRem cid = some vRem ∧ kDec r = some raw := by
  cases h1 : arrGet? idxMap idx with
  | none => rw [h1] at hRem; cases hRem
  | some cid =>
    cases h2 : getProofRaw? arr idx with
    | none => rw [h2] at hDec; cases hDec
    | some r =>
      rw [h1] at hRem; rw [h2] at hDec
      exact ⟨cid, r, mapSound_proof hMap h1 h2, hRem, hDec⟩

private def lookupRemapProof (dagArr : Array CheckedEntry) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dagArr idxMap canon)
    (idx : Nat) (raw : RawProof) (hRaw : getProofRaw? dagArr idx = some raw) :
    Option (Σ cid : Nat, PLift (canonProof? canon cid = some raw)) :=
  match hGet : arrGet? idxMap idx with
  | none => none
  | some cid =>
    have hFound := hMap idx cid hGet
    some ⟨cid, ⟨by
      refine ?_
      rcases hFound with ⟨e, v, he, hv, hm⟩
      unfold getProofRaw? at hRaw
      rw [he] at hRaw
      cases e with
      | proof r _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hm] at hv
        unfold canonProof?
        rw [hv, Option.some.inj hRaw]
      | ob _ _ _ _ => cases hRaw
      | mor _ _ _ _ _ _ _ _ => cases hRaw⟩⟩

private def remapDagOb (dagArr : Array CheckedEntry) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dagArr idxMap canon)
    (s : DagOb) (raw : RawOb) (hDec : decodeDagOb dagArr s = some raw) :
    Option (Σ s' : DagOb, PLift (decodeCanonOb canon s' = some raw)) :=
  match s with
  | .top => some ⟨.top, ⟨hDec⟩⟩
  | .nat => some ⟨.nat, ⟨hDec⟩⟩
  | .omega => some ⟨.omega, ⟨hDec⟩⟩
  | .exp yIdx xIdx =>
    match hy : getObRaw? dagArr yIdx with
    | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hy] at hDec; cases hDec)
    | some Y =>
      match hx : getObRaw? dagArr xIdx with
      | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hy, hx] at hDec; cases hDec)
      | some X =>
        have hEq : raw = .exp Y X := by
          dsimp only [decodeDagOb] at hDec; rw [hy, hx] at hDec; exact (Option.some.inj hDec).symm
        match lookupRemapOb dagArr idxMap canon hMap yIdx Y hy,
              lookupRemapOb dagArr idxMap canon hMap xIdx X hx with
        | some ⟨yc, ⟨_, hyc⟩⟩, some ⟨xc, ⟨_, hxc⟩⟩ =>
          some ⟨.exp yc xc, ⟨by dsimp only [decodeCanonOb]; rw [hyc, hxc, hEq]⟩⟩
        | _, _ => none
  | .fib xIdx yIdx sIdx fIdx gIdx =>
    match hx : getObRaw? dagArr xIdx with
    | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr yIdx with
      | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hs : getObRaw? dagArr sIdx with
        | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hx, hy, hs] at hDec; cases hDec)
        | some S =>
          match hf : getMorRaw? dagArr fIdx with
          | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hx, hy, hs, hf] at hDec; cases hDec)
          | some f =>
            match hg : getMorRaw? dagArr gIdx with
            | none => False.elim (by dsimp only [decodeDagOb] at hDec; rw [hx, hy, hs, hf, hg] at hDec; cases hDec)
            | some g =>
              have hEq : raw = .fib X Y S f g := by
                dsimp only [decodeDagOb] at hDec; rw [hx, hy, hs, hf, hg] at hDec
                exact (Option.some.inj hDec).symm
              match lookupRemapOb dagArr idxMap canon hMap xIdx X hx,
                    lookupRemapOb dagArr idxMap canon hMap yIdx Y hy,
                    lookupRemapOb dagArr idxMap canon hMap sIdx S hs,
                    lookupRemapMor dagArr idxMap canon hMap fIdx f hf,
                    lookupRemapMor dagArr idxMap canon hMap gIdx g hg with
              | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨sc, ⟨_, hsc⟩⟩,
                some ⟨fc, ⟨_, hfc⟩⟩, some ⟨gc, ⟨_, hgc⟩⟩ =>
                some ⟨.fib xc yc sc fc gc, ⟨by
                  dsimp only [decodeCanonOb]; rw [hxc, hyc, hsc, hfc, hgc, hEq]⟩⟩
              | _, _, _, _, _ => none

private def remapDagMor (dagArr : Array CheckedEntry) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dagArr idxMap canon)
    (s : DagMor) (raw : RawMor) (hDec : decodeDagMor dagArr s = some raw) :
    Option (Σ s' : DagMor, PLift (decodeCanonMor canon s' = some raw)) :=
  match s with
  | .zero => some ⟨.zero, ⟨hDec⟩⟩
  | .suc => some ⟨.suc, ⟨hDec⟩⟩
  | .true => some ⟨.true, ⟨hDec⟩⟩
  | .id x =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      have hEq : raw = .id X := by
        dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; exact (Option.some.inj hDec).symm
      match lookupRemapOb dagArr idxMap canon hMap x X hx with
      | some ⟨xc, ⟨_, hxc⟩⟩ => some ⟨.id xc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hEq]⟩⟩
      | none => none
  | .bang x =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      have hEq : raw = .bang X := by
        dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; exact (Option.some.inj hDec).symm
      match lookupRemapOb dagArr idxMap canon hMap x X hx with
      | some ⟨xc, ⟨_, hxc⟩⟩ => some ⟨.bang xc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hEq]⟩⟩
      | none => none
  | .comp x y z f g =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hz : getObRaw? dagArr z with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz] at hDec; cases hDec)
        | some Z =>
          match hf : getMorRaw? dagArr f with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz, hf] at hDec; cases hDec)
          | some fR =>
            match hg : getMorRaw? dagArr g with
            | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz, hf, hg] at hDec; cases hDec)
            | some gR =>
              have hEq : raw = .comp X Y Z fR gR := by
                dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz, hf, hg] at hDec
                exact (Option.some.inj hDec).symm
              match lookupRemapOb dagArr idxMap canon hMap x X hx,
                    lookupRemapOb dagArr idxMap canon hMap y Y hy,
                    lookupRemapOb dagArr idxMap canon hMap z Z hz,
                    lookupRemapMor dagArr idxMap canon hMap f fR hf,
                    lookupRemapMor dagArr idxMap canon hMap g gR hg with
              | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨zc, ⟨_, hzc⟩⟩,
                some ⟨fc, ⟨_, hfc⟩⟩, some ⟨gc, ⟨_, hgc⟩⟩ =>
                some ⟨.comp xc yc zc fc gc, ⟨by
                  dsimp only [decodeCanonMor]; rw [hxc, hyc, hzc, hfc, hgc, hEq]⟩⟩
              | _, _, _, _, _ => none
  | .pi1 x y s f g =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hs : getObRaw? dagArr s with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs] at hDec; cases hDec)
        | some S =>
          match hf : getMorRaw? dagArr f with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hf] at hDec; cases hDec)
          | some fR =>
            match hg : getMorRaw? dagArr g with
            | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hf, hg] at hDec; cases hDec)
            | some gR =>
              have hEq : raw = .pi1 X Y S fR gR := by
                dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hf, hg] at hDec
                exact (Option.some.inj hDec).symm
              match lookupRemapOb dagArr idxMap canon hMap x X hx,
                    lookupRemapOb dagArr idxMap canon hMap y Y hy,
                    lookupRemapOb dagArr idxMap canon hMap s S hs,
                    lookupRemapMor dagArr idxMap canon hMap f fR hf,
                    lookupRemapMor dagArr idxMap canon hMap g gR hg with
              | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨sc, ⟨_, hsc⟩⟩,
                some ⟨fc, ⟨_, hfc⟩⟩, some ⟨gc, ⟨_, hgc⟩⟩ =>
                some ⟨.pi1 xc yc sc fc gc, ⟨by
                  dsimp only [decodeCanonMor]; rw [hxc, hyc, hsc, hfc, hgc, hEq]⟩⟩
              | _, _, _, _, _ => none
  | .pi2 x y s f g =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hs : getObRaw? dagArr s with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs] at hDec; cases hDec)
        | some S =>
          match hf : getMorRaw? dagArr f with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hf] at hDec; cases hDec)
          | some fR =>
            match hg : getMorRaw? dagArr g with
            | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hf, hg] at hDec; cases hDec)
            | some gR =>
              have hEq : raw = .pi2 X Y S fR gR := by
                dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hf, hg] at hDec
                exact (Option.some.inj hDec).symm
              match lookupRemapOb dagArr idxMap canon hMap x X hx,
                    lookupRemapOb dagArr idxMap canon hMap y Y hy,
                    lookupRemapOb dagArr idxMap canon hMap s S hs,
                    lookupRemapMor dagArr idxMap canon hMap f fR hf,
                    lookupRemapMor dagArr idxMap canon hMap g gR hg with
              | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨sc, ⟨_, hsc⟩⟩,
                some ⟨fc, ⟨_, hfc⟩⟩, some ⟨gc, ⟨_, hgc⟩⟩ =>
                some ⟨.pi2 xc yc sc fc gc, ⟨by
                  dsimp only [decodeCanonMor]; rw [hxc, hyc, hsc, hfc, hgc, hEq]⟩⟩
              | _, _, _, _, _ => none
  | .fib x y s z f g u v p =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hs : getObRaw? dagArr s with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs] at hDec; cases hDec)
        | some S =>
          match hz : getObRaw? dagArr z with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz] at hDec; cases hDec)
          | some Z =>
            match hf : getMorRaw? dagArr f with
            | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz, hf] at hDec; cases hDec)
            | some fR =>
              match hg : getMorRaw? dagArr g with
              | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz, hf, hg] at hDec; cases hDec)
              | some gR =>
                match hu : getMorRaw? dagArr u with
                | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz, hf, hg, hu] at hDec; cases hDec)
                | some uR =>
                  match hv : getMorRaw? dagArr v with
                  | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz, hf, hg, hu, hv] at hDec; cases hDec)
                  | some vR =>
                    match hp : getProofRaw? dagArr p with
                    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at hDec; cases hDec)
                    | some pR =>
                      have hEq : raw = .fib X Y S Z fR gR uR vR pR := by
                        dsimp only [decodeDagMor] at hDec; rw [hx, hy, hs, hz, hf, hg, hu, hv, hp] at hDec
                        exact (Option.some.inj hDec).symm
                      match lookupRemapOb dagArr idxMap canon hMap x X hx,
                            lookupRemapOb dagArr idxMap canon hMap y Y hy,
                            lookupRemapOb dagArr idxMap canon hMap s S hs,
                            lookupRemapOb dagArr idxMap canon hMap z Z hz,
                            lookupRemapMor dagArr idxMap canon hMap f fR hf,
                            lookupRemapMor dagArr idxMap canon hMap g gR hg,
                            lookupRemapMor dagArr idxMap canon hMap u uR hu,
                            lookupRemapMor dagArr idxMap canon hMap v vR hv,
                            lookupRemapProof dagArr idxMap canon hMap p pR hp with
                      | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨sc, ⟨_, hsc⟩⟩, some ⟨zc, ⟨_, hzc⟩⟩,
                        some ⟨fc, ⟨_, hfc⟩⟩, some ⟨gc, ⟨_, hgc⟩⟩, some ⟨uc, ⟨_, huc⟩⟩,
                        some ⟨vc, ⟨_, hvc⟩⟩, some ⟨pc, ⟨hpc⟩⟩ =>
                        some ⟨.fib xc yc sc zc fc gc uc vc pc, ⟨by
                          dsimp only [decodeCanonMor]
                          rw [hxc, hyc, hsc, hzc, hfc, hgc, huc, hvc, hpc, hEq]⟩⟩
                      | _, _, _, _, _, _, _, _, _ => none
  | .eval x y =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        have hEq : raw = .eval X Y := by
          dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; exact (Option.some.inj hDec).symm
        match lookupRemapOb dagArr idxMap canon hMap x X hx,
              lookupRemapOb dagArr idxMap canon hMap y Y hy with
        | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩ =>
          some ⟨.eval xc yc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hyc, hEq]⟩⟩
        | _, _ => none
  | .curry x y z f =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hz : getObRaw? dagArr z with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz] at hDec; cases hDec)
        | some Z =>
          match hf : getMorRaw? dagArr f with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz, hf] at hDec; cases hDec)
          | some fR =>
            have hEq : raw = .curry X Y Z fR := by
              dsimp only [decodeDagMor] at hDec; rw [hx, hy, hz, hf] at hDec
              exact (Option.some.inj hDec).symm
            match lookupRemapOb dagArr idxMap canon hMap x X hx,
                  lookupRemapOb dagArr idxMap canon hMap y Y hy,
                  lookupRemapOb dagArr idxMap canon hMap z Z hz,
                  lookupRemapMor dagArr idxMap canon hMap f fR hf with
            | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨zc, ⟨_, hzc⟩⟩, some ⟨fc, ⟨_, hfc⟩⟩ =>
              some ⟨.curry xc yc zc fc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hyc, hzc, hfc, hEq]⟩⟩
            | _, _, _, _ => none
  | .natRec x z s =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hz : getMorRaw? dagArr z with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hz] at hDec; cases hDec)
      | some zR =>
        match hs : getMorRaw? dagArr s with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hz, hs] at hDec; cases hDec)
        | some sR =>
          have hEq : raw = .natRec X zR sR := by
            dsimp only [decodeDagMor] at hDec; rw [hx, hz, hs] at hDec; exact (Option.some.inj hDec).symm
          match lookupRemapOb dagArr idxMap canon hMap x X hx,
                lookupRemapMor dagArr idxMap canon hMap z zR hz,
                lookupRemapMor dagArr idxMap canon hMap s sR hs with
          | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨zc, ⟨_, hzc⟩⟩, some ⟨sc, ⟨_, hsc⟩⟩ =>
            some ⟨.natRec xc zc sc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hzc, hsc, hEq]⟩⟩
          | _, _, _ => none
  | .chi x y f m =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hf : getMorRaw? dagArr f with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hf] at hDec; cases hDec)
        | some fR =>
          match hm : getProofRaw? dagArr m with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hf, hm] at hDec; cases hDec)
          | some mR =>
            have hEq : raw = .chi X Y fR mR := by
              dsimp only [decodeDagMor] at hDec; rw [hx, hy, hf, hm] at hDec; exact (Option.some.inj hDec).symm
            match lookupRemapOb dagArr idxMap canon hMap x X hx,
                  lookupRemapOb dagArr idxMap canon hMap y Y hy,
                  lookupRemapMor dagArr idxMap canon hMap f fR hf,
                  lookupRemapProof dagArr idxMap canon hMap m mR hm with
            | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨fc, ⟨_, hfc⟩⟩, some ⟨mc, ⟨hmc⟩⟩ =>
              some ⟨.chi xc yc fc mc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hyc, hfc, hmc, hEq]⟩⟩
            | _, _, _, _ => none
  | .omega x y f m =>
    match hx : getObRaw? dagArr x with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx] at hDec; cases hDec)
    | some X =>
      match hy : getObRaw? dagArr y with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy] at hDec; cases hDec)
      | some Y =>
        match hf : getMorRaw? dagArr f with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hf] at hDec; cases hDec)
        | some fR =>
          match hm : getProofRaw? dagArr m with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hx, hy, hf, hm] at hDec; cases hDec)
          | some mR =>
            have hEq : raw = .omega X Y fR mR := by
              dsimp only [decodeDagMor] at hDec; rw [hx, hy, hf, hm] at hDec; exact (Option.some.inj hDec).symm
            match lookupRemapOb dagArr idxMap canon hMap x X hx,
                  lookupRemapOb dagArr idxMap canon hMap y Y hy,
                  lookupRemapMor dagArr idxMap canon hMap f fR hf,
                  lookupRemapProof dagArr idxMap canon hMap m mR hm with
            | some ⟨xc, ⟨_, hxc⟩⟩, some ⟨yc, ⟨_, hyc⟩⟩, some ⟨fc, ⟨_, hfc⟩⟩, some ⟨mc, ⟨hmc⟩⟩ =>
              some ⟨.omega xc yc fc mc, ⟨by dsimp only [decodeCanonMor]; rw [hxc, hyc, hfc, hmc, hEq]⟩⟩
            | _, _, _, _ => none
  | .im e b p =>
    match he : getObRaw? dagArr e with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [he] at hDec; cases hDec)
    | some E =>
      match hb : getObRaw? dagArr b with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [he, hb] at hDec; cases hDec)
      | some B =>
        match hp : getMorRaw? dagArr p with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [he, hb, hp] at hDec; cases hDec)
        | some pR =>
          have hEq : raw = .im E B pR := by
            dsimp only [decodeDagMor] at hDec; rw [he, hb, hp] at hDec; exact (Option.some.inj hDec).symm
          match lookupRemapOb dagArr idxMap canon hMap e E he,
                lookupRemapOb dagArr idxMap canon hMap b B hb,
                lookupRemapMor dagArr idxMap canon hMap p pR hp with
          | some ⟨ec, ⟨_, hec⟩⟩, some ⟨bc, ⟨_, hbc⟩⟩, some ⟨pc, ⟨_, hpc⟩⟩ =>
            some ⟨.im ec bc pc, ⟨by dsimp only [decodeCanonMor]; rw [hec, hbc, hpc, hEq]⟩⟩
          | _, _, _ => none
  | .imDescParam p e b z pr f hM =>
    match hp : getObRaw? dagArr p with
    | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp] at hDec; cases hDec)
    | some P =>
      match he : getObRaw? dagArr e with
      | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp, he] at hDec; cases hDec)
      | some E =>
        match hb : getObRaw? dagArr b with
        | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp, he, hb] at hDec; cases hDec)
        | some B =>
          match hz : getObRaw? dagArr z with
          | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp, he, hb, hz] at hDec; cases hDec)
          | some Z =>
            match hpr : getMorRaw? dagArr pr with
            | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp, he, hb, hz, hpr] at hDec; cases hDec)
            | some prR =>
              match hf : getMorRaw? dagArr f with
              | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp, he, hb, hz, hpr, hf] at hDec; cases hDec)
              | some fR =>
                match hh : getProofRaw? dagArr hM with
                | none => False.elim (by dsimp only [decodeDagMor] at hDec; rw [hp, he, hb, hz, hpr, hf, hh] at hDec; cases hDec)
                | some hR =>
                  have hEq : raw = .imDescParam P E B Z prR fR hR := by
                    dsimp only [decodeDagMor] at hDec; rw [hp, he, hb, hz, hpr, hf, hh] at hDec
                    exact (Option.some.inj hDec).symm
                  match lookupRemapOb dagArr idxMap canon hMap p P hp,
                        lookupRemapOb dagArr idxMap canon hMap e E he,
                        lookupRemapOb dagArr idxMap canon hMap b B hb,
                        lookupRemapOb dagArr idxMap canon hMap z Z hz,
                        lookupRemapMor dagArr idxMap canon hMap pr prR hpr,
                        lookupRemapMor dagArr idxMap canon hMap f fR hf,
                        lookupRemapProof dagArr idxMap canon hMap hM hR hh with
                  | some ⟨pc, ⟨_, hpc⟩⟩, some ⟨ec, ⟨_, hec⟩⟩, some ⟨bc, ⟨_, hbc⟩⟩, some ⟨zc, ⟨_, hzc⟩⟩,
                    some ⟨prc, ⟨_, hprc⟩⟩, some ⟨fc, ⟨_, hfc⟩⟩, some ⟨hc, ⟨hhc⟩⟩ =>
                    some ⟨.imDescParam pc ec bc zc prc fc hc, ⟨by
                      dsimp only [decodeCanonMor]
                      rw [hpc, hec, hbc, hzc, hprc, hfc, hhc, hEq]⟩⟩
                  | _, _, _, _, _, _, _ => none

private def remapProofSkelShape (idxMap : Array Nat) : DagProofSkel → Option DagProofSkel
  | .refl x y f =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => some (.refl x' y' f')
  | .sym x y f g p =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap g) fun g' =>
        bOpt (arrGet? idxMap p) fun p' => some (.sym x' y' f' g' p')
  | .trans x y f g h p q =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap g) fun g' =>
        bOpt (arrGet? idxMap h) fun h' => bOpt (arrGet? idxMap p) fun p' =>
          bOpt (arrGet? idxMap q) fun q' => some (.trans x' y' f' g' h' p' q')
  | .cong x y z f1 f2 g1 g2 p q =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap z) fun z' => bOpt (arrGet? idxMap f1) fun f1' =>
        bOpt (arrGet? idxMap f2) fun f2' => bOpt (arrGet? idxMap g1) fun g1' =>
          bOpt (arrGet? idxMap g2) fun g2' => bOpt (arrGet? idxMap p) fun p' =>
            bOpt (arrGet? idxMap q) fun q' => some (.cong x' y' z' f1' f2' g1' g2' p' q')
  | .ass x y z u f g h =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap z) fun z' => bOpt (arrGet? idxMap u) fun u' =>
        bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap g) fun g' =>
          bOpt (arrGet? idxMap h) fun h' => some (.ass x' y' z' u' f' g' h')
  | .leftId x y f =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => some (.leftId x' y' f')
  | .rightId x y f =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => some (.rightId x' y' f')
  | .term x f g =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap f) fun f' =>
      bOpt (arrGet? idxMap g) fun g' => some (.term x' f' g')
  | .pi1Pi2 x y s f g =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap s) fun s' => bOpt (arrGet? idxMap f) fun f' =>
        bOpt (arrGet? idxMap g) fun g' => some (.pi1Pi2 x' y' s' f' g')
  | .fib1 x y s z f g u v p =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap s) fun s' => bOpt (arrGet? idxMap z) fun z' =>
        bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap g) fun g' =>
          bOpt (arrGet? idxMap u) fun u' => bOpt (arrGet? idxMap v) fun v' =>
            bOpt (arrGet? idxMap p) fun p' => some (.fib1 x' y' s' z' f' g' u' v' p')
  | .fib2 x y s z f g u v p =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap s) fun s' => bOpt (arrGet? idxMap z) fun z' =>
        bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap g) fun g' =>
          bOpt (arrGet? idxMap u) fun u' => bOpt (arrGet? idxMap v) fun v' =>
            bOpt (arrGet? idxMap p) fun p' => some (.fib2 x' y' s' z' f' g' u' v' p')
  | .fibUnique x y s z f g a b p1 p2 =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap s) fun s' => bOpt (arrGet? idxMap z) fun z' =>
        bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap g) fun g' =>
          bOpt (arrGet? idxMap a) fun a' => bOpt (arrGet? idxMap b) fun b' =>
            bOpt (arrGet? idxMap p1) fun p1' => bOpt (arrGet? idxMap p2) fun p2' =>
              some (.fibUnique x' y' s' z' f' g' a' b' p1' p2')
  | .curryEval x y z f q =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap z) fun z' => bOpt (arrGet? idxMap f) fun f' =>
        bOpt (arrGet? idxMap q) fun q' => some (.curryEval x' y' z' f' q')
  | .curryUnique x y z f g q p =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap z) fun z' => bOpt (arrGet? idxMap f) fun f' =>
        bOpt (arrGet? idxMap g) fun g' => bOpt (arrGet? idxMap q) fun q' =>
          bOpt (arrGet? idxMap p) fun p' => some (.curryUnique x' y' z' f' g' q' p')
  | .recZ x z s =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap z) fun z' =>
      bOpt (arrGet? idxMap s) fun s' => some (.recZ x' z' s')
  | .recS x z s =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap z) fun z' =>
      bOpt (arrGet? idxMap s) fun s' => some (.recS x' z' s')
  | .recUnique x z s f pz ps =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap z) fun z' =>
      bOpt (arrGet? idxMap s) fun s' => bOpt (arrGet? idxMap f) fun f' =>
        bOpt (arrGet? idxMap pz) fun pz' => bOpt (arrGet? idxMap ps) fun ps' =>
          some (.recUnique x' z' s' f' pz' ps')
  | .chiComm x y f m =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap m) fun m' =>
        some (.chiComm x' y' f' m')
  | .omegaFactor x y f m =>
    bOpt (arrGet? idxMap x) fun x' => bOpt (arrGet? idxMap y) fun y' =>
      bOpt (arrGet? idxMap f) fun f' => bOpt (arrGet? idxMap m) fun m' =>
        some (.omegaFactor x' y' f' m')
  | .chiUnique y f g u v p1 p2 =>
    bOpt (arrGet? idxMap y) fun y' => bOpt (arrGet? idxMap f) fun f' =>
      bOpt (arrGet? idxMap g) fun g' => bOpt (arrGet? idxMap u) fun u' =>
        bOpt (arrGet? idxMap v) fun v' => bOpt (arrGet? idxMap p1) fun p1' =>
          bOpt (arrGet? idxMap p2) fun p2' => some (.chiUnique y' f' g' u' v' p1' p2')
  | .imIntro e b p =>
    bOpt (arrGet? idxMap e) fun e' => bOpt (arrGet? idxMap b) fun b' =>
      bOpt (arrGet? idxMap p) fun p' => some (.imIntro e' b' p')
  | .imElim e b p psi h =>
    bOpt (arrGet? idxMap e) fun e' => bOpt (arrGet? idxMap b) fun b' =>
      bOpt (arrGet? idxMap p) fun p' => bOpt (arrGet? idxMap psi) fun psi' =>
        bOpt (arrGet? idxMap h) fun h' => some (.imElim e' b' p' psi' h')
  | .imElimParam pOb e b pr rho h =>
    bOpt (arrGet? idxMap pOb) fun pOb' => bOpt (arrGet? idxMap e) fun e' =>
      bOpt (arrGet? idxMap b) fun b' => bOpt (arrGet? idxMap pr) fun pr' =>
        bOpt (arrGet? idxMap rho) fun rho' => bOpt (arrGet? idxMap h) fun h' =>
          some (.imElimParam pOb' e' b' pr' rho' h')
  | .imDescParamBeta pOb e b z pr f hResp =>
    bOpt (arrGet? idxMap pOb) fun pOb' => bOpt (arrGet? idxMap e) fun e' =>
      bOpt (arrGet? idxMap b) fun b' => bOpt (arrGet? idxMap z) fun z' =>
        bOpt (arrGet? idxMap pr) fun pr' => bOpt (arrGet? idxMap f) fun f' =>
          bOpt (arrGet? idxMap hResp) fun hResp' =>
            some (.imDescParamBeta pOb' e' b' z' pr' f' hResp')
  | .diagElim g x m t u h =>
    bOpt (arrGet? idxMap g) fun g' => bOpt (arrGet? idxMap x) fun x' =>
      bOpt (arrGet? idxMap m) fun m' => bOpt (arrGet? idxMap t) fun t' =>
        bOpt (arrGet? idxMap u) fun u' => bOpt (arrGet? idxMap h) fun h' =>
          some (.diagElim g' x' m' t' u' h')

private theorem decodeCanonProof_of_remap {arr : Array CheckedEntry} {idxMap : Array Nat}
    {canon : Array (CanonKey × CanonVal)} (hMap : MapSound arr idxMap canon) :
    ∀ {s s' : DagProofSkel} {raw : RawProof},
      remapProofSkelShape idxMap s = some s' →
      decodeDagProof arr s = some raw →
      decodeCanonProof canon s' = some raw
  | .refl _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf hDec))
  | .sym _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf (bOpt_eq hg (bOpt_eq hp hDec))))
  | .trans _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hh, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hq, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf (bOpt_eq hg (bOpt_eq hh (bOpt_eq hp (bOpt_eq hq hDec))))))
  | .cong _ _ _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf1, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf2, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg1, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg2, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hq, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hz (bOpt_eq hf1 (bOpt_eq hf2
      (bOpt_eq hg1 (bOpt_eq hg2 (bOpt_eq hp (bOpt_eq hq hDec))))))))
  | .ass _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hu, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hh, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hz (bOpt_eq hu (bOpt_eq hf (bOpt_eq hg (bOpt_eq hh hDec))))))
  | .leftId _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf hDec))
  | .rightId _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf hDec))
  | .term _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hf (bOpt_eq hg hDec))
  | .pi1Pi2 _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hs (bOpt_eq hf (bOpt_eq hg hDec))))
  | .fib1 _ _ _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hu, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hv, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hs (bOpt_eq hz (bOpt_eq hf
      (bOpt_eq hg (bOpt_eq hu (bOpt_eq hv (bOpt_eq hp hDec))))))))
  | .fib2 _ _ _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hu, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hv, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hs (bOpt_eq hz (bOpt_eq hf
      (bOpt_eq hg (bOpt_eq hu (bOpt_eq hv (bOpt_eq hp hDec))))))))
  | .fibUnique _ _ _ _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, ha, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hb, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp1, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp2, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hs (bOpt_eq hz (bOpt_eq hf
      (bOpt_eq hg (bOpt_eq ha (bOpt_eq hb (bOpt_eq hp1 (bOpt_eq hp2 hDec)))))))))
  | .curryEval _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hq, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hz (bOpt_eq hf (bOpt_eq hq hDec))))
  | .curryUnique _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hq, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hz (bOpt_eq hf (bOpt_eq hg (bOpt_eq hq (bOpt_eq hp hDec))))))
  | .recZ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hz (bOpt_eq hs hDec))
  | .recS _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hz (bOpt_eq hs hDec))
  | .recUnique _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hs, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hpz, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hps, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hz (bOpt_eq hs (bOpt_eq hf (bOpt_eq hpz (bOpt_eq hps hDec)))))
  | .chiComm _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hm, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf (bOpt_eq hm hDec)))
  | .omegaFactor _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hm, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hx (bOpt_eq hy (bOpt_eq hf (bOpt_eq hm hDec)))
  | .chiUnique _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hy, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hu, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hv, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp1, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hp2, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hy (bOpt_eq hf (bOpt_eq hg (bOpt_eq hu (bOpt_eq hv (bOpt_eq hp1 (bOpt_eq hp2 hDec))))))
  | .imIntro _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, he, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hb, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq he (bOpt_eq hb (bOpt_eq hp hDec))
  | .imElim _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, he, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hb, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hp, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hpsi, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hh, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq he (bOpt_eq hb (bOpt_eq hp (bOpt_eq hpsi (bOpt_eq hh hDec))))
  | .imElimParam _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hpOb, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, he, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hb, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hpr, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hrho, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hh, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hpOb (bOpt_eq he (bOpt_eq hb (bOpt_eq hpr (bOpt_eq hrho (bOpt_eq hh hDec)))))
  | .imDescParamBeta _ _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hpOb, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, he, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hb, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hz, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hpr, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hf, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hh, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hpOb (bOpt_eq he (bOpt_eq hb (bOpt_eq hz (bOpt_eq hpr (bOpt_eq hf (bOpt_eq hh hDec))))))
  | .diagElim _ _ _ _ _ _, _, _, hRem, hDec => by
    dsimp only [remapProofSkelShape] at hRem; dsimp only [decodeDagProof, decodeProofWith] at hDec
    rcases split_ob hMap hRem hDec with ⟨_, _, hg, hRem, hDec⟩
    rcases split_ob hMap hRem hDec with ⟨_, _, hx, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hm, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, ht, hRem, hDec⟩
    rcases split_mor hMap hRem hDec with ⟨_, _, hu, hRem, hDec⟩
    rcases split_pr hMap hRem hDec with ⟨_, _, hh, hRem, hDec⟩
    cases (Option.some.inj hRem)
    dsimp only [decodeCanonProof, decodeProofWith]
    exact bOpt_eq hg (bOpt_eq hx (bOpt_eq hm (bOpt_eq ht (bOpt_eq hu (bOpt_eq hh hDec)))))

private theorem arrGet?_push_eq_or_old {α : Type} (a : Array α) (x : α) (j : Nat) (v : α)
    (h : arrGet? (a.push x) j = some v) :
    (j = a.size ∧ v = x) ∨ arrGet? a j = some v := by
  unfold arrGet? at h ⊢
  cases a with
  | mk xs =>
    change (if h' : j < (xs.concat x).length then some ((xs.concat x)[j]'h') else none) = some v at h
    change (j = xs.length ∧ v = x) ∨ (if h' : j < xs.length then some (xs[j]'h') else none) = some v
    split at h
    · rename_i hlt2
      have hlen : j < xs.length + 1 := by rw [← list_concat_length]; exact hlt2
      match Nat.decLt j xs.length with
      | isTrue hlt =>
        right
        rw [dif_pos hlt]
        rw [list_getElem_concat_left xs x j hlt hlt2] at h
        exact h
      | isFalse hnot =>
        left
        have hj : j = xs.length := Nat.le_antisymm (Nat.le_of_lt_succ hlen) (Nat.le_of_not_lt hnot)
        refine ⟨hj, ?_⟩
        subst hj
        rw [list_getElem_concat_self xs x hlt2] at h
        exact (Option.some.inj h).symm
    · cases h

private theorem array_push_size {α : Type} (a : Array α) (x : α) :
    (a.push x).size = a.size + 1 := by
  cases a with
  | mk xs => exact list_concat_length xs x

private def mapEntryToCanon (dag : CheckedDag)
    (i : Nat) (e : CheckedEntry) (he : arrGet? dag.arr i = some e)
    (idxMap : Array Nat) (hSize : idxMap.size = i)
    (cs : CanonState) (hMap : MapSound dag.arr idxMap cs.entries) :
    Option (Σ cs' : CanonState, Σ idxMap' : Array Nat,
      PLift (idxMap'.size = i + 1 ∧ MapSound dag.arr idxMap' cs'.entries ∧
        ∀ c u, canonVal? cs.entries c = some u → canonVal? cs'.entries c = some u)) :=
  let pushMap (e' : CheckedEntry) (he' : arrGet? dag.arr i = some e')
      (cid : Nat) (cs' : CanonState) (v : CanonVal)
      (hc : canonVal? cs'.entries cid = some v) (hm : canonMatchEntryVal v e')
      (hMono : ∀ c u, canonVal? cs.entries c = some u → canonVal? cs'.entries c = some u) :
      Σ idxMap' : Array Nat,
        PLift (idxMap'.size = i + 1 ∧ MapSound dag.arr idxMap' cs'.entries ∧
          ∀ c u, canonVal? cs.entries c = some u → canonVal? cs'.entries c = some u) :=
    let idxMap' := idxMap.push cid
    ⟨idxMap', ⟨by
      refine ⟨(array_push_size idxMap cid).trans (congrArg Nat.succ hSize), ?_, hMono⟩
      intro j c hj
      cases arrGet?_push_eq_or_old idxMap cid j c hj with
      | inl hTop =>
        rcases hTop with ⟨hJ, hC⟩
        rw [hJ, hSize, hC]
        exact ⟨e', v, he', hc, hm⟩
      | inr hOld =>
        exact mapSound_canonPush hMono hMap j c hOld⟩⟩
  match hE : e with
  | .ob raw skel hWf hP =>
    have hDec : decodeDagOb dag.arr skel = some raw :=
      dag.hCons i (.ob raw skel hWf hP) he
    match remapDagOb dag.arr idxMap cs.entries hMap skel raw hDec with
    | none => none
    | some ⟨skel', ⟨hDec'⟩⟩ =>
      let ⟨(cid, cs'), ⟨hSelf, hMono⟩⟩ :=
        internCanon cs (.ob skel') (.ob raw) hDec'
      let ⟨idxMap', ⟨hMap'⟩⟩ :=
        pushMap (.ob raw skel hWf hP) he cid cs' (.ob raw) hSelf rfl hMono
      some ⟨cs', idxMap', ⟨hMap'⟩⟩
  | .mor raw skel dIdx cIdx dom cod hWf hP =>
    have hEC : getObRaw? dag.arr dIdx = some dom ∧ getObRaw? dag.arr cIdx = some cod ∧
        decodeDagMor dag.arr skel = some raw :=
      dag.hCons i (.mor raw skel dIdx cIdx dom cod hWf hP) he
    match lookupRemapOb dag.arr idxMap cs.entries hMap dIdx dom hEC.1,
          lookupRemapOb dag.arr idxMap cs.entries hMap cIdx cod hEC.2.1,
          remapDagMor dag.arr idxMap cs.entries hMap skel raw hEC.2.2 with
    | some ⟨dc, ⟨_, hdc⟩⟩, some ⟨cc, ⟨_, hcc⟩⟩, some ⟨skel', ⟨hDec'⟩⟩ =>
      let ⟨(cid, cs'), ⟨hSelf, hMono⟩⟩ :=
        internCanon cs (.mor dc cc skel') (.mor raw dom cod) ⟨hdc, hcc, hDec'⟩
      let ⟨idxMap', ⟨hMap'⟩⟩ :=
        pushMap (.mor raw skel dIdx cIdx dom cod hWf hP) he
          cid cs' (.mor raw dom cod) hSelf rfl hMono
      some ⟨cs', idxMap', ⟨hMap'⟩⟩
    | _, _, _ => none
  | .proof raw skel dIdx cIdx lIdx rIdx dom cod lhs rhs hWf hP =>
    have hEC : getObRaw? dag.arr dIdx = some dom ∧ getObRaw? dag.arr cIdx = some cod ∧
        getMorRaw? dag.arr lIdx = some lhs ∧ getMorRaw? dag.arr rIdx = some rhs ∧
        decodeDagProof dag.arr skel = some raw :=
      dag.hCons i (.proof raw skel dIdx cIdx lIdx rIdx dom cod lhs rhs hWf hP) he
    match lookupRemapOb dag.arr idxMap cs.entries hMap dIdx dom hEC.1,
          lookupRemapOb dag.arr idxMap cs.entries hMap cIdx cod hEC.2.1,
          lookupRemapMor dag.arr idxMap cs.entries hMap lIdx lhs hEC.2.2.1,
          lookupRemapMor dag.arr idxMap cs.entries hMap rIdx rhs hEC.2.2.2.1 with
    | some ⟨dc, ⟨_, hdc⟩⟩, some ⟨cc, ⟨_, hcc⟩⟩,
      some ⟨lc, ⟨_, hlc⟩⟩, some ⟨rc, ⟨_, hrc⟩⟩ =>
      match hRem : remapProofSkelShape idxMap skel with
      | none => none
      | some skel' =>
        have hDec' : decodeCanonProof cs.entries skel' = some raw :=
          decodeCanonProof_of_remap hMap hRem hEC.2.2.2.2
        let ⟨(cid, cs'), ⟨hSelf, hMono⟩⟩ :=
          internCanon cs (.proof dc cc lc rc skel') (.proof raw dom cod lhs rhs)
            ⟨hdc, hcc, hlc, hrc, hDec'⟩
        let ⟨idxMap', ⟨hMap'⟩⟩ :=
          pushMap (.proof raw skel dIdx cIdx lIdx rIdx dom cod lhs rhs hWf hP)
            he cid cs' (.proof raw dom cod lhs rhs) hSelf rfl hMono
        some ⟨cs', idxMap', ⟨hMap'⟩⟩
    | _, _, _, _ => none

private def mapDagLoop (dag : CheckedDag) :
    (fuel i : Nat) → (idxMap : Array Nat) → idxMap.size = i →
    (cs : CanonState) → MapSound dag.arr idxMap cs.entries →
    Option (Σ cs' : CanonState, Σ idxMap' : Array Nat,
      PLift (MapSound dag.arr idxMap' cs'.entries ∧
        ∀ c u, canonVal? cs.entries c = some u → canonVal? cs'.entries c = some u))
  | 0, _, idxMap, _, cs, hMap => some ⟨cs, idxMap, ⟨hMap, fun _ _ h => h⟩⟩
  | fuel + 1, i, idxMap, hSize, cs, hMap =>
    match hGet : arrGet? dag.arr i with
    | none => none
    | some e =>
      match mapEntryToCanon dag i e hGet idxMap hSize cs hMap with
      | none => none
      | some ⟨cs', idxMap', ⟨hSize', hMap', hMono1⟩⟩ =>
        match mapDagLoop dag fuel (i + 1) idxMap' hSize' cs' hMap' with
        | none => none
        | some ⟨cs'', idxMap'', ⟨hMap'', hMono2⟩⟩ =>
          some ⟨cs'', idxMap'', ⟨hMap'', fun c u hc => hMono2 c u (hMono1 c u hc)⟩⟩

private theorem mapSound_empty (arr : Array CheckedEntry) (canon : Array (CanonKey × CanonVal)) :
    MapSound arr #[] canon := by
  intro j cid hj
  unfold arrGet? at hj
  change (if _ : j < 0 then _ else none) = some cid at hj
  split at hj
  · exact False.elim (Nat.not_lt_zero j ‹_›)
  · cases hj

private def lookupMapObAt (dag : CheckedDag) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dag.arr idxMap canon)
    {idx : Nat} (c : ObCell dag.arr idx) :
    Option (Σ cid : Nat, PLift (canonOb? canon cid = some c.raw)) :=
  match lookupRemapOb dag.arr idxMap canon hMap idx c.raw c.hGet with
  | none => none
  | some ⟨cid, ⟨_, hOb⟩⟩ => some ⟨cid, ⟨hOb⟩⟩

private def lookupMapMorAt (dag : CheckedDag) (idxMap : Array Nat)
    (canon : Array (CanonKey × CanonVal)) (hMap : MapSound dag.arr idxMap canon)
    {idx : Nat} (c : MorCell dag.arr idx) :
    Option (Σ cid : Nat, PLift (canonMor? canon cid = some c.raw)) :=
  match lookupRemapMor dag.arr idxMap canon hMap idx c.raw c.hGet with
  | none => none
  | some ⟨cid, ⟨_, hMor⟩⟩ => some ⟨cid, ⟨hMor⟩⟩

private theorem canonOb?_mono {c1 c2 : Array (CanonKey × CanonVal)}
    (hMono : ∀ c u, canonVal? c1 c = some u → canonVal? c2 c = some u)
    {cid : Nat} {r : RawOb} (h : canonOb? c1 cid = some r) :
    canonOb? c2 cid = some r := by
  unfold canonOb? at h ⊢
  cases hv : canonVal? c1 cid with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; rw [hMono cid v hv]; exact h

private theorem canonMor?_mono {c1 c2 : Array (CanonKey × CanonVal)}
    (hMono : ∀ c u, canonVal? c1 c = some u → canonVal? c2 c = some u)
    {cid : Nat} {r : RawMor} (h : canonMor? c1 cid = some r) :
    canonMor? c2 cid = some r := by
  unfold canonMor? at h ⊢
  cases hv : canonVal? c1 cid with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; rw [hMono cid v hv]; exact h

private theorem canonOb_unique {canon : Array (CanonKey × CanonVal)} {cid : Nat} {a b : RawOb}
    (ha : canonOb? canon cid = some a) (hb : canonOb? canon cid = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

private theorem canonMor_unique {canon : Array (CanonKey × CanonVal)} {cid : Nat} {a b : RawMor}
    (ha : canonMor? canon cid = some a) (hb : canonMor? canon cid = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

private def matchCanonicalEndpoints (epDag certDag : CheckedDag)
    {dIdx cIdx lIdx rIdx rootIdx : Nat}
    (eDom : ObCell epDag.arr dIdx) (eCod : ObCell epDag.arr cIdx)
    (eLhs : MorCell epDag.arr lIdx) (eRhs : MorCell epDag.arr rIdx)
    (cp : ProofCell certDag.arr rootIdx) :
    Option (PLift (cp.dom = eDom.raw ∧ cp.cod = eCod.raw ∧ cp.lhs = eLhs.raw ∧ cp.rhs = eRhs.raw)) :=
  match getObCell certDag cp.domIdx, getObCell certDag cp.codIdx,
        getMorCell certDag cp.lhsIdx, getMorCell certDag cp.rhsIdx with
  | some cDom, some cCod, some cLhs, some cRhs =>
    match mapDagLoop epDag epDag.arr.size 0 #[] rfl emptyCanonState (mapSound_empty epDag.arr _) with
    | none => none
    | some ⟨cs1, epMap, ⟨hEpMap, _⟩⟩ =>
      match lookupMapObAt epDag epMap cs1.entries hEpMap eDom,
            lookupMapObAt epDag epMap cs1.entries hEpMap eCod,
            lookupMapMorAt epDag epMap cs1.entries hEpMap eLhs,
            lookupMapMorAt epDag epMap cs1.entries hEpMap eRhs with
      | some ⟨epDomCid, ⟨hEpD1⟩⟩, some ⟨epCodCid, ⟨hEpC1⟩⟩,
        some ⟨epLhsCid, ⟨hEpL1⟩⟩, some ⟨epRhsCid, ⟨hEpR1⟩⟩ =>
        match mapDagLoop certDag certDag.arr.size 0 #[] rfl cs1 (mapSound_empty certDag.arr _) with
        | none => none
        | some ⟨cs2, certMap, ⟨hCertMap, hCanonMono⟩⟩ =>
          match lookupMapObAt certDag certMap cs2.entries hCertMap cDom,
                lookupMapObAt certDag certMap cs2.entries hCertMap cCod,
                lookupMapMorAt certDag certMap cs2.entries hCertMap cLhs,
                lookupMapMorAt certDag certMap cs2.entries hCertMap cRhs with
          | some ⟨cDomCid, ⟨hCD2⟩⟩, some ⟨cCodCid, ⟨hCC2⟩⟩,
            some ⟨cLhsCid, ⟨hCL2⟩⟩, some ⟨cRhsCid, ⟨hCR2⟩⟩ =>
            match eqNat? epDomCid cDomCid, eqNat? epCodCid cCodCid,
                  eqNat? epLhsCid cLhsCid, eqNat? epRhsCid cRhsCid with
            | some ⟨hDCid⟩, some ⟨hCCid⟩, some ⟨hLCid⟩, some ⟨hRCid⟩ =>
              let hDomEq : cDom.raw = eDom.raw :=
                canonOb_unique hCD2 (hDCid ▸ canonOb?_mono hCanonMono hEpD1)
              let hCodEq : cCod.raw = eCod.raw :=
                canonOb_unique hCC2 (hCCid ▸ canonOb?_mono hCanonMono hEpC1)
              let hLhsEq : cLhs.raw = eLhs.raw :=
                canonMor_unique hCL2 (hLCid ▸ canonMor?_mono hCanonMono hEpL1)
              let hRhsEq : cRhs.raw = eRhs.raw :=
                canonMor_unique hCR2 (hRCid ▸ canonMor?_mono hCanonMono hEpR1)
              some ⟨⟨(proofDom_eq cp cDom rfl).trans hDomEq,
                (proofCod_eq cp cCod rfl).trans hCodEq,
                (proofLhs_eq cp cLhs rfl).trans hLhsEq,
                (proofRhs_eq cp cRhs rfl).trans hRhsEq⟩⟩
            | _, _, _, _ => none
          | _, _, _, _ => none
      | _, _, _, _ => none
  | _, _, _, _ => none

/-- Zero-axiom DAG-native certificate verifier for arbitrary independent endpoint/certificate DAGs (`O(|V_ep| + |V_cert|)` amortized).
    Fast-paths to `verifyDagCertPrefix` when `ep.entries` is a prefix of `cert.entries`; otherwise bisimulates
    both verified DAGs via hash-consed canonical IDs without expanding proof/morphism trees. -/
def verifyDagCertAgainstDag (ep : DagEndpointSpec) (cert : DagCert) :
    Option VerifiedEndpointProof :=
  match verifyDagCertPrefix ep cert with
  | some vp => some vp
  | none =>
    match checkEntriesLoop ep.entries ep.entries.size 0 ⟨#[], arrGet?_empty⟩ with
    | none => none
    | some epDag =>
      match getObCell epDag ep.domId, getObCell epDag ep.codId,
            getMorCell epDag ep.lhsId, getMorCell epDag ep.rhsId with
      | some eDom, some eCod, some eLhs, some eRhs =>
        match eqNat? eLhs.domIdx ep.domId, eqNat? eLhs.codIdx ep.codId,
              eqNat? eRhs.domIdx ep.domId, eqNat? eRhs.codIdx ep.codId with
        | some ⟨hLD⟩, some ⟨hLC⟩, some ⟨hRD⟩, some ⟨hRC⟩ =>
          let hLhsWf := wfMor_cast_endpoints (morDom_eq eLhs eDom hLD) (morCod_eq eLhs eCod hLC) eLhs.hWf
          let hRhsWf := wfMor_cast_endpoints (morDom_eq eRhs eDom hRD) (morCod_eq eRhs eCod hRC) eRhs.hWf
          let epSpec := mkCheckedEndpointSpec eDom.raw eCod.raw eLhs.raw eRhs.raw
            eDom.hWf eCod.hWf hLhsWf hRhsWf eDom.hPure eCod.hPure eLhs.hPure eRhs.hPure
          match checkEntriesLoop cert.entries cert.entries.size 0 ⟨#[], arrGet?_empty⟩ with
          | none => none
          | some certDag =>
            match getProofCell certDag cert.root with
            | none => none
            | some cp =>
              match matchCanonicalEndpoints epDag certDag eDom eCod eLhs eRhs cp with
              | none => none
              | some ⟨hDomEq, hCodEq, hLhsEq, hRhsEq⟩ =>
                let hProofWf := wfProof_cast_endpoints hDomEq hCodEq hLhsEq hRhsEq cp.hWf
                let res := Proof.ofPureRawTyped (X := epSpec.dom) (Y := epSpec.cod)
                  (f := epSpec.lhs) (g := epSpec.rhs) cp.raw hProofWf cp.hPure
                some { epSpec := epSpec, proof := res.1, hPure := res.2.2 }
        | _, _, _, _ => none
      | _, _, _, _ => none

/-- Standalone `verifyDagCertAgainstDag` success entails self-contained `verifyEndpointDag`
    validity and agreement with `vp.epSpec`. -/
theorem verifyDagCertAgainstDag_implies_endpoint_valid {ep : DagEndpointSpec} {cert : DagCert}
    {vp : VerifiedEndpointProof} (hCert : verifyDagCertAgainstDag ep cert = some vp) :
    verifyEndpointDag ep = some vp.epSpec := by
  unfold verifyDagCertAgainstDag at hCert
  cases hPre : verifyDagCertPrefix ep cert with
  | some vp0 =>
    rw [hPre] at hCert
    cases (Option.some.inj hCert)
    exact verifyDagCertPrefix_implies_endpoint_valid hPre
  | none =>
    rw [hPre] at hCert
    dsimp only at hCert
    dsimp only [verifyEndpointDag, checkEndpointSpecFromDag]
    cases hLoopEp : checkEntriesLoop ep.entries ep.entries.size 0 ⟨#[], arrGet?_empty⟩ with
    | none => rw [hLoopEp] at hCert; cases hCert
    | some epDag =>
      rw [hLoopEp] at hCert
      dsimp only at hCert ⊢
      cases hEpDom : getObCell epDag ep.domId with
      | none => rw [hEpDom] at hCert; cases hCert
      | some eDom =>
        cases hEpCod : getObCell epDag ep.codId with
        | none => rw [hEpDom, hEpCod] at hCert; cases hCert
        | some eCod =>
          cases hEpLhs : getMorCell epDag ep.lhsId with
          | none => rw [hEpDom, hEpCod, hEpLhs] at hCert; cases hCert
          | some eLhs =>
            cases hEpRhs : getMorCell epDag ep.rhsId with
            | none => rw [hEpDom, hEpCod, hEpLhs, hEpRhs] at hCert; cases hCert
            | some eRhs =>
              rw [hEpDom, hEpCod, hEpLhs, hEpRhs] at hCert
              dsimp only at hCert ⊢
              cases q1 : eqNat? eLhs.domIdx ep.domId with
              | none => rw [q1] at hCert; cases hCert
              | some vq1 =>
                rcases vq1 with ⟨hLD⟩
                cases q2 : eqNat? eLhs.codIdx ep.codId with
                | none => rw [q1, q2] at hCert; cases hCert
                | some vq2 =>
                  rcases vq2 with ⟨hLC⟩
                  cases q3 : eqNat? eRhs.domIdx ep.domId with
                  | none => rw [q1, q2, q3] at hCert; cases hCert
                  | some vq3 =>
                    rcases vq3 with ⟨hRD⟩
                    cases q4 : eqNat? eRhs.codIdx ep.codId with
                    | none => rw [q1, q2, q3, q4] at hCert; cases hCert
                    | some vq4 =>
                      rcases vq4 with ⟨hRC⟩
                      rw [q1, q2, q3, q4] at hCert
                      dsimp only at hCert ⊢
                      cases hLoopCert : checkEntriesLoop cert.entries cert.entries.size 0 ⟨#[], arrGet?_empty⟩ with
                      | none => rw [hLoopCert] at hCert; cases hCert
                      | some certDag =>
                        rw [hLoopCert] at hCert
                        dsimp only at hCert
                        cases hCp : getProofCell certDag cert.root with
                        | none => rw [hCp] at hCert; cases hCert
                        | some cp =>
                          rw [hCp] at hCert
                          dsimp only at hCert
                          cases hMatch : matchCanonicalEndpoints epDag certDag eDom eCod eLhs eRhs cp with
                          | none => rw [hMatch] at hCert; cases hCert
                          | some hm =>
                            rcases hm with ⟨hDomEq, hCodEq, hLhsEq, hRhsEq⟩
                            rw [hMatch] at hCert
                            dsimp only at hCert
                            cases (Option.some.inj hCert)
                            rfl

theorem verifyDagCertAgainstDag_spec_eq {ep : DagEndpointSpec} {cert : DagCert}
    {epSpec : CheckedEndpointSpec} {vp : VerifiedEndpointProof}
    (hEp : verifyEndpointDag ep = some epSpec)
    (hCert : verifyDagCertAgainstDag ep cert = some vp) :
    vp.epSpec = epSpec := by
  have h1 := verifyDagCertAgainstDag_implies_endpoint_valid hCert
  exact Option.some.inj (h1.symm.trans hEp)

def verifyDagCertAgainstDagFor (ep : DagEndpointSpec) (epSpec : CheckedEndpointSpec)
    (hEp : verifyEndpointDag ep = some epSpec) (cert : DagCert) :
    Option { p : epSpec.lhs ≅ epSpec.rhs // p.isPure = true } :=
  match h : verifyDagCertAgainstDag ep cert with
  | none => none
  | some vp =>
    let hEq : vp.epSpec = epSpec := verifyDagCertAgainstDag_spec_eq hEp h
    some ⟨hEq ▸ vp.proof, by cases hEq; exact vp.hPure⟩

end Protop.Canonicity

