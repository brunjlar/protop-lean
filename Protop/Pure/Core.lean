import Protop.Syntax
import Protop.Combinators
import Protop.Purity

set_option relaxedAutoImplicit false

namespace Protop.Canonicity

open Protop

-- ============================================================
-- Zero-Axiom Pure Raw Lifting, Objects & Syntactic Hom Quotient
-- (Must remain free of `Classical` / `propext` / `Quot.sound`
--  for `Mor.ofPureRawTyped` and `Proof.ofPureRawTyped`.)
-- ============================================================

section ZeroAxiomCore

private theorem bool_and_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_intro : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

def rawNumeral : Nat → RawMor
  | 0 => .zero
  | n + 1 => .comp .top .nat .nat .suc (rawNumeral n)

theorem numeral_raw (n : Nat) : (Mor.numeral n).raw = rawNumeral n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (.comp .top .nat .nat .suc (Mor.numeral k).raw : RawMor) = .comp .top .nat .nat .suc (rawNumeral k)
    rw [ih]

theorem rawNumeral_wf : (n : Nat) → WfMor (rawNumeral n) .top .nat
  | 0 => WfMor.zero
  | n + 1 => WfMor.comp WfMor.suc (rawNumeral_wf n)

theorem rawNumeral_isPure : (n : Nat) → (rawNumeral n).isPure = true
  | 0 => rfl
  | n + 1 => rawNumeral_isPure n

theorem wfMor_endpoints_isPure :
    ∀ {m : RawMor} {X Y : RawOb}, WfMor m X Y → m.isPure = true →
      X.isPure = true ∧ Y.isPure = true
  | _, _, _, .id _, h => ⟨h, h⟩
  | _, _, _, .comp _ _, h =>
    ⟨bool_and_left (bool_and_left (bool_and_left (bool_and_left h))),
     bool_and_right (bool_and_left (bool_and_left h))⟩
  | _, _, _, .bang _, h => ⟨h, rfl⟩
  | _, _, _, .pi1 _ _, h =>
    ⟨h, bool_and_left (bool_and_left (bool_and_left (bool_and_left h)))⟩
  | _, _, _, .pi2 _ _, h =>
    ⟨h, bool_and_right (bool_and_left (bool_and_left (bool_and_left h)))⟩
  | _, _, _, .fib _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let h6 := bool_and_left h5
    let h7 := bool_and_left h6
    let hX := bool_and_left h7
    let hY := bool_and_right h7
    let hS := bool_and_right h6
    let hZ := bool_and_right h5
    let hf := bool_and_right h4
    let hg := bool_and_right h3
    ⟨hZ, bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hS) hf) hg⟩
  | _, _, _, .eval _ _, h =>
    let hX := bool_and_left h
    let hY := bool_and_right h
    let hexp := bool_and_intro hY hX
    ⟨bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hexp hX) rfl) hexp) hX, hY⟩
  | _, _, _, .curry _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let hX := bool_and_left h2
    let hY := bool_and_right h2
    let hZ := bool_and_right h1
    ⟨hZ, bool_and_intro hY hX⟩
  | _, _, _, .zero, _ => ⟨rfl, rfl⟩
  | _, _, _, .suc, _ => ⟨rfl, rfl⟩
  | _, _, _, .natRec _ _, h => ⟨rfl, bool_and_left (bool_and_left h)⟩
  | _, _, _, .true, _ => ⟨rfl, rfl⟩
  | _, _, _, .chi _ _, h =>
    ⟨bool_and_right (bool_and_left (bool_and_left h)), rfl⟩
  | _, _, _, .omega _ _, h =>
    let hX := bool_and_left (bool_and_left (bool_and_left h))
    let hY := bool_and_right (bool_and_left (bool_and_left h))
    ⟨bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hY rfl) rfl) h) rfl, hX⟩
  | _, _, _, .im _, h =>
    ⟨bool_and_right (bool_and_left h), rfl⟩
  | _, _, _, .imDescParam _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let hP := bool_and_left h5
    let hE := bool_and_right h5
    let hB := bool_and_right h4
    let hZ := bool_and_right h3
    let hp := bool_and_right h2
    let him := bool_and_intro (bool_and_intro hE hB) hp
    let hI := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hB rfl) rfl) him) rfl
    ⟨bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hP hI) rfl) hP) hI, hZ⟩

theorem wfProof_endpoints_isPure :
    ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor}, WfProof p X Y f g → p.isPure = true →
      X.isPure = true ∧ Y.isPure = true ∧ f.isPure = true ∧ g.isPure = true
  | _, _, _, _, _, .refl _, h =>
    let hX := bool_and_left (bool_and_left h)
    let hY := bool_and_right (bool_and_left h)
    let hf := bool_and_right h
    ⟨hX, hY, hf, hf⟩
  | _, _, _, _, _, .sym _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let hX := bool_and_left h3
    let hY := bool_and_right h3
    let hf := bool_and_right h2
    let hg := bool_and_right h1
    ⟨hX, hY, hg, hf⟩
  | _, _, _, _, _, .trans _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let hX := bool_and_left h5
    let hY := bool_and_right h5
    let hf := bool_and_right h4
    let hh := bool_and_right h2
    ⟨hX, hY, hf, hh⟩
  | _, _, _, _, _, .cong _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let h6 := bool_and_left h5
    let h7 := bool_and_left h6
    let hX := bool_and_left h7
    let hY := bool_and_right h7
    let hZ := bool_and_right h6
    let hf₁ := bool_and_right h5
    let hf₂ := bool_and_right h4
    let hg₁ := bool_and_right h3
    let hg₂ := bool_and_right h2
    let hlhs := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hZ) hf₁) hg₁
    let hrhs := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hZ) hf₂) hg₂
    ⟨hX, hZ, hlhs, hrhs⟩
  | _, _, _, _, _, .ass _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let hX := bool_and_left h5
    let hY := bool_and_right h5
    let hZ := bool_and_right h4
    let hU := bool_and_right h3
    let hf := bool_and_right h2
    let hg := bool_and_right h1
    let hh := bool_and_right h
    let hfg := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hY hZ) hU) hf) hg
    let hgh := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hZ) hg) hh
    ⟨hX, hU,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hU) hfg) hh,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hZ) hU) hf) hgh⟩
  | _, _, _, _, _, .leftId _, h =>
    let hX := bool_and_left (bool_and_left h)
    let hY := bool_and_right (bool_and_left h)
    let hf := bool_and_right h
    ⟨hX, hY, bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hY) hY) hf, hf⟩
  | _, _, _, _, _, .rightId _, h =>
    let hX := bool_and_left (bool_and_left h)
    let hY := bool_and_right (bool_and_left h)
    let hf := bool_and_right h
    ⟨hX, hY, bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hX) hY) hf) hX, hf⟩
  | _, _, _, _, _, .term _ _, h =>
    let hX := bool_and_left (bool_and_left h)
    let hf := bool_and_right (bool_and_left h)
    let hg := bool_and_right h
    ⟨hX, rfl, hf, hg⟩
  | _, _, _, _, _, .pi1Pi2 _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let hX := bool_and_left h3
    let hY := bool_and_right h3
    let hS := bool_and_right h2
    let hf := bool_and_right h1
    let hg := bool_and_right h
    let hFib := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hS) hf) hg
    ⟨hFib, hS,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hFib hX) hS) hf) hFib,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hFib hY) hS) hg) hFib⟩
  | _, _, _, _, _, .fib1 _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let h6 := bool_and_left h5
    let h7 := bool_and_left h6
    let hX := bool_and_left h7
    let hY := bool_and_right h7
    let hS := bool_and_right h6
    let hZ := bool_and_right h5
    let hpf := bool_and_right h4
    let hpg := bool_and_right h3
    let hpu := bool_and_right h2
    let hFib := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hS) hpf) hpg
    ⟨hZ, hX, bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hZ hFib) hX) hFib) h, hpu⟩
  | _, _, _, _, _, .fib2 _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let h6 := bool_and_left h5
    let h7 := bool_and_left h6
    let hX := bool_and_left h7
    let hY := bool_and_right h7
    let hS := bool_and_right h6
    let hZ := bool_and_right h5
    let hpf := bool_and_right h4
    let hpg := bool_and_right h3
    let hpv := bool_and_right h1
    let hFib := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hS) hpf) hpg
    ⟨hZ, hY, bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hZ hFib) hY) hFib) h, hpv⟩
  | _, _, _, _, _, .fibUnique _ _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let h6 := bool_and_left h5
    let h7 := bool_and_left h6
    let h8 := bool_and_left h7
    let hX := bool_and_left h8
    let hY := bool_and_right h8
    let hS := bool_and_right h7
    let hZ := bool_and_right h6
    let hpf := bool_and_right h5
    let hpg := bool_and_right h4
    let hpa := bool_and_right h3
    let hpb := bool_and_right h2
    let hFib := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hS) hpf) hpg
    ⟨hZ, hFib, hpa, hpb⟩
  | _, _, _, _, _, .curryEval _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let hX := bool_and_left h3
    let hY := bool_and_right h3
    let hZ := bool_and_right h2
    let hf := bool_and_right h1
    let hq := bool_and_right h
    let hexp := bool_and_intro hY hX
    let hProdZX := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hZ hX) rfl) hZ) hX
    let hProdExpX := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hexp hX) rfl) hexp) hX
    let hCurry := bool_and_intro (bool_and_intro (bool_and_intro hX hY) hZ) hf
    let hL1 := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hProdZX hZ) hexp) hCurry) hProdZX
    let hFib := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hexp hX) rfl) hProdZX) hexp) hX)
      hL1) hProdZX) hq
    let hlhs := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hProdZX hProdExpX) hY)
      (bool_and_intro hX hY)) hFib
    ⟨hProdZX, hY, hlhs, hf⟩
  | _, _, _, _, _, .curryUnique _ _ _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let hX := bool_and_left h5
    let hY := bool_and_right h5
    let hZ := bool_and_right h4
    let hf := bool_and_right h3
    let hg := bool_and_right h2
    ⟨hZ, bool_and_intro hY hX, hg, bool_and_intro (bool_and_intro (bool_and_intro hX hY) hZ) hf⟩
  | _, _, _, _, _, .recZ _ _, h =>
    let hX := bool_and_left (bool_and_left h)
    let hz := bool_and_right (bool_and_left h)
    let hs := bool_and_right h
    let hrec := bool_and_intro (bool_and_intro hX hz) hs
    ⟨rfl, hX, bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro rfl rfl) hX) hrec) rfl, hz⟩
  | _, _, _, _, _, .recS _ _, h =>
    let hX := bool_and_left (bool_and_left h)
    let hz := bool_and_right (bool_and_left h)
    let hs := bool_and_right h
    let hrec := bool_and_intro (bool_and_intro hX hz) hs
    ⟨rfl, hX,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro rfl rfl) hX) hrec) rfl,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro rfl hX) hX) hs) hrec⟩
  | _, _, _, _, _, .recUnique _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let hX := bool_and_left h4
    let hz := bool_and_right h4
    let hs := bool_and_right h3
    let hf := bool_and_right h2
    ⟨rfl, hX, hf, bool_and_intro (bool_and_intro hX hz) hs⟩
  | _, _, _, _, _, .chiComm _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let hX := bool_and_left h2
    let hY := bool_and_right h2
    let hf := bool_and_right h1
    ⟨hX, rfl,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) rfl) h) hf,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX rfl) rfl) rfl) hX⟩
  | _, _, _, _, _, .omegaFactor _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let hX := bool_and_left h2
    let hY := bool_and_right h2
    let hf := bool_and_right h1
    let hFib := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hY rfl) rfl) h) rfl
    ⟨hFib, hY,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hFib hX) hY) hf) h,
     hFib⟩
  | _, _, _, _, _, .chiUnique _ _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let hY := bool_and_left h5
    let hf := bool_and_right h5
    let hg := bool_and_right h4
    ⟨hY, rfl, hf, hg⟩
  | _, _, _, _, _, .imIntro _, h =>
    let hE := bool_and_left (bool_and_left h)
    let hB := bool_and_right (bool_and_left h)
    let hp := bool_and_right h
    ⟨hE, rfl,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hE hB) rfl) h) hp,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hE rfl) rfl) rfl) hE⟩
  | _, _, _, _, _, .imElim _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let hE := bool_and_left h3
    let hB := bool_and_right h3
    let hp := bool_and_right h2
    let hψ := bool_and_right h1
    let him := bool_and_intro (bool_and_intro hE hB) hp
    let hI := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hB rfl) rfl) him) rfl
    ⟨hI, rfl,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hI hB) rfl) hψ) hI,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hI rfl) rfl) rfl) hI⟩
  | _, _, _, _, _, .imElimParam _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let hP := bool_and_left h4
    let hE := bool_and_right h4
    let hB := bool_and_right h3
    let hp := bool_and_right h2
    let hρ := bool_and_right h1
    let him := bool_and_intro (bool_and_intro hE hB) hp
    let hI := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hB rfl) rfl) him) rfl
    let hPI := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hP hI) rfl) hP) hI
    ⟨hPI, rfl, hρ,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hPI rfl) rfl) rfl) hPI⟩
  | _, _, _, _, _, .imDescParamBeta _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let h5 := bool_and_left h4
    let hP := bool_and_left h5
    let hE := bool_and_right h5
    let hB := bool_and_right h4
    let hZ := bool_and_right h3
    let hp := bool_and_right h2
    let hf := bool_and_right h1
    let him := bool_and_intro (bool_and_intro hE hB) hp
    let hI := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hB rfl) rfl) him) rfl
    let hPE := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hP hE) rfl) hP) hE
    let hPI := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hP hI) rfl) hP) hI
    let himLift := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hB rfl) rfl) hE) him) rfl)
      hp) hE) (bool_and_intro (bool_and_intro hE hB) hp)
    let hU1 := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hPE hP) hP) hP) hPE
    let hV1 := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hPE hE) hI) himLift) hPE
    let hMap := bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro
      (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hP hI) rfl) hPE) hP) hI)
      hU1) hV1)
      (bool_and_intro (bool_and_intro hPE
        (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hPE hP) rfl) hP) hU1))
        (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hPE hI) rfl) hI) hV1))
    ⟨hPE, hZ,
     bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hPE hPI) hZ) h) hMap, hf⟩
  | _, _, _, _, _, .diagElim _ _ _ _ _ _, h =>
    let h1 := bool_and_left h
    let h2 := bool_and_left h1
    let h3 := bool_and_left h2
    let h4 := bool_and_left h3
    let hΓ := bool_and_left h4
    let hX := bool_and_right h4
    let ht := bool_and_right h2
    let hu := bool_and_right h1
    ⟨hΓ, hX, ht, hu⟩
  | _, _, _, _, _, .acNat _ _, h => Bool.noConfusion h

-- Zero-axiom `stripThunks` preservation for `compileRawMor` and `compileRawProof`
private theorem sf_var (i : Nat) : (VM.Expr.var i).stripThunks = .var i := rfl
private theorem sf_lam {b : VM.Expr} (hb : b.stripThunks = b) :
    (VM.Expr.lam b).stripThunks = .lam b := congrArg VM.Expr.lam hb
private theorem sf_clam {b : VM.Expr} (hb : b.stripThunks = b) :
    (VM.Expr.clam b).stripThunks = .clam b := congrArg VM.Expr.clam hb
private theorem sf_app {f x : VM.Expr} (hf : f.stripThunks = f) (hx : x.stripThunks = x) :
    (VM.Expr.app f x).stripThunks = .app f x := by
  change VM.Expr.app f.stripThunks x.stripThunks = .app f x
  rw [hf, hx]
private theorem sf_letE {r b : VM.Expr} (hr : r.stripThunks = r) (hb : b.stripThunks = b) :
    (VM.Expr.letE r b).stripThunks = .letE r b := by
  change VM.Expr.letE r.stripThunks b.stripThunks = .letE r b
  rw [hr, hb]
private theorem sf_unit : VM.Expr.unit.stripThunks = .unit := rfl
private theorem sf_pair {a b : VM.Expr} (ha : a.stripThunks = a) (hb : b.stripThunks = b) :
    (VM.Expr.pair a b).stripThunks = .pair a b := by
  change VM.Expr.pair a.stripThunks b.stripThunks = .pair a b
  rw [ha, hb]
private theorem sf_fst {p : VM.Expr} (hp : p.stripThunks = p) :
    (VM.Expr.fst p).stripThunks = .fst p := congrArg VM.Expr.fst hp
private theorem sf_snd {p : VM.Expr} (hp : p.stripThunks = p) :
    (VM.Expr.snd p).stripThunks = .snd p := congrArg VM.Expr.snd hp
private theorem sf_natLit (n : Nat) : (VM.Expr.natLit n).stripThunks = .natLit n := rfl
private theorem sf_succ {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.succ e).stripThunks = .succ e := congrArg VM.Expr.succ he
private theorem sf_natRec {z s n : VM.Expr}
    (hz : z.stripThunks = z) (hs : s.stripThunks = s) (hn : n.stripThunks = n) :
    (VM.Expr.natRec z s n).stripThunks = .natRec z s n := by
  change VM.Expr.natRec z.stripThunks s.stripThunks n.stripThunks = .natRec z s n
  rw [hz, hs, hn]

private theorem sf_ite (c : Bool) {a b : VM.Expr}
    (ha : a.stripThunks = a) (hb : b.stripThunks = b) :
    (if c then a else b).stripThunks = if c then a else b := by
  cases c <;> assumption

private theorem sf_app2 {f a b : VM.Expr}
    (hf : f.stripThunks = f) (ha : a.stripThunks = a) (hb : b.stripThunks = b) :
    (VM.Expr.app2 f a b).stripThunks = VM.Expr.app2 f a b :=
  sf_app (sf_app hf ha) hb

private theorem sf_tuple3 {a b c : VM.Expr}
    (ha : a.stripThunks = a) (hb : b.stripThunks = b) (hc : c.stripThunks = c) :
    (VM.Expr.tuple3 a b c).stripThunks = VM.Expr.tuple3 a b c :=
  sf_pair ha (sf_pair hb hc)

private theorem sf_tuple4 {a b c d : VM.Expr}
    (ha : a.stripThunks = a) (hb : b.stripThunks = b)
    (hc : c.stripThunks = c) (hd : d.stripThunks = d) :
    (VM.Expr.tuple4 a b c d).stripThunks = VM.Expr.tuple4 a b c d :=
  sf_pair ha (sf_pair hb (sf_pair hc hd))

private theorem sf_fst3 {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.fst3 e).stripThunks = VM.Expr.fst3 e := sf_fst he
private theorem sf_thd3 {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.thd3 e).stripThunks = VM.Expr.thd3 e := sf_snd (sf_snd he)
private theorem sf_fst4 {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.fst4 e).stripThunks = VM.Expr.fst4 e := sf_fst he
private theorem sf_snd4 {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.snd4 e).stripThunks = VM.Expr.snd4 e := sf_fst (sf_snd he)
private theorem sf_thd4 {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.thd4 e).stripThunks = VM.Expr.thd4 e := sf_fst (sf_snd (sf_snd he))
private theorem sf_fth4 {e : VM.Expr} (he : e.stripThunks = e) :
    (VM.Expr.fth4 e).stripThunks = VM.Expr.fth4 e := sf_snd (sf_snd (sf_snd he))

private theorem sf_valIdOmegaExpr :
    VM.valIdOmegaExpr.stripThunks = VM.valIdOmegaExpr := rfl

private theorem sf_lazyOmegaOf {cp : VM.Expr} (hcp : cp.stripThunks = cp) :
    (VM.lazyOmegaOf cp).stripThunks = VM.lazyOmegaOf cp :=
  sf_clam (sf_pair
    (sf_lam (sf_app (sf_fst (sf_app hcp (sf_var 1))) (sf_var 0)))
    (sf_lam (sf_app (sf_snd (sf_app hcp (sf_var 1))) (sf_var 0))))

private theorem sf_wrapFibWitness (S : RawOb) {cp : VM.Expr} (hcp : cp.stripThunks = cp) :
    (VM.wrapFibWitness S cp).stripThunks = VM.wrapFibWitness S cp := by
  cases S with
  | top => rfl
  | omega => exact sf_lazyOmegaOf hcp
  | nat | fib _ _ _ _ _ | exp _ _ => exact hcp

private theorem sf_compExpr (f g : RawMor) {cf cg : VM.Expr}
    (hf : cf.stripThunks = cf) (hg : cg.stripThunks = cg) :
    (VM.compExpr f g cf cg).stripThunks = VM.compExpr f g cf cg :=
  sf_ite (VM.isRawId f) hg (sf_ite (VM.isRawId g) hf
    (sf_clam (sf_app hf (sf_app hg (sf_var 0)))))

private theorem sf_compExprL (f : RawMor) {cf cg : VM.Expr}
    (hf : cf.stripThunks = cf) (hg : cg.stripThunks = cg) :
    (VM.compExprL f cf cg).stripThunks = VM.compExprL f cf cg :=
  sf_ite (VM.isRawId f) hg (sf_clam (sf_app hf (sf_app hg (sf_var 0))))

private theorem sf_compExprR (g : RawMor) {cf cg : VM.Expr}
    (hf : cf.stripThunks = cf) (hg : cg.stripThunks = cg) :
    (VM.compExprR g cf cg).stripThunks = VM.compExprR g cf cg :=
  sf_ite (VM.isRawId g) hf (sf_clam (sf_app hf (sf_app hg (sf_var 0))))

private theorem sf_compileDiagEqProj (diag : Bool) (Y : RawOb) :
    (VM.compileDiagEqProj diag Y).stripThunks = VM.compileDiagEqProj diag Y := by
  cases Y with
  | top => rfl
  | nat => rfl
  | omega | fib _ _ _ _ _ | exp _ _ =>
    dsimp only [VM.compileDiagEqProj]
    exact sf_ite diag
      (sf_clam (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
        (sf_app2 (VM.perOps_trans_stripThunks _)
          (sf_app (VM.perOps_sym_stripThunks _) (sf_fst4 (sf_snd (sf_var 0))))
          (sf_snd4 (sf_snd (sf_var 0))))))
      (sf_clam (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
        (sf_app2 (VM.perOps_trans_stripThunks _)
          (sf_app (VM.perOps_sym_stripThunks _) (sf_fst4 (sf_snd (sf_var 0))))
          (sf_app2 (VM.perOps_trans_stripThunks _)
            (sf_snd4 (sf_snd (sf_var 0)))
            (sf_snd4 (sf_fst4 (sf_var 1)))))))

private theorem sf_acNatEvalExpr (E : RawOb) :
    (VM.acNatEvalExpr E).stripThunks = VM.acNatEvalExpr E := by
  cases E <;> rfl

mutual
  private theorem compileRawMor_stripThunks :
      ∀ (f : RawMor) (diag : Bool),
        (VM.compileRawMor diag f).stripThunks = VM.compileRawMor diag f
    | .id X, diag => by
      cases X with
      | top => rfl
      | omega => exact sf_ite diag sf_valIdOmegaExpr rfl
      | nat | fib _ _ _ _ _ | exp _ _ => rfl
    | .comp X Y Z f g, diag => by
      let d := diag || VM.isDiscrete X
      cases Z with
      | top => rfl
      | omega =>
        exact sf_ite d sf_valIdOmegaExpr
          (sf_compExpr f g (compileRawMor_stripThunks f (d || VM.isDiscrete Y))
            (compileRawMor_stripThunks g d))
      | nat =>
        dsimp only [VM.compileRawMor]
        cases hAcc : VM.accelerateNatComp? X Y f g with
        | some fast =>
          exact VM.accelerateNatComp?_stripThunks X Y f g hAcc
        | none =>
          exact sf_ite d
            (sf_compExpr f g (compileRawMor_stripThunks f true) (compileRawMor_stripThunks g true))
            (sf_clam (sf_app
              (sf_compExpr f g (compileRawMor_stripThunks f true) (compileRawMor_stripThunks g true))
              (sf_app (VM.perOps_dom_stripThunks X) (sf_var 0))))
      | fib _ _ _ _ _ | exp _ _ =>
        exact sf_compExpr f g (compileRawMor_stripThunks f (d || VM.isDiscrete Y))
          (compileRawMor_stripThunks g d)
    | .bang _, _ => rfl
    | .pi1 X _ _ _ _, diag => by
      cases X with
      | top => rfl
      | omega => exact sf_ite diag sf_valIdOmegaExpr rfl
      | nat | fib _ _ _ _ _ | exp _ _ => rfl
    | .pi2 _ Y _ _ _, diag => by
      cases Y with
      | top => rfl
      | omega => exact sf_ite diag sf_valIdOmegaExpr rfl
      | nat | fib _ _ _ _ _ | exp _ _ => rfl
    | .fib _ _ S Z _ _ u v p, diag => by
      let d := diag || VM.isDiscrete Z
      have hcw := sf_wrapFibWitness S (compileRawProof_stripThunks p true)
      cases S with
      | top =>
        exact sf_clam (sf_tuple4
          (sf_app (compileRawMor_stripThunks u d) (sf_var 0))
          (sf_app (compileRawMor_stripThunks v d) (sf_var 0))
          sf_unit sf_unit)
      | nat | omega | fib _ _ _ _ _ | exp _ _ =>
        dsimp only [VM.compileRawMor]
        cases Z with
        | top =>
          exact sf_clam (sf_letE (sf_app hcw sf_unit)
            (sf_tuple4
              (sf_app (compileRawMor_stripThunks u true) (sf_var 1))
              (sf_app (compileRawMor_stripThunks v true) (sf_var 1))
              (sf_var 0) (sf_var 0)))
        | nat =>
          exact sf_clam (sf_letE (sf_app hcw (sf_var 0))
            (sf_tuple4
              (sf_app (compileRawMor_stripThunks u true) (sf_var 1))
              (sf_app (compileRawMor_stripThunks v true) (sf_var 1))
              (sf_var 0) (sf_var 0)))
        | omega | fib _ _ _ _ _ | exp _ _ =>
          exact sf_ite d
            (sf_clam (sf_letE (sf_app hcw (sf_app (VM.perOps_dom_stripThunks _) (sf_var 0)))
              (sf_tuple4
                (sf_app (compileRawMor_stripThunks u true) (sf_var 1))
                (sf_app (compileRawMor_stripThunks v true) (sf_var 1))
                (sf_var 0) (sf_var 0))))
            (sf_clam (sf_letE hcw
              (sf_tuple4
                (sf_app (compileRawMor_stripThunks u false) (sf_var 1))
                (sf_app (compileRawMor_stripThunks v false) (sf_var 1))
                (sf_app (sf_var 0) (sf_app (VM.perOps_dom_stripThunks _) (sf_var 1)))
                (sf_app (sf_var 0) (sf_app (VM.perOps_cod_stripThunks _) (sf_var 1))))))
    | .eval _ Y, diag => by
      cases Y with
      | top => rfl
      | omega => exact sf_ite diag sf_valIdOmegaExpr rfl
      | nat | fib _ _ _ _ _ | exp _ _ => rfl
    | .curry X _ Z f, diag => by
      dsimp only [VM.compileRawMor]
      have hSelf : (VM.Expr.clam (.lam (.app (VM.compileRawMor (VM.isDiscrete X) f)
          (.tuple4 (.var 1) (.var 0) .unit .unit)))).stripThunks =
          VM.Expr.clam (.lam (.app (VM.compileRawMor (VM.isDiscrete X) f)
          (.tuple4 (.var 1) (.var 0) .unit .unit))) :=
        sf_clam (sf_lam (sf_app (compileRawMor_stripThunks f (VM.isDiscrete X))
          (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit)))
      cases Z with
      | top =>
        exact sf_clam (sf_letE (sf_app hSelf sf_unit)
          (sf_tuple3 (sf_var 0) (sf_var 0) (sf_var 0)))
      | nat =>
        exact sf_clam (sf_letE (sf_app hSelf (sf_var 0))
          (sf_tuple3 (sf_var 0) (sf_var 0) (sf_var 0)))
      | omega | fib _ _ _ _ _ | exp _ _ =>
        exact sf_ite diag
          (sf_clam (sf_letE (sf_app hSelf (sf_app (VM.perOps_dom_stripThunks _) (sf_var 0)))
            (sf_tuple3 (sf_var 0) (sf_var 0) (sf_var 0))))
          (sf_clam (sf_letE hSelf
            (sf_tuple3
              (sf_app (sf_var 0) (sf_app (VM.perOps_dom_stripThunks _) (sf_var 1)))
              (sf_app (sf_var 0) (sf_app (VM.perOps_cod_stripThunks _) (sf_var 1)))
              (sf_app
                (sf_clam (sf_lam (sf_app (compileRawMor_stripThunks f false)
                  (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit))))
                (sf_var 1)))))
    | .zero, _ => rfl
    | .suc, _ => rfl
    | .natRec X z s, _ => by
      cases X with
      | top => rfl
      | omega => exact sf_valIdOmegaExpr
      | nat | fib _ _ _ _ _ | exp _ _ =>
        exact sf_clam (sf_natRec
          (sf_app (compileRawMor_stripThunks z true) sf_unit)
          (sf_lam (sf_lam (sf_app (compileRawMor_stripThunks s true) (sf_var 0))))
          (sf_var 0))
    | .true, _ => sf_valIdOmegaExpr
    | .chi _ Y _ _, diag => by
      dsimp only [VM.compileRawMor]
      exact sf_ite (diag || VM.isDiscrete Y) sf_valIdOmegaExpr
        (sf_clam (sf_pair
          (sf_lam (sf_pair (sf_fst (sf_var 0))
            (sf_app2 (VM.perOps_trans_stripThunks Y) (sf_snd (sf_var 0)) (sf_var 1))))
          (sf_lam (sf_pair (sf_fst (sf_var 0))
            (sf_app2 (VM.perOps_trans_stripThunks Y) (sf_snd (sf_var 0))
              (sf_app (VM.perOps_sym_stripThunks Y) (sf_var 1)))))))
    | .omega X Y _ mono, diag => by
      dsimp only [VM.compileRawMor]
      have hFull : (VM.Expr.clam
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.letE (.app (.snd (.fth4 (.var 1))) .unit)
          (.letE
            (.app2 (VM.perOps Y).trans (.snd (.var 1))
              (.app2 (VM.perOps Y).trans (.fst4 (.var 2)) (.app (VM.perOps Y).sym (.snd (.var 0)))))
            (.app (VM.compileRawProof true mono)
              (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))))))).stripThunks = _ :=
        sf_clam (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
          (sf_letE (sf_app (sf_snd (sf_fth4 (sf_var 1))) sf_unit)
          (sf_letE
            (sf_app2 (VM.perOps_trans_stripThunks Y) (sf_snd (sf_var 1))
              (sf_app2 (VM.perOps_trans_stripThunks Y) (sf_fst4 (sf_var 2))
                (sf_app (VM.perOps_sym_stripThunks Y) (sf_snd (sf_var 0)))))
            (sf_app (compileRawProof_stripThunks mono true)
              (sf_tuple4 (sf_fst (sf_var 2)) (sf_fst (sf_var 1)) (sf_var 0) (sf_var 0))))))
      cases X with
      | top => rfl
      | nat => rfl
      | omega => exact sf_ite diag sf_valIdOmegaExpr hFull
      | fib _ _ _ _ _ | exp _ _ => exact sf_ite diag rfl hFull
    | .im _ B _, diag => by
      dsimp only [VM.compileRawMor]
      exact sf_ite (diag || VM.isDiscrete B) sf_valIdOmegaExpr
        (sf_clam (sf_pair
          (sf_lam (sf_pair (sf_fst (sf_var 0))
            (sf_app2 (VM.perOps_trans_stripThunks B) (sf_snd (sf_var 0)) (sf_var 1))))
          (sf_lam (sf_pair (sf_fst (sf_var 0))
            (sf_app2 (VM.perOps_trans_stripThunks B) (sf_snd (sf_var 0))
              (sf_app (VM.perOps_sym_stripThunks B) (sf_var 1)))))))
    | .imDescParam P _ B Z _ f hResp, diag => by
      dsimp only [VM.compileRawMor]
      cases Z with
      | top => rfl
      | nat =>
        exact sf_ite (diag || VM.isDiscrete P)
          (sf_clam (sf_app (compileRawMor_stripThunks f true)
            (sf_tuple4 (sf_fst4 (sf_var 0))
              (sf_fst (sf_app (sf_snd (sf_thd4 (sf_snd4 (sf_var 0)))) sf_unit)) sf_unit sf_unit)))
          (sf_clam (sf_app (compileRawMor_stripThunks f true)
            (sf_tuple4 (sf_app (VM.perOps_dom_stripThunks P) (sf_fst4 (sf_var 0)))
              (sf_fst (sf_app (sf_snd (sf_thd4 (sf_snd4 (sf_var 0)))) sf_unit)) sf_unit sf_unit)))
      | omega =>
        have hhCall := sf_letE (sf_app (sf_snd (sf_thd4 (sf_snd4 (sf_var 1)))) sf_unit)
          (sf_letE (sf_app (sf_snd (sf_fth4 (sf_snd4 (sf_var 2)))) sf_unit)
          (sf_letE (sf_app2 (VM.perOps_trans_stripThunks B) (sf_snd (sf_var 1))
            (sf_app2 (VM.perOps_trans_stripThunks B) (sf_fst4 (sf_snd4 (sf_var 3)))
              (sf_app (VM.perOps_sym_stripThunks B) (sf_snd (sf_var 0)))))
            (sf_app (compileRawProof_stripThunks hResp false)
              (sf_tuple4 (sf_fst4 (sf_var 4))
                (sf_tuple4 (sf_fst (sf_var 2)) (sf_fst (sf_var 1)) (sf_var 0) (sf_var 0))
                sf_unit sf_unit))))
        exact sf_ite diag sf_valIdOmegaExpr
          (sf_clam (sf_pair
            (sf_lam (sf_app (sf_fst hhCall) (sf_var 0)))
            (sf_lam (sf_app (sf_snd hhCall) (sf_var 0)))))
      | fib _ _ _ _ _ | exp _ _ =>
        exact sf_ite diag
          (sf_clam (sf_app (compileRawMor_stripThunks f true)
            (sf_tuple4 (sf_fst4 (sf_var 0))
              (sf_fst (sf_app (sf_snd (sf_thd4 (sf_snd4 (sf_var 0)))) sf_unit)) sf_unit sf_unit)))
          (sf_clam
            (sf_letE (sf_app (sf_snd (sf_thd4 (sf_snd4 (sf_var 0)))) sf_unit)
            (sf_letE (sf_app (sf_snd (sf_fth4 (sf_snd4 (sf_var 1)))) sf_unit)
              (sf_app (sf_app (sf_app (VM.perOps_lazyEq_stripThunks _)
                (sf_app (compileRawMor_stripThunks f true)
                  (sf_tuple4 (sf_app (VM.perOps_dom_stripThunks P) (sf_fst4 (sf_var 2)))
                    (sf_fst (sf_var 1)) sf_unit sf_unit)))
                (sf_app (compileRawMor_stripThunks f true)
                  (sf_tuple4 (sf_app (VM.perOps_cod_stripThunks P) (sf_fst4 (sf_var 2)))
                    (sf_fst (sf_var 0)) sf_unit sf_unit)))
                (sf_lam
                  (sf_letE (sf_app2 (VM.perOps_trans_stripThunks B) (sf_snd (sf_var 2))
                    (sf_app2 (VM.perOps_trans_stripThunks B) (sf_fst4 (sf_snd4 (sf_var 3)))
                      (sf_app (VM.perOps_sym_stripThunks B) (sf_snd (sf_var 1)))))
                    (sf_app (compileRawProof_stripThunks hResp false)
                      (sf_tuple4 (sf_fst4 (sf_var 4))
                        (sf_tuple4 (sf_fst (sf_var 3)) (sf_fst (sf_var 2)) (sf_var 0) (sf_var 0))
                        sf_unit sf_unit))))))))

  private theorem compileRawProof_stripThunks :
      ∀ (p : RawProof) (diag : Bool),
        (VM.compileRawProof diag p).stripThunks = VM.compileRawProof diag p
    | .refl _ _ f, diag => compileRawMor_stripThunks f diag
    | .sym X Y f g p, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete X
      have hSymOmega :
          (if VM.isExtEq p then if d then VM.valIdOmegaExpr else VM.compileRawMor d g
           else if d then
             .clam (.pair
               (.lam (.app (.snd (.app (VM.compileRawProof true p) (.var 1))) (.var 0)))
               (.lam (.app (.fst (.app (VM.compileRawProof true p) (.var 1))) (.var 0))))
           else
             .clam (.pair
               (.lam (.app (.snd (.app (VM.compileRawProof false p) (.app (VM.perOps X).sym (.var 1)))) (.var 0)))
               (.lam (.app (.fst (.app (VM.compileRawProof false p) (.app (VM.perOps X).sym (.var 1)))) (.var 0))))).stripThunks = _ :=
        sf_ite (VM.isExtEq p)
          (sf_ite d sf_valIdOmegaExpr (compileRawMor_stripThunks g d))
          (sf_ite d
            (sf_clam (sf_pair
              (sf_lam (sf_app (sf_snd (sf_app (compileRawProof_stripThunks p true) (sf_var 1))) (sf_var 0)))
              (sf_lam (sf_app (sf_fst (sf_app (compileRawProof_stripThunks p true) (sf_var 1))) (sf_var 0)))))
            (sf_clam (sf_pair
              (sf_lam (sf_app (sf_snd (sf_app (compileRawProof_stripThunks p false)
                (sf_app (VM.perOps_sym_stripThunks X) (sf_var 1)))) (sf_var 0)))
              (sf_lam (sf_app (sf_fst (sf_app (compileRawProof_stripThunks p false)
                (sf_app (VM.perOps_sym_stripThunks X) (sf_var 1)))) (sf_var 0))))))
      have hSymNonOmega : ∀ {oy : VM.PerOps},
          oy.sym.stripThunks = oy.sym → oy.lazyEq.stripThunks = oy.lazyEq →
          (if VM.isExtEq p then VM.compileRawMor d g
           else if d then
             .clam (.app (.app (.app oy.lazyEq (.app (VM.compileRawMor true g) (.var 0)))
               (.app (VM.compileRawMor true f) (.var 0)))
               (.lam (.app oy.sym (.app (VM.compileRawProof true p) (.var 1)))))
           else
             .clam (.app (.app (.app oy.lazyEq (.app (VM.compileRawMor true g) (.app (VM.perOps X).dom (.var 0))))
               (.app (VM.compileRawMor true f) (.app (VM.perOps X).cod (.var 0))))
               (.lam (.app oy.sym (.app (VM.compileRawProof false p) (.app (VM.perOps X).sym (.var 1))))))).stripThunks = _ :=
        fun hSym hLazy =>
          sf_ite (VM.isExtEq p) (compileRawMor_stripThunks g d)
            (sf_ite d
              (sf_clam (sf_app (sf_app (sf_app hLazy
                (sf_app (compileRawMor_stripThunks g true) (sf_var 0)))
                (sf_app (compileRawMor_stripThunks f true) (sf_var 0)))
                (sf_lam (sf_app hSym (sf_app (compileRawProof_stripThunks p true) (sf_var 1))))))
              (sf_clam (sf_app (sf_app (sf_app hLazy
                (sf_app (compileRawMor_stripThunks g true) (sf_app (VM.perOps_dom_stripThunks X) (sf_var 0))))
                (sf_app (compileRawMor_stripThunks f true) (sf_app (VM.perOps_cod_stripThunks X) (sf_var 0))))
                (sf_lam (sf_app hSym (sf_app (compileRawProof_stripThunks p false)
                  (sf_app (VM.perOps_sym_stripThunks X) (sf_var 1))))))))
      cases Y with
      | top => rfl
      | nat => exact compileRawMor_stripThunks g d
      | omega => exact hSymOmega
      | fib _ _ _ _ _ =>
        exact hSymNonOmega (VM.perOps_sym_stripThunks _) (VM.perOps_lazyEq_stripThunks _)
      | exp _ _ =>
        exact hSymNonOmega (VM.perOps_sym_stripThunks _) (VM.perOps_lazyEq_stripThunks _)
    | .trans X Y f _ h p q, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete X
      refine sf_ite (VM.matchDiagEqProj X f h) (sf_compileDiagEqProj d Y) ?_
      have hTrOmega :
          (if VM.isExtEq p && VM.isExtEq q then
             if d then VM.valIdOmegaExpr else VM.compileRawMor d f
           else if VM.isExtEq p then VM.compileRawProof d q
           else if VM.isExtEq q then VM.compileRawProof d p
           else if d then
             .clam (.pair
               (.lam (.app (.fst (.app (VM.compileRawProof true q) (.var 1)))
                 (.app (.fst (.app (VM.compileRawProof true p) (.var 1))) (.var 0))))
               (.lam (.app (.snd (.app (VM.compileRawProof true p) (.var 1)))
                 (.app (.snd (.app (VM.compileRawProof true q) (.var 1))) (.var 0)))))
           else
             .clam (.pair
               (.lam (.app (.fst (.app (VM.compileRawProof false q) (.var 1)))
                 (.app (.fst (.app (VM.compileRawProof true p) (.app (VM.perOps X).dom (.var 1)))) (.var 0))))
               (.lam (.app (.snd (.app (VM.compileRawProof true p) (.app (VM.perOps X).dom (.var 1))))
                 (.app (.snd (.app (VM.compileRawProof false q) (.var 1))) (.var 0)))))).stripThunks = _ :=
        sf_ite (VM.isExtEq p && VM.isExtEq q)
          (sf_ite d sf_valIdOmegaExpr (compileRawMor_stripThunks f d))
          (sf_ite (VM.isExtEq p) (compileRawProof_stripThunks q d)
            (sf_ite (VM.isExtEq q) (compileRawProof_stripThunks p d)
              (sf_ite d
                (sf_clam (sf_pair
                  (sf_lam (sf_app (sf_fst (sf_app (compileRawProof_stripThunks q true) (sf_var 1)))
                    (sf_app (sf_fst (sf_app (compileRawProof_stripThunks p true) (sf_var 1))) (sf_var 0))))
                  (sf_lam (sf_app (sf_snd (sf_app (compileRawProof_stripThunks p true) (sf_var 1)))
                    (sf_app (sf_snd (sf_app (compileRawProof_stripThunks q true) (sf_var 1))) (sf_var 0))))))
                (sf_clam (sf_pair
                  (sf_lam (sf_app (sf_fst (sf_app (compileRawProof_stripThunks q false) (sf_var 1)))
                    (sf_app (sf_fst (sf_app (compileRawProof_stripThunks p true)
                      (sf_app (VM.perOps_dom_stripThunks X) (sf_var 1)))) (sf_var 0))))
                  (sf_lam (sf_app (sf_snd (sf_app (compileRawProof_stripThunks p true)
                    (sf_app (VM.perOps_dom_stripThunks X) (sf_var 1))))
                    (sf_app (sf_snd (sf_app (compileRawProof_stripThunks q false) (sf_var 1))) (sf_var 0)))))))))
      have hTrNonOmega : ∀ {oy : VM.PerOps},
          oy.trans.stripThunks = oy.trans → oy.lazyEq.stripThunks = oy.lazyEq →
          (if VM.isExtEq p && VM.isExtEq q then VM.compileRawMor d f
           else if VM.isExtEq p then VM.compileRawProof d q
           else if VM.isExtEq q then VM.compileRawProof d p
           else if d then
             .clam (.app (.app (.app oy.lazyEq (.app (VM.compileRawMor true f) (.var 0)))
               (.app (VM.compileRawMor true h) (.var 0)))
               (.lam (.app2 oy.trans (.app (VM.compileRawProof true p) (.var 1))
                 (.app (VM.compileRawProof true q) (.var 1)))))
           else
             .clam (.app (.app (.app oy.lazyEq (.app (VM.compileRawMor true f) (.app (VM.perOps X).dom (.var 0))))
               (.app (VM.compileRawMor true h) (.app (VM.perOps X).cod (.var 0))))
               (.lam (.app2 oy.trans (.app (VM.compileRawProof true p) (.app (VM.perOps X).dom (.var 1)))
                 (.app (VM.compileRawProof false q) (.var 1)))))).stripThunks = _ :=
        fun hTr hLazy =>
          sf_ite (VM.isExtEq p && VM.isExtEq q) (compileRawMor_stripThunks f d)
            (sf_ite (VM.isExtEq p) (compileRawProof_stripThunks q d)
              (sf_ite (VM.isExtEq q) (compileRawProof_stripThunks p d)
                (sf_ite d
                  (sf_clam (sf_app (sf_app (sf_app hLazy
                    (sf_app (compileRawMor_stripThunks f true) (sf_var 0)))
                    (sf_app (compileRawMor_stripThunks h true) (sf_var 0)))
                    (sf_lam (sf_app2 hTr
                      (sf_app (compileRawProof_stripThunks p true) (sf_var 1))
                      (sf_app (compileRawProof_stripThunks q true) (sf_var 1))))))
                  (sf_clam (sf_app (sf_app (sf_app hLazy
                    (sf_app (compileRawMor_stripThunks f true) (sf_app (VM.perOps_dom_stripThunks X) (sf_var 0))))
                    (sf_app (compileRawMor_stripThunks h true) (sf_app (VM.perOps_cod_stripThunks X) (sf_var 0))))
                    (sf_lam (sf_app2 hTr
                      (sf_app (compileRawProof_stripThunks p true)
                        (sf_app (VM.perOps_dom_stripThunks X) (sf_var 1)))
                      (sf_app (compileRawProof_stripThunks q false) (sf_var 1)))))))))
      cases Y with
      | top => rfl
      | nat => exact compileRawMor_stripThunks f d
      | omega => exact hTrOmega
      | fib _ _ _ _ _ =>
        exact hTrNonOmega (VM.perOps_trans_stripThunks _) (VM.perOps_lazyEq_stripThunks _)
      | exp _ _ =>
        exact hTrNonOmega (VM.perOps_trans_stripThunks _) (VM.perOps_lazyEq_stripThunks _)
    | .cong X Y Z f₁ _ g₁ _ p q, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete X
      have hf₁ := compileRawMor_stripThunks f₁ (d || VM.isDiscrete Y)
      have hg₁ := compileRawMor_stripThunks g₁ d
      have hRest : (if VM.isExtEq p && VM.isExtEq q then
          VM.compExpr f₁ g₁ (VM.compileRawMor (d || VM.isDiscrete Y) f₁) (VM.compileRawMor d g₁)
        else if VM.isExtEq p then
          VM.compExprL f₁ (VM.compileRawMor (VM.isDiscrete Y) f₁) (VM.compileRawProof d q)
        else if VM.isExtEq q then
          VM.compExprR g₁ (VM.compileRawProof (d || VM.isDiscrete Y) p) (VM.compileRawMor d g₁)
        else .clam (.app (VM.compileRawProof (VM.isDiscrete Y) p)
          (.app (VM.compileRawProof d q) (.var 0)))).stripThunks = _ :=
        sf_ite (VM.isExtEq p && VM.isExtEq q) (sf_compExpr f₁ g₁ hf₁ hg₁)
          (sf_ite (VM.isExtEq p)
            (sf_compExprL f₁ (compileRawMor_stripThunks f₁ (VM.isDiscrete Y)) (compileRawProof_stripThunks q d))
            (sf_ite (VM.isExtEq q)
              (sf_compExprR g₁ (compileRawProof_stripThunks p (d || VM.isDiscrete Y)) hg₁)
              (sf_clam (sf_app (compileRawProof_stripThunks p (VM.isDiscrete Y))
                (sf_app (compileRawProof_stripThunks q d) (sf_var 0))))))
      cases Z with
      | top => rfl
      | nat => exact sf_compExpr f₁ g₁ hf₁ hg₁
      | omega =>
        exact sf_ite (VM.isExtEq p && VM.isExtEq q)
          (sf_ite d sf_valIdOmegaExpr (sf_compExpr f₁ g₁ hf₁ hg₁))
          (sf_ite (VM.isExtEq p)
            (sf_compExprL f₁ (compileRawMor_stripThunks f₁ (VM.isDiscrete Y)) (compileRawProof_stripThunks q d))
            (sf_ite (VM.isExtEq q)
              (sf_compExprR g₁ (compileRawProof_stripThunks p (d || VM.isDiscrete Y)) hg₁)
              (sf_clam (sf_app (compileRawProof_stripThunks p (VM.isDiscrete Y))
                (sf_app (compileRawProof_stripThunks q d) (sf_var 0))))))
      | fib _ _ _ _ _ => exact hRest
      | exp _ _ => exact hRest
    | .ass X Y Z U f g h, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete X
      have hC := sf_compExprL f (compileRawMor_stripThunks f (d || VM.isDiscrete Z))
        (sf_compExpr g h (compileRawMor_stripThunks g (d || VM.isDiscrete Y))
          (compileRawMor_stripThunks h d))
      cases U with
      | top => rfl
      | omega => exact sf_ite d sf_valIdOmegaExpr hC
      | nat | fib _ _ _ _ _ | exp _ _ => exact hC
    | .leftId _ _ f, diag => compileRawMor_stripThunks f diag
    | .rightId _ _ f, diag => compileRawMor_stripThunks f diag
    | .term _ _ _, _ => rfl
    | .pi1Pi2 _ _ S _ g, diag => by
      cases S with
      | top => rfl
      | nat => rfl
      | omega | fib _ _ _ _ _ | exp _ _ =>
        exact sf_ite diag rfl
          (sf_clam (sf_app2 (VM.perOps_trans_stripThunks _) (sf_thd4 (sf_var 0))
            (sf_app (compileRawMor_stripThunks g false) (sf_snd4 (sf_var 0)))))
    | .fib1 _ _ _ _ _ _ u _ _, diag => compileRawMor_stripThunks u diag
    | .fib2 _ _ _ _ _ _ _ v _, diag => compileRawMor_stripThunks v diag
    | .fibUnique _ _ S Z _ _ a b p₁ p₂, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete Z
      cases S with
      | top =>
        exact sf_ite (VM.isExtEq p₁ && VM.isExtEq p₂)
          (compileRawMor_stripThunks a d)
          (sf_clam (sf_tuple4
            (sf_app (compileRawProof_stripThunks p₁ d) (sf_var 0))
            (sf_app (compileRawProof_stripThunks p₂ d) (sf_var 0))
            sf_unit sf_unit))
      | nat | omega | fib _ _ _ _ _ | exp _ _ =>
        exact sf_clam (sf_tuple4
          (sf_app (compileRawProof_stripThunks p₁ d) (sf_var 0))
          (sf_app (compileRawProof_stripThunks p₂ d) (sf_var 0))
          (sf_thd4 (sf_app (compileRawMor_stripThunks a d) (sf_var 0)))
          (sf_fth4 (sf_app (compileRawMor_stripThunks b d) (sf_var 0))))
    | .curryEval _ _ _ f _, diag => compileRawMor_stripThunks f diag
    | .curryUnique X _ Z f g _ p, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete Z
      have hSelf : (VM.Expr.clam (.lam (.app (VM.compileRawMor (VM.isDiscrete X) f)
          (.tuple4 (.var 1) (.var 0) .unit .unit)))).stripThunks = _ :=
        sf_clam (sf_lam (sf_app (compileRawMor_stripThunks f (VM.isDiscrete X))
          (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit)))
      refine sf_ite (VM.isExtEq p) ?_ ?_
      · cases Z with
        | top =>
          exact sf_clam (sf_letE (sf_app hSelf sf_unit)
            (sf_tuple3 (sf_fst3 (sf_app (compileRawMor_stripThunks g true) (sf_var 1)))
              (sf_var 0) (sf_var 0)))
        | nat =>
          exact sf_clam (sf_letE (sf_app hSelf (sf_var 0))
            (sf_tuple3 (sf_fst3 (sf_app (compileRawMor_stripThunks g true) (sf_var 1)))
              (sf_var 0) (sf_var 0)))
        | omega | fib _ _ _ _ _ | exp _ _ =>
          exact sf_ite d
            (sf_clam (sf_letE (sf_app hSelf (sf_app (VM.perOps_cod_stripThunks _) (sf_var 0)))
              (sf_tuple3 (sf_fst3 (sf_app (compileRawMor_stripThunks g true) (sf_var 1)))
                (sf_var 0) (sf_var 0))))
            (sf_clam (sf_tuple3
              (sf_fst3 (sf_app (compileRawMor_stripThunks g false) (sf_var 0)))
              (sf_app hSelf (sf_app (VM.perOps_cod_stripThunks _) (sf_var 0)))
              (sf_app
                (sf_clam (sf_lam (sf_app (compileRawMor_stripThunks f false)
                  (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit))))
                (sf_var 0))))
      · let dP := d && VM.isDiscrete X
        cases Z with
        | top =>
          exact sf_clam (sf_tuple3
            (sf_fst3 (sf_app (compileRawMor_stripThunks g true) (sf_var 0)))
            (sf_app hSelf sf_unit)
            (sf_lam (sf_app (compileRawProof_stripThunks p dP)
              (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit))))
        | nat =>
          exact sf_clam (sf_tuple3
            (sf_fst3 (sf_app (compileRawMor_stripThunks g true) (sf_var 0)))
            (sf_app hSelf (sf_var 0))
            (sf_lam (sf_app (compileRawProof_stripThunks p dP)
              (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit))))
        | omega | fib _ _ _ _ _ | exp _ _ =>
          exact sf_clam (sf_tuple3
            (sf_fst3 (sf_app (compileRawMor_stripThunks g d) (sf_var 0)))
            (sf_app hSelf (sf_app (VM.perOps_cod_stripThunks _) (sf_var 0)))
            (sf_lam (sf_app (compileRawProof_stripThunks p dP)
              (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit))))
    | .recZ _ z _, _ => compileRawMor_stripThunks z true
    | .recS X z s, _ => by
      cases X with
      | top => rfl
      | omega => exact sf_valIdOmegaExpr
      | nat | fib _ _ _ _ _ | exp _ _ =>
        exact sf_clam (sf_letE (compileRawMor_stripThunks s true)
          (sf_app (sf_var 0)
            (sf_natRec
              (sf_app (compileRawMor_stripThunks z true) sf_unit)
              (sf_lam (sf_lam (sf_app (sf_var 2) (sf_var 0))))
              (sf_var 1))))
    | .recUnique X _ s f pz ps, _ => by
      cases X with
      | top => rfl
      | nat => exact compileRawMor_stripThunks f true
      | omega | fib _ _ _ _ _ | exp _ _ =>
        exact sf_clam (sf_natRec
          (sf_app (compileRawProof_stripThunks pz true) sf_unit)
          (sf_lam (sf_lam
            (sf_app2 (VM.perOps_trans_stripThunks _)
              (sf_app (compileRawProof_stripThunks ps true) (sf_var 1))
              (sf_app (compileRawMor_stripThunks s false) (sf_var 0)))))
          (sf_var 0))
    | .chiComm X _ f _, _ =>
      sf_clam (sf_letE (sf_app (VM.perOps_dom_stripThunks X) (sf_var 0))
        (sf_pair (sf_lam sf_unit)
          (sf_lam (sf_pair (sf_var 1) (sf_app (compileRawMor_stripThunks f true) (sf_var 1))))))
    | .omegaFactor _ Y _ _, diag => by
      cases Y with
      | top => rfl
      | nat => rfl
      | omega | fib _ _ _ _ _ | exp _ _ =>
        exact sf_ite diag
          (sf_clam (sf_snd (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)))
          (sf_clam (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
            (sf_app2 (VM.perOps_trans_stripThunks _) (sf_snd (sf_var 0)) (sf_fst4 (sf_var 1)))))
    | .chiUnique Y f g u v p₁ p₂, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete Y
      refine sf_clam (sf_pair (sf_lam ?_) (sf_lam ?_))
      · exact sf_ite (VM.isExtEq p₁)
          (sf_ite d
            (sf_letE (sf_pair (sf_lam sf_unit) (sf_lam (sf_var 1)))
            (sf_letE (sf_tuple4 (sf_app (VM.perOps_dom_stripThunks Y) (sf_var 2)) sf_unit (sf_var 0) (sf_var 0))
            (sf_letE (sf_app (compileRawMor_stripThunks u true) (sf_var 0))
              (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit))))
            (sf_letE (sf_pair (sf_lam sf_unit) (sf_lam (sf_var 1)))
            (sf_letE (sf_tuple4 (sf_app (VM.perOps_dom_stripThunks Y) (sf_var 2)) sf_unit (sf_var 0) (sf_var 0))
            (sf_letE (sf_app (compileRawMor_stripThunks u true) (sf_var 0))
            (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
              (sf_app (sf_fst (sf_app (compileRawMor_stripThunks g false) (sf_var 5))) (sf_var 0)))))))
          (sf_letE (sf_pair (sf_lam sf_unit) (sf_lam (sf_var 1)))
          (sf_letE (sf_tuple4 (sf_app (VM.perOps_dom_stripThunks Y) (sf_var 2)) sf_unit (sf_var 0) (sf_var 0))
          (sf_letE (sf_app (compileRawMor_stripThunks u true) (sf_var 0))
          (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
          (sf_letE (sf_app (compileRawProof_stripThunks p₁ true) (sf_var 2))
          (sf_letE (sf_app2 (VM.perOps_trans_stripThunks Y) (sf_var 0) (sf_var 6))
            (sf_app (sf_fst (sf_app (compileRawMor_stripThunks g false) (sf_var 0))) (sf_var 2))))))))
      · exact sf_ite (VM.isExtEq p₂)
          (sf_ite d
            (sf_letE (sf_pair (sf_lam sf_unit) (sf_lam (sf_var 1)))
            (sf_letE (sf_tuple4 (sf_app (VM.perOps_cod_stripThunks Y) (sf_var 2)) sf_unit (sf_var 0) (sf_var 0))
            (sf_letE (sf_app (compileRawMor_stripThunks v true) (sf_var 0))
              (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit))))
            (sf_letE (sf_pair (sf_lam sf_unit) (sf_lam (sf_var 1)))
            (sf_letE (sf_tuple4 (sf_app (VM.perOps_cod_stripThunks Y) (sf_var 2)) sf_unit (sf_var 0) (sf_var 0))
            (sf_letE (sf_app (compileRawMor_stripThunks v true) (sf_var 0))
            (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
              (sf_app (sf_fst (sf_app (compileRawMor_stripThunks f false)
                (sf_app (VM.perOps_sym_stripThunks Y) (sf_var 5)))) (sf_var 0)))))))
          (sf_letE (sf_pair (sf_lam sf_unit) (sf_lam (sf_var 1)))
          (sf_letE (sf_tuple4 (sf_app (VM.perOps_cod_stripThunks Y) (sf_var 2)) sf_unit (sf_var 0) (sf_var 0))
          (sf_letE (sf_app (compileRawMor_stripThunks v true) (sf_var 0))
          (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
          (sf_letE (sf_app (compileRawProof_stripThunks p₂ true) (sf_var 2))
          (sf_letE (sf_app2 (VM.perOps_trans_stripThunks Y) (sf_var 0)
            (sf_app (VM.perOps_sym_stripThunks Y) (sf_var 6)))
            (sf_app (sf_fst (sf_app (compileRawMor_stripThunks f false) (sf_var 0))) (sf_var 2))))))))
    | .imIntro E _ p, diag =>
      sf_ite (diag || VM.isDiscrete E)
        (sf_clam (sf_pair (sf_lam sf_unit)
          (sf_lam (sf_pair (sf_var 1) (sf_app (compileRawMor_stripThunks p true) (sf_var 1))))))
        (sf_clam (sf_pair (sf_lam sf_unit)
          (sf_lam (sf_letE (sf_app (VM.perOps_dom_stripThunks E) (sf_var 1))
            (sf_pair (sf_var 0) (sf_app (compileRawMor_stripThunks p true) (sf_var 0)))))))
    | .imElim _ _ _ ψ h, _ =>
      sf_clam (sf_letE (sf_app (sf_snd (sf_thd4 (sf_var 0))) sf_unit)
        (sf_pair (sf_lam sf_unit)
          (sf_lam (sf_app (sf_fst (sf_app (compileRawMor_stripThunks ψ false) (sf_snd (sf_var 1))))
            (sf_app (sf_snd (sf_app (compileRawProof_stripThunks h true) (sf_fst (sf_var 1)))) (sf_var 0))))))
    | .imElimParam P E _ p ρ h, _ =>
      sf_clam (sf_pair (sf_lam sf_unit)
        (sf_lam
          (sf_letE (sf_app (VM.perOps_dom_stripThunks P) (sf_fst4 (sf_var 1)))
          (sf_letE (sf_app (sf_snd (sf_thd4 (sf_snd4 (sf_var 2)))) sf_unit)
          (sf_letE (sf_app (VM.perOps_dom_stripThunks E) (sf_fst (sf_var 0)))
          (sf_letE (sf_app
            (sf_wrapFibWitness .omega (sf_clam (sf_pair (sf_lam sf_unit)
              (sf_lam (sf_pair (sf_var 1) (sf_app (compileRawMor_stripThunks p true) (sf_var 1)))))))
            (sf_var 0))
            (sf_app (sf_fst (sf_app (compileRawMor_stripThunks ρ false)
              (sf_tuple4 (sf_var 3)
                (sf_tuple4 (sf_snd (sf_var 2)) sf_unit (sf_var 0) (sf_thd4 (sf_snd4 (sf_var 5))))
                sf_unit (sf_thd4 (sf_var 5)))))
              (sf_app (sf_snd (sf_app (compileRawProof_stripThunks h true)
                (sf_tuple4 (sf_var 3) (sf_var 1) sf_unit sf_unit))) (sf_var 4)))))))))
    | .imDescParamBeta P E B Z p f hResp, diag => by
      dsimp only [VM.compileRawProof]
      cases Z with
      | top => rfl
      | nat => exact compileRawMor_stripThunks f diag
      | omega =>
        have hhBetaT := sf_letE (sf_app (VM.perOps_dom_stripThunks E) (sf_snd4 (sf_var 1)))
          (sf_letE (sf_app (compileRawMor_stripThunks p true) (sf_var 0))
            (sf_app (compileRawProof_stripThunks hResp true)
              (sf_tuple4 (sf_fst4 (sf_var 3))
                (sf_tuple4 (sf_var 1) (sf_snd4 (sf_var 3)) (sf_var 0) (sf_var 0))
                sf_unit sf_unit)))
        have hhBetaF := sf_letE (sf_app (VM.perOps_dom_stripThunks E) (sf_snd4 (sf_var 1)))
          (sf_letE (sf_app2 (VM.perOps_trans_stripThunks B)
            (sf_app (compileRawMor_stripThunks p true) (sf_var 0))
            (sf_app (compileRawMor_stripThunks p false) (sf_snd4 (sf_var 2))))
            (sf_app (compileRawProof_stripThunks hResp false)
              (sf_tuple4 (sf_fst4 (sf_var 3))
                (sf_tuple4 (sf_var 1) (sf_app (VM.perOps_cod_stripThunks E) (sf_snd4 (sf_var 3)))
                  (sf_var 0) (sf_var 0))
                sf_unit sf_unit)))
        exact sf_ite diag
          (sf_clam (sf_pair
            (sf_lam (sf_app (sf_fst hhBetaT) (sf_var 0)))
            (sf_lam (sf_app (sf_snd hhBetaT) (sf_var 0)))))
          (sf_clam (sf_pair
            (sf_lam (sf_app (sf_fst hhBetaF) (sf_var 0)))
            (sf_lam (sf_app (sf_snd hhBetaF) (sf_var 0)))))
      | fib _ _ _ _ _ | exp _ _ =>
        have hhBetaT := sf_letE (sf_app (VM.perOps_dom_stripThunks E) (sf_snd4 (sf_var 1)))
          (sf_letE (sf_app (compileRawMor_stripThunks p true) (sf_var 0))
            (sf_app (compileRawProof_stripThunks hResp true)
              (sf_tuple4 (sf_fst4 (sf_var 3))
                (sf_tuple4 (sf_var 1) (sf_snd4 (sf_var 3)) (sf_var 0) (sf_var 0))
                sf_unit sf_unit)))
        have hhBetaF := sf_letE (sf_app (VM.perOps_dom_stripThunks E) (sf_snd4 (sf_var 1)))
          (sf_letE (sf_app2 (VM.perOps_trans_stripThunks B)
            (sf_app (compileRawMor_stripThunks p true) (sf_var 0))
            (sf_app (compileRawMor_stripThunks p false) (sf_snd4 (sf_var 2))))
            (sf_app (compileRawProof_stripThunks hResp false)
              (sf_tuple4 (sf_fst4 (sf_var 3))
                (sf_tuple4 (sf_var 1) (sf_app (VM.perOps_cod_stripThunks E) (sf_snd4 (sf_var 3)))
                  (sf_var 0) (sf_var 0))
                sf_unit sf_unit)))
        exact sf_ite diag
          (sf_clam (sf_app (sf_app (sf_app (VM.perOps_lazyEq_stripThunks _)
            (sf_app (compileRawMor_stripThunks f true)
              (sf_tuple4 (sf_fst4 (sf_var 0))
                (sf_app (VM.perOps_dom_stripThunks E) (sf_snd4 (sf_var 0))) sf_unit sf_unit)))
            (sf_app (compileRawMor_stripThunks f true) (sf_var 0)))
            (sf_lam hhBetaT)))
          (sf_clam (sf_app (sf_app (sf_app (VM.perOps_lazyEq_stripThunks _)
            (sf_app (compileRawMor_stripThunks f true)
              (sf_tuple4 (sf_app (VM.perOps_dom_stripThunks P) (sf_fst4 (sf_var 0)))
                (sf_app (VM.perOps_dom_stripThunks E) (sf_snd4 (sf_var 0))) sf_unit sf_unit)))
            (sf_app (compileRawMor_stripThunks f true)
              (sf_tuple4 (sf_app (VM.perOps_cod_stripThunks P) (sf_fst4 (sf_var 0)))
                (sf_app (VM.perOps_cod_stripThunks E) (sf_snd4 (sf_var 0))) sf_unit sf_unit)))
            (sf_lam hhBetaF)))
    | .diagElim Γ X _ t u h, diag => by
      dsimp only [VM.compileRawProof]
      let d := diag || VM.isDiscrete Γ
      cases X with
      | top => rfl
      | nat => exact compileRawMor_stripThunks t d
      | omega | fib _ _ _ _ _ | exp _ _ =>
        exact sf_ite d
          (sf_clam (sf_app (sf_app (sf_app (VM.perOps_lazyEq_stripThunks _)
            (sf_app (compileRawMor_stripThunks t true) (sf_var 0)))
            (sf_app (compileRawMor_stripThunks u true) (sf_var 0)))
            (sf_lam (sf_letE (sf_snd (sf_app (sf_snd (sf_app (compileRawProof_stripThunks h true) (sf_var 1))) sf_unit))
              (sf_app2 (VM.perOps_trans_stripThunks _) (sf_app (VM.perOps_sym_stripThunks _) (sf_fst4 (sf_var 0)))
                (sf_snd4 (sf_var 0)))))))
          (sf_clam (sf_letE (sf_app (VM.perOps_dom_stripThunks Γ) (sf_var 0))
            (sf_app (sf_app (sf_app (VM.perOps_lazyEq_stripThunks _)
              (sf_app (compileRawMor_stripThunks t true) (sf_var 0)))
              (sf_app (compileRawMor_stripThunks u true) (sf_app (VM.perOps_cod_stripThunks Γ) (sf_var 1))))
              (sf_lam (sf_letE (sf_snd (sf_app (sf_snd (sf_app (compileRawProof_stripThunks h true) (sf_var 1))) sf_unit))
                (sf_app2 (VM.perOps_trans_stripThunks _)
                  (sf_app2 (VM.perOps_trans_stripThunks _)
                    (sf_app (VM.perOps_sym_stripThunks _) (sf_fst4 (sf_var 0))) (sf_snd4 (sf_var 0)))
                  (sf_app (compileRawMor_stripThunks u false) (sf_var 3))))))))
    | .acNat E Γ p hSurj, _ =>
      let hBodyLhs := sf_compExpr p (.eval .nat E)
        (compileRawMor_stripThunks p true) (sf_acNatEvalExpr E)
      let hSelfLhs := sf_clam (sf_lam (sf_app hBodyLhs
        (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit)))
      let hSelfRhs := sf_clam (sf_lam (sf_app (sf_clam (sf_var 0))
        (sf_tuple4 (sf_var 1) (sf_var 0) sf_unit sf_unit)))
      let hch := compileRawProof_stripThunks hSurj true
      let hvfS := sf_lam (sf_fst (sf_app (sf_snd (sf_app hch
        (sf_tuple4 (sf_var 2) (sf_var 0) sf_unit sf_unit))) sf_unit))
      let hefSec := sf_lam (sf_snd (sf_app (sf_snd (sf_app hch
        (sf_tuple4 (sf_var 4) (sf_var 0) sf_unit sf_unit))) sf_unit))
      let hesSec := sf_tuple3 (sf_app hSelfLhs (sf_var 0)) (sf_app hSelfRhs (sf_var 3)) hefSec
      let hbwd := sf_letE hvfS (sf_letE (sf_tuple3 (sf_var 0) (sf_var 0) (sf_var 0))
        (sf_letE hesSec (sf_pair (sf_tuple4 (sf_var 1) (sf_var 4) (sf_var 0) (sf_var 0)) (sf_var 4))))
      sf_clam (sf_letE (sf_app (VM.perOps_dom_stripThunks Γ) (sf_var 0))
        (sf_pair (sf_lam sf_unit) (sf_lam hbwd)))
end

def Ob.ofRaw (X : RawOb) (hWf : WfOb X) : Ob :=
  { rawT        := Thunk.pure X
    wf          := hWf
    kind        := VM.obKind X
    hKind       := rfl
    perOpsT     := Thunk.mk fun () => VM.perOps X
    hPerOps     := rfl
    isProdT     := Thunk.mk fun () => VM.isRawProd X
    hIsProd     := rfl
    isCompEqOpT := Thunk.mk fun () => VM.isRawCompEqOp X
    hIsCompEqOp := rfl
    natShapeT   := Thunk.mk fun () => VM.natObShape X
    hNatShape   := rfl }

def Mor.ofRaw {X Y : Ob} (f : RawMor) (hWf : WfMor f X.raw Y.raw) : X ⟶ Y :=
  { rawT   := Thunk.pure f
    wf     := hWf
    shapeT := Thunk.mk fun () => VM.morShape f
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileRawMor true f
    hExprT := compileRawMor_stripThunks f true
    exprF  := Thunk.mk fun () => VM.compileRawMor false f
    hExprF := compileRawMor_stripThunks f false }

def Proof.ofRaw {X Y : Ob} {f g : X ⟶ Y} (p : RawProof)
    (hWf : WfProof p X.raw Y.raw f.raw g.raw) : f ≅ g :=
  { rawT   := Thunk.pure p
    wf     := hWf
    extEqT := Thunk.mk fun () => VM.isExtEq p
    hExtEq := rfl
    exprT  := Thunk.mk fun () => VM.compileRawProof true p
    hExprT := compileRawProof_stripThunks p true
    exprF  := Thunk.mk fun () => VM.compileRawProof false p
    hExprF := compileRawProof_stripThunks p false }

def Mor.ofPureRawTyped {X Y : Ob} (f : RawMor) (hWf : WfMor f X.raw Y.raw)
    (hPure : f.isPure = true) : { f' : X ⟶ Y // f'.raw = f ∧ f'.isPure = true } :=
  ⟨Mor.ofRaw f hWf, rfl, hPure⟩

def Proof.ofPureRawTyped {X Y : Ob} {f g : X ⟶ Y} (p : RawProof)
    (hWf : WfProof p X.raw Y.raw f.raw g.raw) (hPure : p.isPure = true) :
    { p' : f ≅ g // p'.raw = p ∧ p'.isPure = true } :=
  ⟨Proof.ofRaw p hWf, rfl, hPure⟩

-- ============================================================
-- Syntactic Hom Quotient & Bijection Structure (Zero Axioms)
-- ============================================================

def PureOb : Type :=
  { X : Ob // X.isPure = true }

def PureMor (X Y : Ob) : Type :=
  { f : X ⟶ Y // f.isPure = true }

def PureEq {X Y : Ob} (f g : X ⟶ Y) : Prop :=
  ∃ p : f ≅ g, p.isPure = true

theorem pureEq_refl {X Y : Ob} (f : X ⟶ Y) (hf : f.isPure = true) : PureEq f f :=
  let ⟨hX, hY⟩ := wfMor_endpoints_isPure f.wf hf
  ⟨Proof.refl f, by
    change (RawProof.refl X.raw Y.raw f.raw).isPure = true
    exact bool_and_intro (bool_and_intro hX hY) hf⟩

theorem pureEq_symm {X Y : Ob} {f g : X ⟶ Y} (h : PureEq f g) : PureEq g f :=
  let ⟨p, hp⟩ := h
  let ⟨hX, hY, hf, hg⟩ := wfProof_endpoints_isPure p.wf hp
  ⟨Proof.sym p, by
    change (RawProof.sym X.raw Y.raw f.raw g.raw p.raw).isPure = true
    exact bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hf) hg) hp⟩

theorem pureEq_trans {X Y : Ob} {f g h : X ⟶ Y} (h1 : PureEq f g) (h2 : PureEq g h) : PureEq f h :=
  let ⟨p, hp⟩ := h1
  let ⟨q, hq⟩ := h2
  let ⟨hX, hY, hf, hg⟩ := wfProof_endpoints_isPure p.wf hp
  let ⟨_, _, _, hh⟩ := wfProof_endpoints_isPure q.wf hq
  ⟨p ⟫ q, by
    change (RawProof.trans X.raw Y.raw f.raw g.raw h.raw p.raw q.raw).isPure = true
    exact bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro (bool_and_intro hX hY) hf) hg) hh) hp) hq⟩

instance pureMorSetoid (X Y : Ob) : Setoid (PureMor X Y) where
  r a b := PureEq a.1 b.1
  iseqv :=
    { refl := fun a => pureEq_refl a.1 a.2
      symm := fun h => pureEq_symm h
      trans := fun h1 h2 => pureEq_trans h1 h2 }

def PureHom (X Y : Ob) : Type :=
  Quotient (pureMorSetoid X Y)

structure Equiv (α : Type _) (β : Type _) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

end ZeroAxiomCore

end Protop.Canonicity
