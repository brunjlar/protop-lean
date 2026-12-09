import Protop.Combinators

set_option relaxedAutoImplicit false

namespace Protop

def addCurried : Ob.nat ⟶ (Ob.nat ^ₜ Ob.nat) :=
  Mor.natRec (Mor.curry Mor.snd) (Mor.curry (Mor.suc ∘ Mor.eval))

def add : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  Mor.uncurry addCurried

def mulCurried : Ob.nat ⟶ (Ob.nat ^ₜ Ob.nat) :=
  Mor.natRec
    (Mor.curry (Mor.zero ∘ Mor.fst))
    (Mor.curry (add ∘ Mor.pair Mor.eval Mor.snd))

def mul : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  Mor.uncurry mulCurried

def stepPred : (Ob.nat ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) :=
  Mor.pair Mor.snd (Mor.suc ∘ Mor.snd)

def predPair : Ob.nat ⟶ (Ob.nat ×ₜ Ob.nat) :=
  Mor.natRec (Mor.pair Mor.zero Mor.zero) stepPred

def predRaw : Ob.nat ⟶ Ob.nat :=
  Mor.fst ∘ predPair

def monusRevCurried : Ob.nat ⟶ (Ob.nat ^ₜ Ob.nat) :=
  Mor.natRec (Mor.curry Mor.snd) (Mor.curry (predRaw ∘ Mor.eval))

def monusRev : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  Mor.uncurry monusRevCurried

def monus : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  monusRev ∘ Mor.pair Mor.snd Mor.fst

def condNatCurried : Ob.nat ⟶ (Ob.nat ^ₜ (Ob.nat ×ₜ Ob.nat)) :=
  Mor.natRec (Mor.curry (Mor.fst ∘ Mor.snd)) (Mor.curry (Mor.snd ∘ Mor.snd))

def condNat : (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ Ob.nat :=
  Mor.uncurry condNatCurried

def eqBoolNat : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  condNat ∘ Mor.pair
    (add ∘ Mor.pair monus (monus ∘ Mor.pair Mor.snd Mor.fst))
    (Mor.pair (Mor.numeral 1) Mor.zero ∘ Mor.bang (Ob.nat ×ₜ Ob.nat))

def divModSuccCurried : Ob.nat ⟶ ((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat) :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let zCurry : Ob.top ⟶ (pairNat ^ₜ Ob.nat) :=
    Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  let Γ := (pairNat ^ₜ Ob.nat) ×ₜ Ob.nat
  let q : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.eval
  let r : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.eval
  let d' : Γ ⟶ Ob.nat := Mor.snd
  let atWrap : Γ ⟶ Ob.nat := monus ∘ Mor.pair d' r
  let nextQ : Γ ⟶ Ob.nat := condNat ∘ Mor.pair atWrap (Mor.pair (Mor.suc ∘ q) q)
  let nextR : Γ ⟶ Ob.nat :=
    condNat ∘ Mor.pair atWrap (Mor.pair (Mor.zero ∘ Mor.bang Γ) (Mor.suc ∘ r))
  let sCurry : (pairNat ^ₜ Ob.nat) ⟶ (pairNat ^ₜ Ob.nat) :=
    Mor.curry (Mor.pair nextQ nextR)
  Mor.natRec zCurry sCurry

def divModSucc : (Ob.nat ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) :=
  Mor.uncurry divModSuccCurried

def natDiv : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  let dm := divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)
  condNat ∘ Mor.pair Mor.snd (Mor.pair (Mor.zero ∘ Mor.bang (Ob.nat ×ₜ Ob.nat)) (Mor.fst ∘ dm))

def natMod : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat :=
  let dm := divModSucc ∘ Mor.pair Mor.fst (predRaw ∘ Mor.snd)
  condNat ∘ Mor.pair Mor.snd (Mor.pair Mor.fst (Mor.snd ∘ dm))

def stepSqrt : (Ob.nat ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) :=
  let k1 := Mor.suc ∘ Mor.fst
  let r1 := Mor.suc ∘ Mor.snd
  let tooBig := monus ∘ Mor.pair (mul ∘ Mor.pair r1 r1) k1
  let nextR := condNat ∘ Mor.pair tooBig (Mor.pair r1 Mor.snd)
  Mor.pair k1 nextR

def sqrtPair : Ob.nat ⟶ (Ob.nat ×ₜ Ob.nat) :=
  Mor.natRec (Mor.pair Mor.zero Mor.zero) stepSqrt

def isqrt : Ob.nat ⟶ Ob.nat :=
  Mor.snd ∘ sqrtPair

def pow2 : Ob.nat ⟶ Ob.nat :=
  Mor.natRec (Mor.numeral 1) (add ∘ Mor.pair Mor.id Mor.id)

def expBoundStep : (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)) :=
  let Γ := Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)
  let k : Γ ⟶ Ob.nat := Mor.fst
  let i : Γ ⟶ Ob.nat := Mor.fst ∘ Mor.snd
  let p : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.snd
  let c : Γ ⟶ Ob.nat := monus ∘ Mor.pair (Mor.suc ∘ (Mor.suc ∘ i)) p
  let nextK : Γ ⟶ Ob.nat := condNat ∘ Mor.pair c (Mor.pair k (Mor.suc ∘ k))
  let nextP : Γ ⟶ Ob.nat := condNat ∘ Mor.pair c (Mor.pair p (add ∘ Mor.pair p p))
  Mor.pair nextK (Mor.pair (Mor.suc ∘ i) nextP)

def expBoundTrip : Ob.nat ⟶ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)) :=
  Mor.natRec (Mor.pair Mor.zero (Mor.pair Mor.zero (Mor.numeral 1))) expBoundStep

def expBoundLin : Ob.nat ⟶ Ob.nat :=
  Mor.fst ∘ expBoundTrip

theorem addCurried_isPure : addCurried.isPure = true :=
  Mor.natRec_isPure
    (Mor.curry_isPure (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure))
    (Mor.curry_isPure
      (Mor.comp_isPure Mor.suc_isPure (Mor.eval_isPure Ob.nat_isPure Ob.nat_isPure)))

theorem add_isPure : add.isPure = true :=
  Mor.uncurry_isPure addCurried_isPure

theorem mulCurried_isPure : mulCurried.isPure = true :=
  Mor.natRec_isPure
    (Mor.curry_isPure (Mor.comp_isPure Mor.zero_isPure (Mor.fst_isPure Ob.top_isPure Ob.nat_isPure)))
    (Mor.curry_isPure
      (Mor.comp_isPure add_isPure
        (Mor.pair_isPure (Mor.eval_isPure Ob.nat_isPure Ob.nat_isPure)
          (Mor.snd_isPure (Ob.exp_isPure Ob.nat_isPure Ob.nat_isPure) Ob.nat_isPure))))

theorem mul_isPure : mul.isPure = true :=
  Mor.uncurry_isPure mulCurried_isPure

theorem stepPred_isPure : stepPred.isPure = true :=
  Mor.pair_isPure
    (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure)
    (Mor.comp_isPure Mor.suc_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure))

theorem predPair_isPure : predPair.isPure = true :=
  Mor.natRec_isPure (Mor.pair_isPure Mor.zero_isPure Mor.zero_isPure) stepPred_isPure

theorem predRaw_isPure : predRaw.isPure = true :=
  Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure) predPair_isPure

theorem monusRevCurried_isPure : monusRevCurried.isPure = true :=
  Mor.natRec_isPure
    (Mor.curry_isPure (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure))
    (Mor.curry_isPure
      (Mor.comp_isPure predRaw_isPure (Mor.eval_isPure Ob.nat_isPure Ob.nat_isPure)))

theorem monusRev_isPure : monusRev.isPure = true :=
  Mor.uncurry_isPure monusRevCurried_isPure

theorem monus_isPure : monus.isPure = true :=
  Mor.comp_isPure monusRev_isPure
    (Mor.pair_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure) (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure))

theorem condNatCurried_isPure : condNatCurried.isPure = true :=
  let pairNat := Ob.nat ×ₜ Ob.nat
  let hPairNat : pairNat.isPure = true := Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure
  Mor.natRec_isPure
    (Mor.curry_isPure
      (Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure) (Mor.snd_isPure Ob.top_isPure hPairNat)))
    (Mor.curry_isPure
      (Mor.comp_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure)
        (Mor.snd_isPure (Ob.exp_isPure Ob.nat_isPure hPairNat) hPairNat)))

theorem condNat_isPure : condNat.isPure = true :=
  Mor.uncurry_isPure condNatCurried_isPure

theorem eqBoolNat_isPure : eqBoolNat.isPure = true :=
  let nn := Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure
  let swapMonus := Mor.comp_isPure monus_isPure
    (Mor.pair_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure) (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure))
  Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure
      (Mor.comp_isPure add_isPure (Mor.pair_isPure monus_isPure swapMonus))
      (Mor.comp_isPure (Mor.pair_isPure (Mor.numeral_isPure 1) Mor.zero_isPure) (Mor.bang_isPure nn)))

theorem divModSuccCurried_isPure : divModSuccCurried.isPure = true :=
  let hPairNat := Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure
  let hExp := Ob.exp_isPure hPairNat Ob.nat_isPure
  let hΓ := Ob.prod_isPure hExp Ob.nat_isPure
  let hEval := Mor.eval_isPure Ob.nat_isPure hPairNat
  let hq := Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure) hEval
  let hr := Mor.comp_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure) hEval
  let hd' := Mor.snd_isPure hExp Ob.nat_isPure
  let hatWrap := Mor.comp_isPure monus_isPure (Mor.pair_isPure hd' hr)
  let hnextQ := Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure hatWrap (Mor.pair_isPure (Mor.comp_isPure Mor.suc_isPure hq) hq))
  let hnextR := Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure hatWrap (Mor.pair_isPure (Mor.comp_isPure Mor.zero_isPure (Mor.bang_isPure hΓ))
      (Mor.comp_isPure Mor.suc_isPure hr)))
  Mor.natRec_isPure
    (Mor.curry_isPure
      (Mor.comp_isPure (Mor.pair_isPure Mor.zero_isPure Mor.zero_isPure)
        (Mor.bang_isPure (Ob.prod_isPure Ob.top_isPure Ob.nat_isPure))))
    (Mor.curry_isPure (Mor.pair_isPure hnextQ hnextR))

theorem divModSucc_isPure : divModSucc.isPure = true :=
  Mor.uncurry_isPure divModSuccCurried_isPure

theorem natDiv_isPure : natDiv.isPure = true :=
  let hnn := Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure
  let hfst := Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure
  let hsnd := Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure
  let hdm := Mor.comp_isPure divModSucc_isPure
    (Mor.pair_isPure hfst (Mor.comp_isPure predRaw_isPure hsnd))
  Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure hsnd
      (Mor.pair_isPure (Mor.comp_isPure Mor.zero_isPure (Mor.bang_isPure hnn))
        (Mor.comp_isPure hfst hdm)))

theorem natMod_isPure : natMod.isPure = true :=
  let hfst := Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure
  let hsnd := Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure
  let hdm := Mor.comp_isPure divModSucc_isPure
    (Mor.pair_isPure hfst (Mor.comp_isPure predRaw_isPure hsnd))
  Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure hsnd (Mor.pair_isPure hfst (Mor.comp_isPure hsnd hdm)))

theorem stepSqrt_isPure : stepSqrt.isPure = true :=
  let hfst := Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure
  let hsnd := Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure
  let hk1 := Mor.comp_isPure Mor.suc_isPure hfst
  let hr1 := Mor.comp_isPure Mor.suc_isPure hsnd
  let htooBig := Mor.comp_isPure monus_isPure
    (Mor.pair_isPure (Mor.comp_isPure mul_isPure (Mor.pair_isPure hr1 hr1)) hk1)
  let hnextR := Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure htooBig (Mor.pair_isPure hr1 hsnd))
  Mor.pair_isPure hk1 hnextR

theorem sqrtPair_isPure : sqrtPair.isPure = true :=
  Mor.natRec_isPure (Mor.pair_isPure Mor.zero_isPure Mor.zero_isPure) stepSqrt_isPure

theorem isqrt_isPure : isqrt.isPure = true :=
  Mor.comp_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure) sqrtPair_isPure

theorem pow2_isPure : pow2.isPure = true :=
  Mor.natRec_isPure (Mor.numeral_isPure 1)
    (Mor.comp_isPure add_isPure (Mor.pair_isPure (Mor.id_isPure Ob.nat_isPure) (Mor.id_isPure Ob.nat_isPure)))

theorem expBoundStep_isPure : expBoundStep.isPure = true :=
  let hn := Ob.nat_isPure
  let hnn := Ob.prod_isPure hn hn
  let hk := Mor.fst_isPure hn hnn
  let hs := Mor.snd_isPure hn hnn
  let hi := Mor.comp_isPure (Mor.fst_isPure hn hn) hs
  let hp := Mor.comp_isPure (Mor.snd_isPure hn hn) hs
  let hsucI := Mor.comp_isPure Mor.suc_isPure (Mor.comp_isPure Mor.suc_isPure hi)
  let hc := Mor.comp_isPure monus_isPure (Mor.pair_isPure hsucI hp)
  let hnextK := Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure hc (Mor.pair_isPure hk (Mor.comp_isPure Mor.suc_isPure hk)))
  let hnextP := Mor.comp_isPure condNat_isPure
    (Mor.pair_isPure hc (Mor.pair_isPure hp (Mor.comp_isPure add_isPure (Mor.pair_isPure hp hp))))
  Mor.pair_isPure hnextK (Mor.pair_isPure (Mor.comp_isPure Mor.suc_isPure hi) hnextP)

theorem expBoundTrip_isPure : expBoundTrip.isPure = true :=
  Mor.natRec_isPure
    (Mor.pair_isPure Mor.zero_isPure (Mor.pair_isPure Mor.zero_isPure (Mor.numeral_isPure 1)))
    expBoundStep_isPure

theorem expBoundLin_isPure : expBoundLin.isPure = true :=
  Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure (Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure))
    expBoundTrip_isPure

theorem add_raw_eq : add.raw = VM.addRaw := rfl
theorem mul_raw_eq : mul.raw = VM.mulRaw := rfl
theorem predRaw_raw_eq : predRaw.raw = VM.predRawRaw := rfl
theorem monus_raw_eq : monus.raw = VM.monusRaw := rfl
theorem condNat_raw_eq : condNat.raw = VM.condNatRaw := rfl
theorem eqBoolNat_raw_eq : eqBoolNat.raw = VM.eqBoolNatRaw := rfl
theorem natDiv_raw_eq : natDiv.raw = VM.natDivRaw := rfl
theorem natMod_raw_eq : natMod.raw = VM.natModRaw := rfl
theorem isqrt_raw_eq : isqrt.raw = VM.isqrtRaw := rfl
theorem expBoundLin_raw_eq : expBoundLin.raw = VM.expBoundLinRaw := rfl

end Protop
