import Protop.Syntax
import Protop.Combinators
import Protop.NatArith
import Protop.VM.CEK
import Protop.VM.CompileCore

set_option relaxedAutoImplicit false

namespace Protop.VM

def compileMor {X Y : Ob} (f : X ⟶ Y) : Expr := f.exprF.get

def compileProof {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) : Expr := p.exprF.get

theorem compileMor_eq {X Y : Ob} (f : X ⟶ Y) :
    (compileMor f).stripThunks = compileRawMor false f.raw := f.hExprF

theorem compileProof_eq {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) :
    (compileProof p).stripThunks = compileRawProof false p.raw := p.hExprF

def evalNatWithSteps (fuel : Nat) (pt : Ob.top ⟶ Ob.nat) : Except EvalError (Nat × Nat) :=
  match runFuel fuel (.app (compileMor pt) .unit) with
  | .ok (.nat n, steps) => .ok (n, steps)
  | .ok (.unit, _) => .error (.typeError "expected nat result, got ()")
  | .ok (.pair _ _, _) => .error (.typeError "expected nat result, got pair")
  | .ok (.clos _ _, _) => .error (.typeError "expected nat result, got <closure>")
  | .error e => .error e

def evalNat (fuel : Nat) (pt : Ob.top ⟶ Ob.nat) : Except EvalError Nat :=
  match evalNatWithSteps fuel pt with
  | .ok (n, _) => .ok n
  | .error e => .error e

-- ============================================================
-- Closedness of all compiled morphisms and proofs (zero axioms)
-- ============================================================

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

private theorem nat_lt_decide_mono {i k m : Nat}
    (hik : decide (i < k) = true) (hkm : k ≤ m) : decide (i < m) = true :=
  decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hik) hkm)

private theorem le_succ_of_le_self {k m : Nat} (hkm : k ≤ m) : k + 1 ≤ m + 1 :=
  Nat.succ_le_succ hkm

def Expr.isClosedAt_mono : (e : Expr) → {k m : Nat} →
    e.isClosedAt k = true → k ≤ m → e.isClosedAt m = true
  | .var _, _, _, h, hkm => nat_lt_decide_mono h hkm
  | .lam body, _, _, h, hkm => Expr.isClosedAt_mono body h (le_succ_of_le_self hkm)
  | .clam _, _, _, h, _ => h
  | .app f x, _, _, h, hkm =>
    bool_and_intro
      (Expr.isClosedAt_mono f (bool_and_left h) hkm)
      (Expr.isClosedAt_mono x (bool_and_right h) hkm)
  | .letE rhs body, _, _, h, hkm =>
    bool_and_intro
      (Expr.isClosedAt_mono rhs (bool_and_left h) hkm)
      (Expr.isClosedAt_mono body (bool_and_right h) (le_succ_of_le_self hkm))
  | .unit, _, _, h, _ => h
  | .pair a b, _, _, h, hkm =>
    bool_and_intro
      (Expr.isClosedAt_mono a (bool_and_left h) hkm)
      (Expr.isClosedAt_mono b (bool_and_right h) hkm)
  | .fst p, _, _, h, hkm => Expr.isClosedAt_mono p h hkm
  | .snd p, _, _, h, hkm => Expr.isClosedAt_mono p h hkm
  | .natLit _, _, _, h, _ => h
  | .succ e, _, _, h, hkm => Expr.isClosedAt_mono e h hkm
  | .natRec z s n, _, _, h, hkm =>
    bool_and_intro
      (bool_and_intro
        (Expr.isClosedAt_mono z (bool_and_left (bool_and_left h)) hkm)
        (Expr.isClosedAt_mono s (bool_and_right (bool_and_left h)) hkm))
      (Expr.isClosedAt_mono n (bool_and_right h) hkm)
  | .natBin _ a b, _, _, h, hkm =>
    bool_and_intro
      (Expr.isClosedAt_mono a (bool_and_left h) hkm)
      (Expr.isClosedAt_mono b (bool_and_right h) hkm)
  | .natSqrt e, _, _, h, hkm => Expr.isClosedAt_mono e h hkm
  | .natBitLen e, _, _, h, hkm => Expr.isClosedAt_mono e h hkm
  | .natIfZero c a b, _, _, h, hkm =>
    bool_and_intro
      (bool_and_intro
        (Expr.isClosedAt_mono c (bool_and_left (bool_and_left h)) hkm)
        (Expr.isClosedAt_mono a (bool_and_right (bool_and_left h)) hkm))
      (Expr.isClosedAt_mono b (bool_and_right h) hkm)
  | .thunk ⟨f⟩, _, _, h, hkm => Expr.isClosedAt_mono (f ()) h hkm

theorem Expr.isClosedAt_of_isClosed {e : Expr} (h : e.isClosed = true) (k : Nat) :
    e.isClosedAt k = true :=
  Expr.isClosedAt_mono e h (Nat.zero_le k)

private theorem isClosedAt_app {f x : Expr} {k : Nat}
    (hf : f.isClosedAt k = true) (hx : x.isClosedAt k = true) :
    (Expr.app f x).isClosedAt k = true :=
  bool_and_intro hf hx

private theorem isClosedAt_pair {a b : Expr} {k : Nat}
    (ha : a.isClosedAt k = true) (hb : b.isClosedAt k = true) :
    (Expr.pair a b).isClosedAt k = true :=
  bool_and_intro ha hb

private theorem isClosedAt_letE {rhs body : Expr} {k : Nat}
    (hr : rhs.isClosedAt k = true) (hb : body.isClosedAt (k + 1) = true) :
    (Expr.letE rhs body).isClosedAt k = true :=
  bool_and_intro hr hb

private theorem isClosedAt_lam {body : Expr} {k : Nat}
    (hb : body.isClosedAt (k + 1) = true) :
    (Expr.lam body).isClosedAt k = true :=
  hb

private theorem isClosed_clam {body : Expr} (hb : body.isClosedAt 1 = true) :
    (Expr.clam body).isClosed = true :=
  hb

private theorem isClosedAt_fst {p : Expr} {k : Nat} (hp : p.isClosedAt k = true) :
    (Expr.fst p).isClosedAt k = true :=
  hp

private theorem isClosedAt_snd {p : Expr} {k : Nat} (hp : p.isClosedAt k = true) :
    (Expr.snd p).isClosedAt k = true :=
  hp

private theorem isClosedAt_natRec {z s n : Expr} {k : Nat}
    (hz : z.isClosedAt k = true) (hs : s.isClosedAt k = true) (hn : n.isClosedAt k = true) :
    (Expr.natRec z s n).isClosedAt k = true :=
  bool_and_intro (bool_and_intro hz hs) hn

private theorem isClosedAt_tuple3 {a b c : Expr} {k : Nat}
    (ha : a.isClosedAt k = true) (hb : b.isClosedAt k = true) (hc : c.isClosedAt k = true) :
    (Expr.tuple3 a b c).isClosedAt k = true :=
  isClosedAt_pair ha (isClosedAt_pair hb hc)

private theorem isClosedAt_tuple4 {a b c d : Expr} {k : Nat}
    (ha : a.isClosedAt k = true) (hb : b.isClosedAt k = true)
    (hc : c.isClosedAt k = true) (hd : d.isClosedAt k = true) :
    (Expr.tuple4 a b c d).isClosedAt k = true :=
  isClosedAt_pair ha (isClosedAt_pair hb (isClosedAt_pair hc hd))

private theorem isClosedAt_app2 {f a b : Expr} {k : Nat}
    (hf : f.isClosedAt k = true) (ha : a.isClosedAt k = true) (hb : b.isClosedAt k = true) :
    (Expr.app2 f a b).isClosedAt k = true :=
  isClosedAt_app (isClosedAt_app hf ha) hb

private theorem isClosedAt_app3 {f a b c : Expr} {k : Nat}
    (hf : f.isClosedAt k = true) (ha : a.isClosedAt k = true)
    (hb : b.isClosedAt k = true) (hc : c.isClosedAt k = true) :
    (Expr.app (.app (.app f a) b) c).isClosedAt k = true :=
  isClosedAt_app (isClosedAt_app2 hf ha hb) hc

private theorem acNatEvalExpr_isClosed (E : RawOb) : (acNatEvalExpr E).isClosed = true := by
  cases E <;> rfl

private theorem ite_some_isClosed {c : Bool} {a : Expr} {rest : Option Expr} {e : Expr}
    (ha : a.isClosed = true) (hr : rest = some e → e.isClosed = true)
    (h : (if c = true then some a else rest) = some e) : e.isClosed = true := by
  cases c with
  | false => change rest = some e at h; exact hr h
  | true => change some a = some e at h; cases h; exact ha

private theorem accelerateNatComp?_isClosed (X Y : RawOb) (f g : RawMor) (e : Expr)
    (h : accelerateNatComp? X Y f g = some e) : e.isClosed = true := by
  dsimp only [accelerateNatComp?] at h
  exact ite_some_isClosed rfl (fun h =>
    ite_some_isClosed rfl (fun h =>
      ite_some_isClosed rfl (fun h =>
        ite_some_isClosed rfl (fun h =>
          ite_some_isClosed rfl (fun h =>
            ite_some_isClosed rfl (fun h =>
              ite_some_isClosed rfl (fun h =>
                ite_some_isClosed rfl (fun h =>
                  ite_some_isClosed rfl (fun h =>
                    ite_some_isClosed rfl (fun h => by
                      cases hc : (rawObEq X .top && rawObEq Y .nat && rawMorEq f .suc)
                      · rw [hc] at h; change none = some e at h; cases h
                      · rw [hc] at h
                        change (match matchRawNumeral g with
                          | some n => some (.clam (.natLit (n + 1)))
                          | none => none) = some e at h
                        cases hm : matchRawNumeral g with
                        | some _ => rw [hm] at h; cases h; rfl
                        | none => rw [hm] at h; cases h) h) h) h) h) h) h) h) h) h) h

theorem perOps_dom_isClosed : (X : RawOb) → (perOps X).dom.isClosed = true
  | .top => rfl
  | .nat => rfl
  | .omega => rfl
  | .fib X Y _ _ _ =>
    isClosed_clam (isClosedAt_tuple4
      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl)
      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed Y) _) rfl)
      rfl rfl)
  | .exp _ _ => rfl

theorem perOps_cod_isClosed : (X : RawOb) → (perOps X).cod.isClosed = true
  | .top => rfl
  | .nat => rfl
  | .omega => rfl
  | .fib X Y _ _ _ =>
    isClosed_clam (isClosedAt_tuple4
      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed X) _) rfl)
      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed Y) _) rfl)
      rfl rfl)
  | .exp _ _ => rfl

theorem perOps_sym_isClosed : (X : RawOb) → (perOps X).sym.isClosed = true
  | .top => rfl
  | .nat => rfl
  | .omega => rfl
  | .fib X Y _ _ _ =>
    isClosed_clam (isClosedAt_tuple4
      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed X) _) rfl)
      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed Y) _) rfl)
      rfl rfl)
  | .exp Y X =>
    isClosed_clam (isClosedAt_tuple3 rfl rfl
      (isClosedAt_lam
        (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed Y) _)
          (isClosedAt_app rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed X) _) rfl)))))

theorem perOps_trans_isClosed : (X : RawOb) → (perOps X).trans.isClosed = true
  | .top => rfl
  | .nat => rfl
  | .omega => rfl
  | .fib X Y _ _ _ =>
    isClosed_clam (isClosedAt_lam (isClosedAt_tuple4
      (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed X) _) rfl rfl)
      (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl rfl)
      rfl rfl))
  | .exp Y X =>
    isClosed_clam (isClosedAt_lam (isClosedAt_tuple3 rfl rfl
      (isClosedAt_lam
        (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _)
          (isClosedAt_app rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl))
          rfl))))

theorem perOps_lazyEq_isClosed : (X : RawOb) → (perOps X).lazyEq.isClosed = true
  | .top => rfl
  | .nat => rfl
  | .omega => rfl
  | .fib X Y _ _ _ =>
    isClosed_clam (isClosedAt_lam (isClosedAt_lam (isClosedAt_tuple4
      (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed X) _) rfl rfl (isClosedAt_lam rfl))
      (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed Y) _) rfl rfl (isClosedAt_lam rfl))
      rfl rfl)))
  | .exp _ _ => rfl

theorem perOps_isClosed (X : RawOb) :
    (perOps X).sym.isClosed = true ∧
    (perOps X).trans.isClosed = true ∧
    (perOps X).dom.isClosed = true ∧
    (perOps X).cod.isClosed = true ∧
    (perOps X).lazyEq.isClosed = true :=
  ⟨perOps_sym_isClosed X, perOps_trans_isClosed X, perOps_dom_isClosed X, perOps_cod_isClosed X,
    perOps_lazyEq_isClosed X⟩

theorem wrapFibWitness_isClosed (S : RawOb) {cp : Expr} (hcp : cp.isClosed = true) :
    (wrapFibWitness S cp).isClosed = true := by
  cases S with
  | omega =>
    exact isClosed_clam (isClosedAt_pair
      (isClosedAt_lam (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hcp _) rfl)) rfl))
      (isClosedAt_lam (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed hcp _) rfl)) rfl)))
  | top => rfl
  | fib _ _ _ _ _ => exact hcp
  | exp _ _ => exact hcp
  | nat => exact hcp

theorem compExpr_isClosed (f g : RawMor) {cf cg : Expr}
    (hf : cf.isClosed = true) (hg : cg.isClosed = true) :
    (compExpr f g cf cg).isClosed = true := by
  dsimp [compExpr]
  cases isRawId f
  · cases isRawId g
    · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _) (isClosedAt_app (Expr.isClosedAt_of_isClosed hg _) rfl))
    · exact hf
  · exact hg

theorem compExprL_isClosed (f : RawMor) {cf cg : Expr}
    (hf : cf.isClosed = true) (hg : cg.isClosed = true) :
    (compExprL f cf cg).isClosed = true := by
  dsimp [compExprL]
  cases isRawId f
  · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _) (isClosedAt_app (Expr.isClosedAt_of_isClosed hg _) rfl))
  · exact hg

theorem compExprR_isClosed (g : RawMor) {cf cg : Expr}
    (hf : cf.isClosed = true) (hg : cg.isClosed = true) :
    (compExprR g cf cg).isClosed = true := by
  dsimp [compExprR]
  cases isRawId g
  · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _) (isClosedAt_app (Expr.isClosedAt_of_isClosed hg _) rfl))
  · exact hf

theorem compileDiagEqProj_isClosed (diag : Bool) (Y : RawOb) :
    (compileDiagEqProj diag Y).isClosed = true := by
  cases Y with
  | top => rfl
  | nat => rfl
  | omega | fib _ _ _ _ _ | exp _ _ =>
    cases diag
    · exact isClosed_clam (isClosedAt_letE rfl
        (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed _) _) rfl)
          (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _) rfl rfl)))
    · exact isClosed_clam (isClosedAt_letE rfl
        (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed _) _) rfl)
          rfl))

mutual
  theorem compileRawMor_isClosed (diag : Bool) : (f : RawMor) → (compileRawMor diag f).isClosed = true
    | .id X => by
      dsimp [compileRawMor]
      cases X <;> first | rfl | (cases diag <;> rfl)
    | .comp X Y Z f g => by
      dsimp [compileRawMor]
      cases Z with
      | top => rfl
      | omega =>
        cases (diag || isDiscrete X)
        · exact compExpr_isClosed f g (compileRawMor_isClosed _ f) (compileRawMor_isClosed _ g)
        · rfl
      | fib _ _ _ _ _ | exp _ _ =>
        exact compExpr_isClosed f g (compileRawMor_isClosed _ f) (compileRawMor_isClosed _ g)
      | nat =>
        cases hAcc : accelerateNatComp? X Y f g with
        | some fast => exact accelerateNatComp?_isClosed X Y f g fast hAcc
        | none =>
          cases (diag || isDiscrete X)
          · exact isClosed_clam (isClosedAt_app
              (Expr.isClosedAt_of_isClosed (compExpr_isClosed f g (compileRawMor_isClosed true f) (compileRawMor_isClosed true g)) _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl))
          · exact compExpr_isClosed f g (compileRawMor_isClosed true f) (compileRawMor_isClosed true g)
    | .bang _ => rfl
    | .pi1 X _ _ _ _ => by
      dsimp [compileRawMor]
      cases X with
      | top => rfl
      | omega => cases diag <;> rfl
      | fib _ _ _ _ _ | exp _ _ | nat => rfl
    | .pi2 _ Y _ _ _ => by
      dsimp [compileRawMor]
      cases Y with
      | top => rfl
      | omega => cases diag <;> rfl
      | fib _ _ _ _ _ | exp _ _ | nat => rfl
    | .fib _ _ S Z _ _ u v p => by
      dsimp [compileRawMor]
      cases S with
      | top =>
        exact isClosed_clam (isClosedAt_tuple4
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed _ u) _) rfl)
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed _ v) _) rfl)
          rfl rfl)
      | nat | omega | fib _ _ _ _ _ | exp _ _ =>
        cases Z with
        | top =>
          exact isClosed_clam (isClosedAt_letE
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (wrapFibWitness_isClosed _ (compileRawProof_isClosed true p)) _) rfl)
            (isClosedAt_tuple4
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true u) _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true v) _) rfl)
              rfl rfl))
        | nat =>
          exact isClosed_clam (isClosedAt_letE
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (wrapFibWitness_isClosed _ (compileRawProof_isClosed true p)) _) rfl)
            (isClosedAt_tuple4
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true u) _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true v) _) rfl)
              rfl rfl))
        | omega | fib _ _ _ _ _ | exp _ _ =>
          cases (diag || isDiscrete _)
          · exact isClosed_clam (isClosedAt_letE
              (Expr.isClosedAt_of_isClosed (wrapFibWitness_isClosed _ (compileRawProof_isClosed true p)) _)
              (isClosedAt_tuple4
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed false u) _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed false v) _) rfl)
                (isClosedAt_app rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed _) _) rfl))
                (isClosedAt_app rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed _) _) rfl))))
          · exact isClosed_clam (isClosedAt_letE
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (wrapFibWitness_isClosed _ (compileRawProof_isClosed true p)) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed _) _) rfl))
              (isClosedAt_tuple4
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true u) _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true v) _) rfl)
                rfl rfl))
    | .eval _ Y => by
      dsimp [compileRawMor]
      cases Y with
      | top => rfl
      | omega => cases diag <;> rfl
      | fib _ _ _ _ _ | exp _ _ | nat => rfl
    | .curry X _ Z f => by
      have hfS := compileRawMor_isClosed (isDiscrete X) f
      have hmk : (Expr.clam (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit)))).isClosed = true :=
        isClosed_clam (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed hfS _) (isClosedAt_tuple4 rfl rfl rfl rfl)))
      have hfF := compileRawMor_isClosed false f
      have hmkOff : (Expr.clam (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit)))).isClosed = true :=
        isClosed_clam (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed hfF _) (isClosedAt_tuple4 rfl rfl rfl rfl)))
      dsimp [compileRawMor]
      cases Z with
      | top =>
        exact isClosed_clam (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _) rfl) (isClosedAt_tuple3 rfl rfl rfl))
      | nat =>
        exact isClosed_clam (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _) rfl) (isClosedAt_tuple3 rfl rfl rfl))
      | omega | fib _ _ _ _ _ | exp _ _ =>
        cases diag
        · exact isClosed_clam (isClosedAt_letE (Expr.isClosedAt_of_isClosed hmk _)
            (isClosedAt_tuple3
              (isClosedAt_app rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed _) _) rfl))
              (isClosedAt_app rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed _) _) rfl))
              (isClosedAt_app (Expr.isClosedAt_of_isClosed hmkOff _) rfl)))
        · exact isClosed_clam (isClosedAt_letE
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed _) _) rfl))
            (isClosedAt_tuple3 rfl rfl rfl))
    | .zero => rfl
    | .suc => rfl
    | .natRec X z s => by
      dsimp [compileRawMor]
      cases X with
      | top => rfl
      | omega => rfl
      | nat | fib _ _ _ _ _ | exp _ _ =>
        exact isClosed_clam (isClosedAt_natRec
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true z) _) rfl)
          (isClosedAt_lam (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true s) _) rfl)))
          rfl)
    | .true => rfl
    | .chi _ Y _ _ => by
      dsimp [compileRawMor]
      cases (diag || isDiscrete Y)
      · exact isClosed_clam (isClosedAt_pair
          (isClosedAt_lam (isClosedAt_pair rfl
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl rfl)))
          (isClosedAt_lam (isClosedAt_pair rfl
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed Y) _) rfl)))))
      · rfl
    | .omega X Y _ mono => by
      have hm := compileRawProof_isClosed true mono
      have hfull : (Expr.clam
          (.letE (.app (.snd (.thd4 (.var 0))) .unit)
          (.letE (.app (.snd (.fth4 (.var 1))) .unit)
          (.letE
            (.app2 (perOps Y).trans (.snd (.var 1))
              (.app2 (perOps Y).trans (.fst4 (.var 2)) (.app (perOps Y).sym (.snd (.var 0)))))
            (.app (compileRawProof true mono)
              (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))))))).isClosed = true :=
        isClosed_clam (isClosedAt_letE rfl (isClosedAt_letE rfl (isClosedAt_letE
          (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed Y) _) rfl)))
          (isClosedAt_app (Expr.isClosedAt_of_isClosed hm _) (isClosedAt_tuple4 rfl rfl rfl rfl)))))
      dsimp [compileRawMor]
      cases X with
      | top => rfl
      | nat => rfl
      | omega =>
        cases diag
        · exact hfull
        · rfl
      | fib _ _ _ _ _ | exp _ _ =>
        cases diag
        · exact hfull
        · rfl
    | .im _ B _ => by
      dsimp [compileRawMor]
      cases (diag || isDiscrete B)
      · exact isClosed_clam (isClosedAt_pair
          (isClosedAt_lam (isClosedAt_pair rfl
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _) rfl rfl)))
          (isClosedAt_lam (isClosedAt_pair rfl
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _) rfl
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed B) _) rfl)))))
      · rfl
    | .imDescParam P _ B Z _ f hResp => by
      have hf := compileRawMor_isClosed true f
      have hh := compileRawProof_isClosed false hResp
      dsimp [compileRawMor]
      cases Z with
      | top => rfl
      | nat =>
        cases (diag || isDiscrete P)
        · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _)
            (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed P) _) rfl)
              (isClosedAt_fst (isClosedAt_app rfl rfl)) rfl rfl))
        · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _)
            (isClosedAt_tuple4 rfl (isClosedAt_fst (isClosedAt_app rfl rfl)) rfl rfl))
      | omega =>
        cases diag
        · have hhCall : (Expr.letE (.app (.snd (.thd4 (.snd4 (.var 1)))) .unit)
              (.letE (.app (.snd (.fth4 (.snd4 (.var 2)))) .unit)
              (.letE (.app2 (perOps B).trans (.snd (.var 1))
                        (.app2 (perOps B).trans (.fst4 (.snd4 (.var 3))) (.app (perOps B).sym (.snd (.var 0)))))
                (.app (compileRawProof false hResp)
                  (.tuple4 (.fst4 (.var 4))
                    (.tuple4 (.fst (.var 2)) (.fst (.var 1)) (.var 0) (.var 0))
                    .unit .unit))))).isClosedAt 2 = true :=
            isClosedAt_letE (isClosedAt_app rfl rfl)
              (isClosedAt_letE (isClosedAt_app rfl rfl)
                (isClosedAt_letE
                  (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _) rfl
                    (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _) rfl
                      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed B) _) rfl)))
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed hh _)
                    (isClosedAt_tuple4 rfl (isClosedAt_tuple4 rfl rfl rfl rfl) rfl rfl))))
          exact isClosed_clam (isClosedAt_pair
            (isClosedAt_lam (isClosedAt_app (isClosedAt_fst hhCall) rfl))
            (isClosedAt_lam (isClosedAt_app (isClosedAt_snd hhCall) rfl)))
        · rfl
      | fib _ _ _ _ _ | exp _ _ =>
        cases diag
        · exact isClosed_clam (isClosedAt_letE (isClosedAt_app rfl rfl)
            (isClosedAt_letE (isClosedAt_app rfl rfl)
              (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _)
                  (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed P) _) rfl)
                    rfl rfl rfl))
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _)
                  (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed P) _) rfl)
                    rfl rfl rfl))
                (isClosedAt_lam (isClosedAt_letE
                  (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _) rfl
                    (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _) rfl
                      (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed B) _) rfl)))
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed hh _)
                    (isClosedAt_tuple4 rfl (isClosedAt_tuple4 rfl rfl rfl rfl) rfl rfl)))))))
        · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _)
            (isClosedAt_tuple4 rfl (isClosedAt_fst (isClosedAt_app rfl rfl)) rfl rfl))

  theorem compileRawProof_isClosed (diag : Bool) : (p : RawProof) → (compileRawProof diag p).isClosed = true
    | .refl _ _ f => compileRawMor_isClosed diag f
    | .sym X Y f g p => by
      dsimp [compileRawProof]
      cases Y with
      | top => rfl
      | nat => exact compileRawMor_isClosed _ g
      | omega =>
        cases isExtEq p
        · cases (diag || isDiscrete X)
          · exact isClosed_clam (isClosedAt_pair
              (isClosedAt_lam (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed false p) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed X) _) rfl))) rfl))
              (isClosedAt_lam (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed false p) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed X) _) rfl))) rfl)))
          · exact isClosed_clam (isClosedAt_pair
              (isClosedAt_lam (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _) rfl)) rfl))
              (isClosedAt_lam (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _) rfl)) rfl)))
        · cases (diag || isDiscrete X)
          · exact compileRawMor_isClosed _ g
          · rfl
      | fib _ _ _ _ _ | exp _ _ =>
        cases isExtEq p
        · cases (diag || isDiscrete X)
          · exact isClosed_clam (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl))
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true f) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed X) _) rfl))
              (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed _) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed false p) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed X) _) rfl)))))
          · exact isClosed_clam (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true f) _) rfl)
              (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed _) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _) rfl))))
        · exact compileRawMor_isClosed _ g
    | .trans X Y f _ h p q => by
      dsimp [compileRawProof]
      cases matchDiagEqProj X f h
      · cases Y with
        | top => rfl
        | nat => exact compileRawMor_isClosed _ f
        | omega =>
          cases isExtEq p <;> cases isExtEq q
          · cases (diag || isDiscrete X)
            · exact isClosed_clam (isClosedAt_pair
                (isClosedAt_lam (isClosedAt_app
                  (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed false q) _) rfl))
                  (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _)
                    (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl))) rfl)))
                (isClosedAt_lam (isClosedAt_app
                  (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _)
                    (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl)))
                  (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed false q) _) rfl)) rfl))))
            · exact isClosed_clam (isClosedAt_pair
                (isClosedAt_lam (isClosedAt_app
                  (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true q) _) rfl))
                  (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _) rfl)) rfl)))
                (isClosedAt_lam (isClosedAt_app
                  (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _) rfl))
                  (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true q) _) rfl)) rfl))))
          · exact compileRawProof_isClosed _ p
          · exact compileRawProof_isClosed _ q
          · cases (diag || isDiscrete X)
            · exact compileRawMor_isClosed _ f
            · rfl
        | fib _ _ _ _ _ | exp _ _ =>
          cases isExtEq p <;> cases isExtEq q
          · cases (diag || isDiscrete X)
            · exact isClosed_clam (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true f) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl))
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true h) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed X) _) rfl))
                (isClosedAt_lam (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _)
                    (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl))
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed false q) _) rfl))))
            · exact isClosed_clam (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true f) _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true h) _) rfl)
                (isClosedAt_lam (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true p) _) rfl)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true q) _) rfl))))
          · exact compileRawProof_isClosed _ p
          · exact compileRawProof_isClosed _ q
          · exact compileRawMor_isClosed _ f
      · exact compileDiagEqProj_isClosed _ Y
    | .cong X Y Z f₁ _ g₁ _ p q => by
      dsimp [compileRawProof]
      cases Z with
      | top => rfl
      | nat => exact compExpr_isClosed f₁ g₁ (compileRawMor_isClosed _ f₁) (compileRawMor_isClosed _ g₁)
      | omega =>
        cases isExtEq p <;> cases isExtEq q
        · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed (isDiscrete Y) p) _)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed _ q) _) rfl))
        · exact compExprR_isClosed g₁ (compileRawProof_isClosed _ p) (compileRawMor_isClosed _ g₁)
        · exact compExprL_isClosed f₁ (compileRawMor_isClosed (isDiscrete Y) f₁) (compileRawProof_isClosed _ q)
        · cases (diag || isDiscrete X)
          · exact compExpr_isClosed f₁ g₁ (compileRawMor_isClosed _ f₁) (compileRawMor_isClosed _ g₁)
          · rfl
      | fib _ _ _ _ _ | exp _ _ =>
        cases isExtEq p <;> cases isExtEq q
        · exact isClosed_clam (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed (isDiscrete Y) p) _)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed _ q) _) rfl))
        · exact compExprR_isClosed g₁ (compileRawProof_isClosed _ p) (compileRawMor_isClosed _ g₁)
        · exact compExprL_isClosed f₁ (compileRawMor_isClosed (isDiscrete Y) f₁) (compileRawProof_isClosed _ q)
        · exact compExpr_isClosed f₁ g₁ (compileRawMor_isClosed _ f₁) (compileRawMor_isClosed _ g₁)
    | .ass X Y Z U f g h => by
      dsimp [compileRawProof]
      cases U with
      | top => rfl
      | omega =>
        cases (diag || isDiscrete X)
        · exact compExprL_isClosed f (compileRawMor_isClosed _ f)
            (compExpr_isClosed g h (compileRawMor_isClosed _ g) (compileRawMor_isClosed _ h))
        · rfl
      | fib _ _ _ _ _ | exp _ _ | nat =>
        exact compExprL_isClosed f (compileRawMor_isClosed _ f)
          (compExpr_isClosed g h (compileRawMor_isClosed _ g) (compileRawMor_isClosed _ h))
    | .leftId _ _ f => compileRawMor_isClosed diag f
    | .rightId _ _ f => compileRawMor_isClosed diag f
    | .term _ _ _ => rfl
    | .pi1Pi2 _ _ S _ g => by
      dsimp [compileRawProof]
      cases S with
      | top => rfl
      | nat => rfl
      | omega | fib _ _ _ _ _ | exp _ _ =>
        cases diag
        · exact isClosed_clam (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
            rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed false g) _) rfl))
        · rfl
    | .fib1 _ _ _ _ _ _ u _ _ => compileRawMor_isClosed diag u
    | .fib2 _ _ _ _ _ _ _ v _ => compileRawMor_isClosed diag v
    | .fibUnique _ _ S Z _ _ a b p₁ p₂ => by
      dsimp [compileRawProof]
      cases S with
      | top =>
        cases isExtEq p₁ <;> cases isExtEq p₂
        all_goals
          first
          | exact compileRawMor_isClosed _ a
          | exact isClosed_clam (isClosedAt_tuple4
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed _ p₁) _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed _ p₂) _) rfl)
              rfl rfl)
      | nat | omega | fib _ _ _ _ _ | exp _ _ =>
        exact isClosed_clam (isClosedAt_tuple4
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed _ p₁) _) rfl)
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed _ p₂) _) rfl)
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed _ a) _) rfl)
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed _ b) _) rfl))
    | .curryEval _ _ _ f _ => compileRawMor_isClosed diag f
    | .curryUnique X _ Z f g _ p => by
      have hfS := compileRawMor_isClosed (isDiscrete X) f
      have hmk : (Expr.clam (.lam (.app (compileRawMor (isDiscrete X) f) (.tuple4 (.var 1) (.var 0) .unit .unit)))).isClosed = true :=
        isClosed_clam (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed hfS _) (isClosedAt_tuple4 rfl rfl rfl rfl)))
      have hfF := compileRawMor_isClosed false f
      have hmkOff : (Expr.clam (.lam (.app (compileRawMor false f) (.tuple4 (.var 1) (.var 0) .unit .unit)))).isClosed = true :=
        isClosed_clam (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed hfF _) (isClosedAt_tuple4 rfl rfl rfl rfl)))
      have hp := compileRawProof_isClosed ((diag || isDiscrete Z) && isDiscrete X) p
      have hpBody : (Expr.lam (.app (compileRawProof ((diag || isDiscrete Z) && isDiscrete X) p) (.tuple4 (.var 1) (.var 0) .unit .unit))).isClosedAt 1 = true :=
        isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed hp _) (isClosedAt_tuple4 rfl rfl rfl rfl))
      dsimp [compileRawProof]
      cases isExtEq p
      · cases Z with
        | top =>
          exact isClosed_clam (isClosedAt_tuple3
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _) rfl)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _) rfl)
            hpBody)
        | nat =>
          exact isClosed_clam (isClosedAt_tuple3
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _) rfl)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _) rfl)
            hpBody)
        | omega | fib _ _ _ _ _ | exp _ _ =>
          exact isClosed_clam (isClosedAt_tuple3
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed _ g) _) rfl)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed _) _) rfl))
            hpBody)
      · cases Z with
        | top =>
          exact isClosed_clam (isClosedAt_letE
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _) rfl)
            (isClosedAt_tuple3 (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _) rfl) rfl rfl))
        | nat =>
          exact isClosed_clam (isClosedAt_letE
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _) rfl)
            (isClosedAt_tuple3 (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _) rfl) rfl rfl))
        | omega | fib _ _ _ _ _ | exp _ _ =>
          cases diag
          · exact isClosed_clam (isClosedAt_tuple3
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed false g) _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed _) _) rfl))
              (isClosedAt_app (Expr.isClosedAt_of_isClosed hmkOff _) rfl))
          · exact isClosed_clam (isClosedAt_letE
              (isClosedAt_app (Expr.isClosedAt_of_isClosed hmk _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed _) _) rfl))
              (isClosedAt_tuple3
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true g) _) rfl)
                rfl rfl))
    | .recZ _ z _ => compileRawMor_isClosed true z
    | .recS X z s => by
      dsimp [compileRawProof]
      cases X with
      | top => rfl
      | omega => rfl
      | nat | fib _ _ _ _ _ | exp _ _ =>
        exact isClosed_clam (isClosedAt_letE (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true s) _)
          (isClosedAt_app rfl (isClosedAt_natRec
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true z) _) rfl) rfl rfl)))
    | .recUnique X _ s f pz ps => by
      dsimp [compileRawProof]
      cases X with
      | top => rfl
      | nat => exact compileRawMor_isClosed true f
      | omega | fib _ _ _ _ _ | exp _ _ =>
        exact isClosed_clam (isClosedAt_natRec
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true pz) _) rfl)
          (isClosedAt_lam (isClosedAt_lam
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawProof_isClosed true ps) _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed false s) _) rfl)))) rfl)
    | .chiComm X _ f _ => by
      dsimp [compileRawProof]
      exact isClosed_clam (isClosedAt_letE
        (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed X) _) rfl)
        (isClosedAt_pair rfl (isClosedAt_lam (isClosedAt_pair rfl
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true f) _) rfl)))))
    | .omegaFactor _ Y _ _ => by
      dsimp [compileRawProof]
      cases Y with
      | top => rfl
      | nat => rfl
      | omega | fib _ _ _ _ _ | exp _ _ =>
        cases diag
        · exact isClosed_clam (isClosedAt_letE rfl
            (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _) rfl rfl))
        · rfl
    | .chiUnique Y f g u v p₁ p₂ => by
      have hu := compileRawMor_isClosed true u
      have hv := compileRawMor_isClosed true v
      have hf := compileRawMor_isClosed false f
      have hg := compileRawMor_isClosed false g
      have hp₁ := compileRawProof_isClosed true p₁
      have hp₂ := compileRawProof_isClosed true p₂
      dsimp [compileRawProof]
      refine isClosed_clam (isClosedAt_pair (isClosedAt_lam ?_) (isClosedAt_lam ?_))
      · cases isExtEq p₁
        · exact isClosedAt_letE rfl (isClosedAt_letE
            (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed Y) _) rfl) rfl rfl rfl)
            (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hu _) rfl)
              (isClosedAt_letE rfl
                (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hp₁ _) rfl)
                  (isClosedAt_letE (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl rfl)
                    (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hg _) rfl)) rfl))))))
        · cases (diag || isDiscrete Y)
          · exact isClosedAt_letE rfl (isClosedAt_letE
              (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed Y) _) rfl) rfl rfl rfl)
              (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hu _) rfl)
                (isClosedAt_letE rfl
                  (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hg _) rfl)) rfl))))
          · exact isClosedAt_letE rfl (isClosedAt_letE
              (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed Y) _) rfl) rfl rfl rfl)
              (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hu _) rfl) rfl))
      · cases isExtEq p₂
        · exact isClosedAt_letE rfl (isClosedAt_letE
            (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed Y) _) rfl) rfl rfl rfl)
            (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hv _) rfl)
              (isClosedAt_letE rfl
                (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hp₂ _) rfl)
                  (isClosedAt_letE (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed Y) _) rfl
                    (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed Y) _) rfl))
                    (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _) rfl)) rfl))))))
        · cases (diag || isDiscrete Y)
          · exact isClosedAt_letE rfl (isClosedAt_letE
              (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed Y) _) rfl) rfl rfl rfl)
              (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hv _) rfl)
                (isClosedAt_letE rfl
                  (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hf _)
                    (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed Y) _) rfl))) rfl))))
          · exact isClosedAt_letE rfl (isClosedAt_letE
              (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed Y) _) rfl) rfl rfl rfl)
              (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hv _) rfl) rfl))
    | .imIntro E _ p => by
      dsimp [compileRawProof]
      cases (diag || isDiscrete E)
      · exact isClosed_clam (isClosedAt_pair (isClosedAt_lam rfl) (isClosedAt_lam
          (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl)
            (isClosedAt_pair rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true p) _) rfl)))))
      · exact isClosed_clam (isClosedAt_pair (isClosedAt_lam rfl) (isClosedAt_lam
          (isClosedAt_pair rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (compileRawMor_isClosed true p) _) rfl))))
    | .imElim _ _ _ ψ h => by
      have hψ := compileRawMor_isClosed false ψ
      have hh := compileRawProof_isClosed true h
      dsimp [compileRawProof]
      exact isClosed_clam (isClosedAt_letE rfl
        (isClosedAt_pair rfl (isClosedAt_lam
          (isClosedAt_app (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hψ _) rfl))
            (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed hh _) rfl)) rfl)))))
    | .imElimParam P E B p ρ h => by
      have hp := compileRawMor_isClosed true p
      have hρ := compileRawMor_isClosed false ρ
      have hh := compileRawProof_isClosed true h
      have himIntro : (compileRawProof true (.imIntro E B p)).isClosed = true := by
        dsimp [compileRawProof]
        exact isClosed_clam (isClosedAt_pair (isClosedAt_lam rfl) (isClosedAt_lam
          (isClosedAt_pair rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed hp _) rfl))))
      have hesIntro := wrapFibWitness_isClosed .omega himIntro
      dsimp [compileRawProof]
      exact isClosed_clam (isClosedAt_pair (isClosedAt_lam rfl) (isClosedAt_lam
        (isClosedAt_letE
          (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed P) _) rfl)
          (isClosedAt_letE (isClosedAt_app rfl rfl)
            (isClosedAt_letE
              (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl)
              (isClosedAt_letE
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hesIntro _) rfl)
                (isClosedAt_app
                  (isClosedAt_fst (isClosedAt_app (Expr.isClosedAt_of_isClosed hρ _)
                    (isClosedAt_tuple4 rfl (isClosedAt_tuple4 (isClosedAt_snd rfl) rfl rfl rfl) rfl rfl)))
                  (isClosedAt_app
                    (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed hh _)
                      (isClosedAt_tuple4 rfl rfl rfl rfl)))
                    rfl))))))))
    | .imDescParamBeta P E B Z p f hResp => by
      have hpT := compileRawMor_isClosed true p
      have hpF := compileRawMor_isClosed false p
      have hfT := compileRawMor_isClosed true f
      have hhT := compileRawProof_isClosed true hResp
      have hhF := compileRawProof_isClosed false hResp
      dsimp [compileRawProof]
      cases Z with
      | top => rfl
      | nat => exact compileRawMor_isClosed diag f
      | omega =>
        cases diag
        · have hhBetaF : (Expr.letE (.app (perOps E).dom (.snd4 (.var 1)))
              (.letE (.app2 (perOps B).trans (.app (compileRawMor true p) (.var 0)) (.app (compileRawMor false p) (.snd4 (.var 2))))
                (.app (compileRawProof false hResp)
                  (.tuple4 (.fst4 (.var 3))
                    (.tuple4 (.var 1) (.app (perOps E).cod (.snd4 (.var 3))) (.var 0) (.var 0))
                    .unit .unit)))).isClosedAt 2 = true :=
            isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl)
              (isClosedAt_letE
                (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed hpT _) rfl)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed hpF _) rfl))
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hhF _)
                  (isClosedAt_tuple4 rfl
                    (isClosedAt_tuple4 rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed E) _) rfl) rfl rfl)
                    rfl rfl)))
          exact isClosed_clam (isClosedAt_pair
            (isClosedAt_lam (isClosedAt_app (isClosedAt_fst hhBetaF) rfl))
            (isClosedAt_lam (isClosedAt_app (isClosedAt_snd hhBetaF) rfl)))
        · have hhBetaT : (Expr.letE (.app (perOps E).dom (.snd4 (.var 1)))
              (.letE (.app (compileRawMor true p) (.var 0))
                (.app (compileRawProof true hResp)
                  (.tuple4 (.fst4 (.var 3))
                    (.tuple4 (.var 1) (.snd4 (.var 3)) (.var 0) (.var 0))
                    .unit .unit)))).isClosedAt 2 = true :=
            isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl)
              (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hpT _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hhT _)
                  (isClosedAt_tuple4 rfl (isClosedAt_tuple4 rfl rfl rfl rfl) rfl rfl)))
          exact isClosed_clam (isClosedAt_pair
            (isClosedAt_lam (isClosedAt_app (isClosedAt_fst hhBetaT) rfl))
            (isClosedAt_lam (isClosedAt_app (isClosedAt_snd hhBetaT) rfl)))
      | fib _ _ _ _ _ | exp _ _ =>
        cases diag
        · exact isClosed_clam (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hfT _)
              (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed P) _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl) rfl rfl))
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hfT _)
              (isClosedAt_tuple4 (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed P) _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed E) _) rfl) rfl rfl))
            (isClosedAt_lam (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl)
              (isClosedAt_letE
                (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed B) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed hpT _) rfl)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed hpF _) rfl))
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hhF _)
                  (isClosedAt_tuple4 rfl
                    (isClosedAt_tuple4 rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed E) _) rfl) rfl rfl)
                    rfl rfl))))))
        · exact isClosed_clam (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hfT _)
              (isClosedAt_tuple4 rfl (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl) rfl rfl))
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hfT _) rfl)
            (isClosedAt_lam (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed E) _) rfl)
              (isClosedAt_letE (isClosedAt_app (Expr.isClosedAt_of_isClosed hpT _) rfl)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hhT _)
                  (isClosedAt_tuple4 rfl (isClosedAt_tuple4 rfl rfl rfl rfl) rfl rfl))))))
    | .diagElim Γ X _ t u h => by
      have htT := compileRawMor_isClosed true t
      have huT := compileRawMor_isClosed true u
      have huF := compileRawMor_isClosed false u
      have hh := compileRawProof_isClosed true h
      dsimp [compileRawProof]
      cases X with
      | top => rfl
      | nat => exact compileRawMor_isClosed _ t
      | omega | fib _ _ _ _ _ | exp _ _ =>
        cases (diag || isDiscrete Γ)
        · exact isClosed_clam (isClosedAt_letE
            (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed Γ) _) rfl)
            (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed htT _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed huT _)
                (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_cod_isClosed Γ) _) rfl))
              (isClosedAt_lam (isClosedAt_letE
                (isClosedAt_snd (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed hh _) rfl)) rfl))
                (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
                  (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
                    (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed _) _) rfl)
                    rfl)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed huF _) rfl))))))
        · exact isClosed_clam
            (isClosedAt_app3 (Expr.isClosedAt_of_isClosed (perOps_lazyEq_isClosed _) _)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed htT _) rfl)
              (isClosedAt_app (Expr.isClosedAt_of_isClosed huT _) rfl)
              (isClosedAt_lam (isClosedAt_letE
                (isClosedAt_snd (isClosedAt_app (isClosedAt_snd (isClosedAt_app (Expr.isClosedAt_of_isClosed hh _) rfl)) rfl))
                (isClosedAt_app2 (Expr.isClosedAt_of_isClosed (perOps_trans_isClosed _) _)
                  (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_sym_isClosed _) _) rfl)
                  rfl))))
    | .acNat E Γ p hSurj => by
      have hBodyLhs : (compExpr p (.eval .nat E) (compileRawMor true p) (acNatEvalExpr E)).isClosed = true :=
        compExpr_isClosed p (.eval .nat E) (compileRawMor_isClosed true p) (acNatEvalExpr_isClosed E)
      have hMkLhs : (Expr.clam (.lam (.app (compExpr p (.eval .nat E) (compileRawMor true p) (acNatEvalExpr E))
          (.tuple4 (.var 1) (.var 0) .unit .unit)))).isClosed = true :=
        isClosed_clam (isClosedAt_lam (isClosedAt_app (Expr.isClosedAt_of_isClosed hBodyLhs _)
          (isClosedAt_tuple4 rfl rfl rfl rfl)))
      have hhS := compileRawProof_isClosed true hSurj
      dsimp [compileRawProof]
      exact isClosed_clam (isClosedAt_letE
        (isClosedAt_app (Expr.isClosedAt_of_isClosed (perOps_dom_isClosed Γ) _) rfl)
        (isClosedAt_pair rfl (isClosedAt_lam (isClosedAt_letE
          (isClosedAt_lam (isClosedAt_fst (isClosedAt_app (isClosedAt_snd
            (isClosedAt_app (Expr.isClosedAt_of_isClosed hhS _) (isClosedAt_tuple4 rfl rfl rfl rfl))) rfl)))
          (isClosedAt_letE (isClosedAt_tuple3 rfl rfl rfl) (isClosedAt_letE
            (isClosedAt_tuple3
              (isClosedAt_app (Expr.isClosedAt_of_isClosed hMkLhs _) rfl)
              rfl
              (isClosedAt_lam (isClosedAt_snd (isClosedAt_app (isClosedAt_snd
                (isClosedAt_app (Expr.isClosedAt_of_isClosed hhS _) (isClosedAt_tuple4 rfl rfl rfl rfl))) rfl))))
            (isClosedAt_pair (isClosedAt_tuple4 rfl rfl rfl rfl) rfl)))))))
end


theorem compileMor_isClosed {X Y : Ob} (f : X ⟶ Y) : (compileMor f).isClosed = true :=
  (Expr.isClosedAt_stripThunks (compileMor f) 0).symm.trans
    ((compileMor_eq f) ▸ compileRawMor_isClosed false f.raw)

theorem compileProof_isClosed {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) : (compileProof p).isClosed = true :=
  (Expr.isClosedAt_stripThunks (compileProof p) 0).symm.trans
    ((compileProof_eq p) ▸ compileRawProof_isClosed false p.raw)

end Protop.VM
