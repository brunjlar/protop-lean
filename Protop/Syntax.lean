import Protop.Raw
import Protop.VM.CompileCore

set_option relaxedAutoImplicit false

namespace Protop

private theorem bool_and_left' : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right' : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_intro' : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

private theorem thunk_mk_eq {α : Type _} {f : Unit → α} {y : α} (h : f () = y) :
    (Thunk.mk f).get = y := h

private theorem thunk_mk_strip_eq {f : Unit → VM.Expr} {y : VM.Expr}
    (h : (f ()).stripThunks = y) : (Thunk.mk f).get.stripThunks = y := h

private theorem thunk_pure_eq {α : Type _} {x y : α} (h : x = y) :
    (Thunk.pure x).get = y := h

structure Ob : Type where
  rawT        : Thunk RawOb
  wf          : WfOb rawT.get
  kind        : VM.ObKind
  hKind       : kind = VM.obKind rawT.get
  perOpsT     : Thunk VM.PerOps
  hPerOps     : perOpsT.get = VM.perOps rawT.get
  isProdT     : Thunk Bool
  hIsProd     : isProdT.get = VM.isRawProd rawT.get
  isCompEqOpT : Thunk Bool
  hIsCompEqOp : isCompEqOpT.get = VM.isRawCompEqOp rawT.get
  natShapeT   : Thunk VM.NatObShape
  hNatShape   : natShapeT.get = VM.natObShape rawT.get

@[reducible] def Ob.raw (X : Ob) : RawOb := X.rawT.get

structure Mor (X Y : Ob) : Type where
  rawT   : Thunk RawMor
  wf     : WfMor rawT.get X.raw Y.raw
  shapeT : Thunk VM.MorShape
  hShape : shapeT.get = VM.morShape rawT.get
  exprT  : Thunk VM.Expr
  hExprT : exprT.get.stripThunks = VM.compileRawMor true rawT.get
  exprF  : Thunk VM.Expr
  hExprF : exprF.get.stripThunks = VM.compileRawMor false rawT.get

structure Proof {X Y : Ob} (f g : Mor X Y) : Type where
  rawT   : Thunk RawProof
  wf     : WfProof rawT.get X.raw Y.raw f.rawT.get g.rawT.get
  extEqT : Thunk Bool
  hExtEq : extEqT.get = VM.isExtEq rawT.get
  exprT  : Thunk VM.Expr
  hExprT : exprT.get.stripThunks = VM.compileRawProof true rawT.get
  exprF  : Thunk VM.Expr
  hExprF : exprF.get.stripThunks = VM.compileRawProof false rawT.get

@[reducible] def Mor.raw {X Y : Ob} (f : Mor X Y) : RawMor := f.rawT.get
@[reducible] def Proof.raw {X Y : Ob} {f g : Mor X Y} (p : Proof f g) : RawProof := p.rawT.get

@[noinline] def Mor.delay {X Y : Ob} (f : Unit → Mor X Y) : Mor X Y :=
  let t : Thunk (Mor X Y) := Thunk.mk f
  { rawT   := Thunk.mk fun () => t.get.raw
    wf     := (f ()).wf
    shapeT := Thunk.mk fun () => t.get.shapeT.get
    hShape := (f ()).hShape
    exprT  := Thunk.mk fun () => t.get.exprT.get
    hExprT := (f ()).hExprT
    exprF  := Thunk.mk fun () => t.get.exprF.get
    hExprF := (f ()).hExprF }

@[noinline] def Proof.delay {X Y : Ob} {f g : Mor X Y} (p : Unit → Proof f g) : Proof f g :=
  let t : Thunk (Proof f g) := Thunk.mk p
  { rawT   := Thunk.mk fun () => t.get.raw
    wf     := (p ()).wf
    extEqT := Thunk.mk fun () => t.get.extEqT.get
    hExtEq := (p ()).hExtEq
    exprT  := Thunk.mk fun () => t.get.exprT.get
    hExprT := (p ()).hExprT
    exprF  := Thunk.mk fun () => t.get.exprF.get
    hExprF := (p ()).hExprF }

@[reducible] def Mor.shape {X Y : Ob} (f : Mor X Y) : VM.MorShape := f.shapeT.get

@[reducible] def Proof.extEq {X Y : Ob} {f g : Mor X Y} (p : Proof f g) : Bool := p.extEqT.get

@[noinline] def Mor.delayOther {X Y : Ob} (f : Unit → Mor X Y)
    (hS : (f ()).shape = .other) : Mor X Y :=
  let t : Thunk (Mor X Y) := Thunk.mk f
  { rawT   := Thunk.mk fun () => t.get.raw
    wf     := (f ()).wf
    shapeT := Thunk.pure .other
    hShape := Eq.trans (Eq.symm hS) (f ()).hShape
    exprT  := Thunk.mk fun () => t.get.exprT.get
    hExprT := (f ()).hExprT
    exprF  := Thunk.mk fun () => t.get.exprF.get
    hExprF := (f ()).hExprF }

@[noinline] def Proof.delayFalse {X Y : Ob} {f g : Mor X Y}
    (p : Unit → Proof f g) (hE : (p ()).extEq = false) : Proof f g :=
  let t : Thunk (Proof f g) := Thunk.mk p
  { rawT   := Thunk.mk fun () => t.get.raw
    wf     := (p ()).wf
    extEqT := Thunk.pure false
    hExtEq := Eq.trans (Eq.symm hE) (p ()).hExtEq
    exprT  := Thunk.mk fun () => t.get.exprT.get
    hExprT := (p ()).hExprT
    exprF  := Thunk.mk fun () => t.get.exprF.get
    hExprF := (p ()).hExprF }

scoped infixr:25 " ⟶ " => Mor
scoped infix:20 " ≅ " => Proof

def Mor.comp {X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y) : X ⟶ Z :=
  { rawT   := Thunk.mk fun () => .comp X.raw Y.raw Z.raw f.raw g.raw
    wf     := WfMor.comp f.wf g.wf
    shapeT := Thunk.mk fun () => VM.compMorShape X.kind Y.kind Z.kind f.shapeT g.shapeT
    hShape := thunk_mk_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind]
      exact VM.compMorShape_eq X.raw Y.raw Z.raw f.raw g.raw f.hShape g.hShape
    exprT  := Thunk.mk fun () =>
      VM.compileMorCompStep true X.kind Y.kind Z.kind X.natShapeT Y.natShapeT X.perOpsT
        f.rawT g.rawT f.shapeT g.shapeT f.exprT f.exprF g.exprT g.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind]
      exact VM.compileMorCompStep_eq true X.raw Y.raw Z.raw X.hNatShape Y.hNatShape X.hPerOps
        rfl rfl f.hShape g.hShape f.hExprT f.hExprF g.hExprT g.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileMorCompStep false X.kind Y.kind Z.kind X.natShapeT Y.natShapeT X.perOpsT
        f.rawT g.rawT f.shapeT g.shapeT f.exprT f.exprF g.exprT g.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind]
      exact VM.compileMorCompStep_eq false X.raw Y.raw Z.raw X.hNatShape Y.hNatShape X.hPerOps
        rfl rfl f.hShape g.hShape f.hExprT f.hExprF g.hExprT g.hExprF }

def Proof.trans {X Y : Ob} {f g h : X ⟶ Y} (p : f ≅ g) (q : g ≅ h) : f ≅ h :=
  { rawT   := Thunk.mk fun () => .trans X.raw Y.raw f.raw g.raw h.raw p.raw q.raw
    wf     := WfProof.trans p.wf q.wf
    extEqT := Thunk.mk fun () => VM.isExtEqTransStep Y.kind p.extEqT q.extEqT
    hExtEq := thunk_mk_eq <| by
      rw [Y.hKind]
      exact VM.isExtEqTransStep_eq X.raw Y.raw f.raw g.raw h.raw p.raw q.raw p.hExtEq q.hExtEq
    exprT  := Thunk.mk fun () =>
      VM.compileProofTransStep true X.kind Y.kind X.isCompEqOpT X.perOpsT Y.perOpsT
        f.shapeT h.shapeT f.exprT f.exprF h.exprT p.extEqT q.extEqT p.exprT p.exprF q.exprT q.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind]
      exact VM.compileProofTransStep_eq true X.raw Y.raw f.raw g.raw h.raw p.raw q.raw
        X.hIsCompEqOp X.hPerOps Y.hPerOps f.hShape h.hShape f.hExprT f.hExprF h.hExprT
        p.hExtEq q.hExtEq p.hExprT p.hExprF q.hExprT q.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofTransStep false X.kind Y.kind X.isCompEqOpT X.perOpsT Y.perOpsT
        f.shapeT h.shapeT f.exprT f.exprF h.exprT p.extEqT q.extEqT p.exprT p.exprF q.exprT q.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind]
      exact VM.compileProofTransStep_eq false X.raw Y.raw f.raw g.raw h.raw p.raw q.raw
        X.hIsCompEqOp X.hPerOps Y.hPerOps f.hShape h.hShape f.hExprT f.hExprF h.hExprT
        p.hExtEq q.hExtEq p.hExprT p.hExprF q.hExprT q.hExprF }

scoped infixr:90 " ∘ " => Mor.comp
scoped infixr:60 " ⟫ " => Proof.trans

namespace Ob

def top : Ob :=
  { rawT        := Thunk.pure .top
    wf          := WfOb.top
    kind        := .top
    hKind       := rfl
    perOpsT     := Thunk.pure VM.perOpsTop
    hPerOps     := rfl
    isProdT     := Thunk.pure false
    hIsProd     := rfl
    isCompEqOpT := Thunk.pure false
    hIsCompEqOp := rfl
    natShapeT   := Thunk.pure .top
    hNatShape   := rfl }

def fib {X Y S : Ob} (f : X ⟶ S) (g : Y ⟶ S) : Ob :=
  { rawT        := Thunk.mk fun () => .fib X.raw Y.raw S.raw f.raw g.raw
    wf          := WfOb.fib X.wf Y.wf S.wf f.wf g.wf
    kind        := .fib
    hKind       := rfl
    perOpsT     := Thunk.mk fun () => VM.perOpsFibStep X.perOpsT Y.perOpsT
    hPerOps     := VM.perOpsFibStep_eq X.hPerOps Y.hPerOps
    isProdT     := Thunk.mk fun () => VM.isProdFibStep S.kind f.shapeT g.shapeT
    hIsProd     := VM.isProdFibStep_eq X.raw Y.raw S.raw f.raw g.raw S.hKind f.hShape g.hShape
    isCompEqOpT := Thunk.mk fun () => VM.isCompEqOpFibStep X.isProdT Y.kind S.kind f.shapeT g.shapeT
    hIsCompEqOp := VM.isCompEqOpFibStep_eq X.raw Y.raw S.raw f.raw g.raw X.hIsProd Y.hKind S.hKind
      f.hShape g.hShape
    natShapeT   := Thunk.mk fun () =>
      VM.fibNatObShapeStep S.kind X.natShapeT Y.natShapeT f.shapeT g.shapeT f.rawT g.rawT
    hNatShape   := VM.fibNatObShapeStep_eq S.raw f.raw g.raw S.hKind X.hNatShape Y.hNatShape
      f.hShape g.hShape rfl rfl }

def exp (Y X : Ob) : Ob :=
  { rawT        := Thunk.mk fun () => .exp Y.raw X.raw
    wf          := WfOb.exp Y.wf X.wf
    kind        := .exp
    hKind       := rfl
    perOpsT     := Thunk.mk fun () => VM.perOpsExpStep Y.perOpsT X.perOpsT
    hPerOps     := VM.perOpsExpStep_eq Y.hPerOps X.hPerOps
    isProdT     := Thunk.pure false
    hIsProd     := rfl
    isCompEqOpT := Thunk.pure false
    hIsCompEqOp := rfl
    natShapeT   := Thunk.mk fun () => VM.expNatObShapeStep Y.natShapeT X.natShapeT
    hNatShape   := VM.expNatObShapeStep_eq Y.hNatShape X.hNatShape }

def nat : Ob :=
  { rawT        := Thunk.pure .nat
    wf          := WfOb.nat
    kind        := .nat
    hKind       := rfl
    perOpsT     := Thunk.pure VM.perOpsNat
    hPerOps     := rfl
    isProdT     := Thunk.pure false
    hIsProd     := rfl
    isCompEqOpT := Thunk.pure false
    hIsCompEqOp := rfl
    natShapeT   := Thunk.pure .nat
    hNatShape   := rfl }

def omega : Ob :=
  { rawT        := Thunk.pure .omega
    wf          := WfOb.omega
    kind        := .omega
    hKind       := rfl
    perOpsT     := Thunk.pure VM.perOpsOmega
    hPerOps     := rfl
    isProdT     := Thunk.pure false
    hIsProd     := rfl
    isCompEqOpT := Thunk.pure false
    hIsCompEqOp := rfl
    natShapeT   := Thunk.pure .other
    hNatShape   := rfl }

end Ob

scoped infixr:80 " ^ₜ " => Ob.exp

namespace Mor

def id {X : Ob} : X ⟶ X :=
  { rawT   := Thunk.mk fun () => .id X.raw
    wf     := WfMor.id X.wf
    shapeT := Thunk.pure .id
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorIdStep Bool.true X.kind
    hExprT := thunk_mk_strip_eq <| by rw [X.hKind]; exact VM.compileMorIdStep_eq Bool.true X.raw
    exprF  := Thunk.mk fun () => VM.compileMorIdStep Bool.false X.kind
    hExprF := thunk_mk_strip_eq <| by rw [X.hKind]; exact VM.compileMorIdStep_eq Bool.false X.raw }

def bang (X : Ob) : X ⟶ Ob.top :=
  { rawT   := Thunk.mk fun () => .bang X.raw
    wf     := WfMor.bang X.wf
    shapeT := Thunk.pure .bang
    hShape := rfl
    exprT  := Thunk.pure (.clam .unit)
    hExprT := rfl
    exprF  := Thunk.pure (.clam .unit)
    hExprF := rfl }

def pi1 {X Y S : Ob} (f : X ⟶ S) (g : Y ⟶ S) : Ob.fib f g ⟶ X :=
  { rawT   := Thunk.mk fun () => .pi1 X.raw Y.raw S.raw f.raw g.raw
    wf     := WfMor.pi1 f.wf g.wf
    shapeT := Thunk.pure .pi1
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorPi1Step Bool.true X.kind
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileMorPi1Step_eq Bool.true X.raw Y.raw S.raw f.raw g.raw
    exprF  := Thunk.mk fun () => VM.compileMorPi1Step Bool.false X.kind
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileMorPi1Step_eq Bool.false X.raw Y.raw S.raw f.raw g.raw }

def pi2 {X Y S : Ob} (f : X ⟶ S) (g : Y ⟶ S) : Ob.fib f g ⟶ Y :=
  { rawT   := Thunk.mk fun () => .pi2 X.raw Y.raw S.raw f.raw g.raw
    wf     := WfMor.pi2 f.wf g.wf
    shapeT := Thunk.pure .pi2
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorPi2Step Bool.true Y.kind
    hExprT := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileMorPi2Step_eq Bool.true X.raw Y.raw S.raw f.raw g.raw
    exprF  := Thunk.mk fun () => VM.compileMorPi2Step Bool.false Y.kind
    hExprF := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileMorPi2Step_eq Bool.false X.raw Y.raw S.raw f.raw g.raw }

def fib {X Y S Z : Ob} (f : X ⟶ S) (g : Y ⟶ S) (u : Z ⟶ X) (v : Z ⟶ Y)
    (p : (f ∘ u) ≅ (g ∘ v)) : Z ⟶ Ob.fib f g :=
  { rawT   := Thunk.mk fun () => .fib X.raw Y.raw S.raw Z.raw f.raw g.raw u.raw v.raw p.raw
    wf     := WfMor.fib f.wf g.wf u.wf v.wf p.wf
    shapeT := Thunk.mk fun () => VM.fibMorShape S.kind f.shapeT g.shapeT u.shapeT v.shapeT
    hShape := thunk_mk_eq <| by
      rw [S.hKind]
      exact VM.fibMorShape_eq X.raw Y.raw S.raw Z.raw f.raw g.raw u.raw v.raw p.raw
        f.hShape g.hShape u.hShape v.hShape
    exprT  := Thunk.mk fun () =>
      VM.compileMorFibStep Bool.true S.kind Z.kind Z.perOpsT u.exprT u.exprF v.exprT v.exprF p.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [S.hKind, Z.hKind]
      exact VM.compileMorFibStep_eq Bool.true X.raw Y.raw S.raw Z.raw f.raw g.raw u.raw v.raw p.raw
        Z.hPerOps u.hExprT u.hExprF v.hExprT v.hExprF p.hExprT
    exprF  := Thunk.mk fun () =>
      VM.compileMorFibStep Bool.false S.kind Z.kind Z.perOpsT u.exprT u.exprF v.exprT v.exprF p.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [S.hKind, Z.hKind]
      exact VM.compileMorFibStep_eq Bool.false X.raw Y.raw S.raw Z.raw f.raw g.raw u.raw v.raw p.raw
        Z.hPerOps u.hExprT u.hExprF v.hExprT v.hExprF p.hExprT }

def eval {X Y : Ob} : Ob.fib (bang (Y ^ₜ X)) (bang X) ⟶ Y :=
  { rawT   := Thunk.mk fun () => .eval X.raw Y.raw
    wf     := WfMor.eval X.wf Y.wf
    shapeT := Thunk.pure .eval
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorEvalStep Bool.true Y.kind
    hExprT := thunk_mk_strip_eq <| by rw [Y.hKind]; exact VM.compileMorEvalStep_eq Bool.true X.raw Y.raw
    exprF  := Thunk.mk fun () => VM.compileMorEvalStep Bool.false Y.kind
    hExprF := thunk_mk_strip_eq <| by rw [Y.hKind]; exact VM.compileMorEvalStep_eq Bool.false X.raw Y.raw }

def curry {X Y Z : Ob} (f : Ob.fib (bang Z) (bang X) ⟶ Y) : Z ⟶ (Y ^ₜ X) :=
  { rawT   := Thunk.mk fun () => .curry X.raw Y.raw Z.raw f.raw
    wf     := WfMor.curry X.wf Y.wf Z.wf f.wf
    shapeT := Thunk.pure .other
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorCurryStep Bool.true X.kind Z.kind Z.perOpsT f.exprT f.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Z.hKind]
      exact VM.compileMorCurryStep_eq Bool.true X.raw Y.raw Z.raw f.raw Z.hPerOps f.hExprT f.hExprF
    exprF  := Thunk.mk fun () => VM.compileMorCurryStep Bool.false X.kind Z.kind Z.perOpsT f.exprT f.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Z.hKind]
      exact VM.compileMorCurryStep_eq Bool.false X.raw Y.raw Z.raw f.raw Z.hPerOps f.hExprT f.hExprF }

def zero : Ob.top ⟶ Ob.nat :=
  { rawT   := Thunk.pure .zero
    wf     := WfMor.zero
    shapeT := Thunk.pure .zero
    hShape := rfl
    exprT  := Thunk.pure (.clam (.natLit 0))
    hExprT := rfl
    exprF  := Thunk.pure (.clam (.natLit 0))
    hExprF := rfl }

def suc : Ob.nat ⟶ Ob.nat :=
  { rawT   := Thunk.pure .suc
    wf     := WfMor.suc
    shapeT := Thunk.pure .suc
    hShape := rfl
    exprT  := Thunk.pure (.clam (.succ (.var 0)))
    hExprT := rfl
    exprF  := Thunk.pure (.clam (.succ (.var 0)))
    hExprF := rfl }

def natRec {X : Ob} (z : Ob.top ⟶ X) (s : X ⟶ X) : Ob.nat ⟶ X :=
  { rawT   := Thunk.mk fun () => .natRec X.raw z.raw s.raw
    wf     := WfMor.natRec z.wf s.wf
    shapeT := Thunk.pure .natRec
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorNatRecStep X.kind z.exprT s.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileMorNatRecStep_eq Bool.true X.raw z.raw s.raw z.hExprT s.hExprT
    exprF  := Thunk.mk fun () => VM.compileMorNatRecStep X.kind z.exprT s.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileMorNatRecStep_eq Bool.false X.raw z.raw s.raw z.hExprT s.hExprT }

def true : Ob.top ⟶ Ob.omega :=
  { rawT   := Thunk.pure .true
    wf     := WfMor.true
    shapeT := Thunk.pure .true
    hShape := rfl
    exprT  := Thunk.pure VM.valIdOmegaExpr
    hExprT := rfl
    exprF  := Thunk.pure VM.valIdOmegaExpr
    hExprF := rfl }

def chi {X Y : Ob} {f : X ⟶ Y} (mono : pi1 f f ≅ pi2 f f) : Y ⟶ Ob.omega :=
  { rawT   := Thunk.mk fun () => .chi X.raw Y.raw f.raw mono.raw
    wf     := WfMor.chi f.wf mono.wf
    shapeT := Thunk.mk fun () => VM.chiMorShape Y.isProdT f.shapeT
    hShape := VM.chiMorShape_eq X.raw Y.raw f.raw mono.raw Y.hIsProd f.hShape
    exprT  := Thunk.mk fun () => VM.compileMorChiStep Bool.true Y.kind Y.perOpsT
    hExprT := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileMorChiStep_eq Bool.true X.raw Y.raw f.raw mono.raw Y.hPerOps
    exprF  := Thunk.mk fun () => VM.compileMorChiStep Bool.false Y.kind Y.perOpsT
    hExprF := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileMorChiStep_eq Bool.false X.raw Y.raw f.raw mono.raw Y.hPerOps }

def omega {X Y : Ob} {f : X ⟶ Y} (mono : pi1 f f ≅ pi2 f f) :
    Ob.fib (chi mono) true ⟶ X :=
  { rawT   := Thunk.mk fun () => .omega X.raw Y.raw f.raw mono.raw
    wf     := WfMor.omega f.wf mono.wf
    shapeT := Thunk.pure .other
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorOmegaStep Bool.true X.kind Y.perOpsT mono.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileMorOmegaStep_eq Bool.true X.raw Y.raw f.raw mono.raw Y.hPerOps mono.hExprT
    exprF  := Thunk.mk fun () => VM.compileMorOmegaStep Bool.false X.kind Y.perOpsT mono.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileMorOmegaStep_eq Bool.false X.raw Y.raw f.raw mono.raw Y.hPerOps mono.hExprT }

def im {E B : Ob} (p : E ⟶ B) : B ⟶ Ob.omega :=
  { rawT   := Thunk.mk fun () => .im E.raw B.raw p.raw
    wf     := WfMor.im p.wf
    shapeT := Thunk.pure .other
    hShape := rfl
    exprT  := Thunk.mk fun () => VM.compileMorImStep Bool.true B.kind B.perOpsT
    hExprT := thunk_mk_strip_eq <| by
      rw [B.hKind]
      exact VM.compileMorImStep_eq Bool.true E.raw B.raw p.raw B.hPerOps
    exprF  := Thunk.mk fun () => VM.compileMorImStep Bool.false B.kind B.perOpsT
    hExprF := thunk_mk_strip_eq <| by
      rw [B.hKind]
      exact VM.compileMorImStep_eq Bool.false E.raw B.raw p.raw B.hPerOps }

end Mor

namespace Proof

def refl {X Y : Ob} (f : X ⟶ Y) : f ≅ f :=
  { rawT   := Thunk.mk fun () => .refl X.raw Y.raw f.raw
    wf     := WfProof.refl f.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := f.exprT
    hExprT := f.hExprT
    exprF  := f.exprF
    hExprF := f.hExprF }

def sym {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) : g ≅ f :=
  { rawT   := Thunk.mk fun () => .sym X.raw Y.raw f.raw g.raw p.raw
    wf     := WfProof.sym p.wf
    extEqT := Thunk.mk fun () => VM.isExtEqSymStep Y.kind p.extEqT
    hExtEq := thunk_mk_eq <| by
      rw [Y.hKind]
      exact VM.isExtEqSymStep_eq X.raw Y.raw f.raw g.raw p.raw p.hExtEq
    exprT  := Thunk.mk fun () =>
      VM.compileProofSymStep true X.kind Y.kind X.perOpsT Y.perOpsT f.exprT g.exprT g.exprF p.extEqT p.exprT p.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind]
      exact VM.compileProofSymStep_eq true X.raw Y.raw f.raw g.raw p.raw
        X.hPerOps Y.hPerOps f.hExprT g.hExprT g.hExprF p.hExtEq p.hExprT p.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofSymStep false X.kind Y.kind X.perOpsT Y.perOpsT f.exprT g.exprT g.exprF p.extEqT p.exprT p.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind]
      exact VM.compileProofSymStep_eq false X.raw Y.raw f.raw g.raw p.raw
        X.hPerOps Y.hPerOps f.hExprT g.hExprT g.hExprF p.hExtEq p.hExprT p.hExprF }

def cong {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Y}
    (p : f₁ ≅ f₂) (q : g₁ ≅ g₂) : (f₁ ∘ g₁) ≅ (f₂ ∘ g₂) :=
  { rawT   := Thunk.mk fun () => .cong X.raw Y.raw Z.raw f₁.raw f₂.raw g₁.raw g₂.raw p.raw q.raw
    wf     := WfProof.cong p.wf q.wf
    extEqT := Thunk.mk fun () => VM.isExtEqCongStep Z.kind p.extEqT q.extEqT
    hExtEq := thunk_mk_eq <| by
      rw [Z.hKind]
      exact VM.isExtEqCongStep_eq X.raw Y.raw Z.raw f₁.raw f₂.raw g₁.raw g₂.raw p.raw q.raw
        p.hExtEq q.hExtEq
    exprT  := Thunk.mk fun () =>
      VM.compileProofCongStep true X.kind Y.kind Z.kind f₁.shapeT g₁.shapeT
        f₁.exprT f₁.exprF g₁.exprT g₁.exprF p.extEqT q.extEqT p.exprT p.exprF q.exprT q.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind]
      exact VM.compileProofCongStep_eq true X.raw Y.raw Z.raw f₁.raw f₂.raw g₁.raw g₂.raw p.raw q.raw
        f₁.hShape g₁.hShape f₁.hExprT f₁.hExprF g₁.hExprT g₁.hExprF p.hExtEq q.hExtEq
        p.hExprT p.hExprF q.hExprT q.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofCongStep false X.kind Y.kind Z.kind f₁.shapeT g₁.shapeT
        f₁.exprT f₁.exprF g₁.exprT g₁.exprF p.extEqT q.extEqT p.exprT p.exprF q.exprT q.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind]
      exact VM.compileProofCongStep_eq false X.raw Y.raw Z.raw f₁.raw f₂.raw g₁.raw g₂.raw p.raw q.raw
        f₁.hShape g₁.hShape f₁.hExprT f₁.hExprF g₁.hExprT g₁.hExprF p.hExtEq q.hExtEq
        p.hExprT p.hExprF q.hExprT q.hExprF }

def ass {X Y Z U : Ob} (f : Z ⟶ U) (g : Y ⟶ Z) (h : X ⟶ Y) :
    ((f ∘ g) ∘ h) ≅ (f ∘ (g ∘ h)) :=
  { rawT   := Thunk.mk fun () => .ass X.raw Y.raw Z.raw U.raw f.raw g.raw h.raw
    wf     := WfProof.ass f.wf g.wf h.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := Thunk.mk fun () =>
      VM.compileProofAssStep true X.kind Y.kind Z.kind U.kind f.shapeT g.shapeT h.shapeT
        f.exprT f.exprF g.exprT g.exprF h.exprT h.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind, U.hKind]
      exact VM.compileProofAssStep_eq true X.raw Y.raw Z.raw U.raw f.raw g.raw h.raw
        f.hShape g.hShape h.hShape f.hExprT f.hExprF g.hExprT g.hExprF h.hExprT h.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofAssStep false X.kind Y.kind Z.kind U.kind f.shapeT g.shapeT h.shapeT
        f.exprT f.exprF g.exprT g.exprF h.exprT h.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Y.hKind, Z.hKind, U.hKind]
      exact VM.compileProofAssStep_eq false X.raw Y.raw Z.raw U.raw f.raw g.raw h.raw
        f.hShape g.hShape h.hShape f.hExprT f.hExprF g.hExprT g.hExprF h.hExprT h.hExprF }

def leftId {X Y : Ob} (f : X ⟶ Y) : (Mor.id ∘ f) ≅ f :=
  { rawT   := Thunk.mk fun () => .leftId X.raw Y.raw f.raw
    wf     := WfProof.leftId f.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := f.exprT
    hExprT := f.hExprT
    exprF  := f.exprF
    hExprF := f.hExprF }

def rightId {X Y : Ob} (f : X ⟶ Y) : (f ∘ Mor.id) ≅ f :=
  { rawT   := Thunk.mk fun () => .rightId X.raw Y.raw f.raw
    wf     := WfProof.rightId f.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := f.exprT
    hExprT := f.hExprT
    exprF  := f.exprF
    hExprF := f.hExprF }

def term {X : Ob} (f g : X ⟶ Ob.top) : f ≅ g :=
  { rawT   := Thunk.mk fun () => .term X.raw f.raw g.raw
    wf     := WfProof.term f.wf g.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := Thunk.pure (.clam .unit)
    hExprT := rfl
    exprF  := Thunk.pure (.clam .unit)
    hExprF := rfl }

def pi1Pi2 {X Y S : Ob} (f : X ⟶ S) (g : Y ⟶ S) :
    (f ∘ Mor.pi1 f g) ≅ (g ∘ Mor.pi2 f g) :=
  { rawT   := Thunk.mk fun () => .pi1Pi2 X.raw Y.raw S.raw f.raw g.raw
    wf     := WfProof.pi1Pi2 f.wf g.wf
    extEqT := Thunk.pure S.kind.isDiscrete
    hExtEq := thunk_pure_eq <| by rw [S.hKind]; exact VM.obKind_isDiscrete S.raw
    exprT  := Thunk.mk fun () => VM.compileProofPi1Pi2Step true S.kind S.perOpsT g.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [S.hKind]
      exact VM.compileProofPi1Pi2Step_eq true X.raw Y.raw S.raw f.raw g.raw S.hPerOps g.hExprF
    exprF  := Thunk.mk fun () => VM.compileProofPi1Pi2Step false S.kind S.perOpsT g.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [S.hKind]
      exact VM.compileProofPi1Pi2Step_eq false X.raw Y.raw S.raw f.raw g.raw S.hPerOps g.hExprF }

def fib1 {X Y S Z : Ob} (f : X ⟶ S) (g : Y ⟶ S) (u : Z ⟶ X) (v : Z ⟶ Y)
    (p : (f ∘ u) ≅ (g ∘ v)) : (Mor.pi1 f g ∘ Mor.fib f g u v p) ≅ u :=
  { rawT   := Thunk.mk fun () => .fib1 X.raw Y.raw S.raw Z.raw f.raw g.raw u.raw v.raw p.raw
    wf     := WfProof.fib1 f.wf g.wf u.wf v.wf p.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := u.exprT
    hExprT := u.hExprT
    exprF  := u.exprF
    hExprF := u.hExprF }

def fib2 {X Y S Z : Ob} (f : X ⟶ S) (g : Y ⟶ S) (u : Z ⟶ X) (v : Z ⟶ Y)
    (p : (f ∘ u) ≅ (g ∘ v)) : (Mor.pi2 f g ∘ Mor.fib f g u v p) ≅ v :=
  { rawT   := Thunk.mk fun () => .fib2 X.raw Y.raw S.raw Z.raw f.raw g.raw u.raw v.raw p.raw
    wf     := WfProof.fib2 f.wf g.wf u.wf v.wf p.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := v.exprT
    hExprT := v.hExprT
    exprF  := v.exprF
    hExprF := v.hExprF }

def fibUnique {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {a b : Z ⟶ Ob.fib f g}
    (p₁ : (Mor.pi1 f g ∘ a) ≅ (Mor.pi1 f g ∘ b))
    (p₂ : (Mor.pi2 f g ∘ a) ≅ (Mor.pi2 f g ∘ b)) : a ≅ b :=
  { rawT   := Thunk.mk fun () => .fibUnique X.raw Y.raw S.raw Z.raw f.raw g.raw a.raw b.raw p₁.raw p₂.raw
    wf     := WfProof.fibUnique f.wf g.wf a.wf b.wf p₁.wf p₂.wf
    extEqT := Thunk.mk fun () => VM.isExtEqFibUniqueStep S.kind p₁.extEqT p₂.extEqT
    hExtEq := thunk_mk_eq <| by
      rw [S.hKind]
      exact VM.isExtEqFibUniqueStep_eq X.raw Y.raw S.raw Z.raw f.raw g.raw a.raw b.raw p₁.raw p₂.raw
        p₁.hExtEq p₂.hExtEq
    exprT  := Thunk.mk fun () =>
      VM.compileProofFibUniqueStep true S.kind Z.kind a.exprT a.exprF b.exprT b.exprF
        p₁.extEqT p₂.extEqT p₁.exprT p₁.exprF p₂.exprT p₂.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [S.hKind, Z.hKind]
      exact VM.compileProofFibUniqueStep_eq true X.raw Y.raw S.raw Z.raw f.raw g.raw a.raw b.raw
        p₁.raw p₂.raw a.hExprT a.hExprF b.hExprT b.hExprF p₁.hExtEq p₂.hExtEq
        p₁.hExprT p₁.hExprF p₂.hExprT p₂.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofFibUniqueStep false S.kind Z.kind a.exprT a.exprF b.exprT b.exprF
        p₁.extEqT p₂.extEqT p₁.exprT p₁.exprF p₂.exprT p₂.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [S.hKind, Z.hKind]
      exact VM.compileProofFibUniqueStep_eq false X.raw Y.raw S.raw Z.raw f.raw g.raw a.raw b.raw
        p₁.raw p₂.raw a.hExprT a.hExprF b.hExprT b.hExprF p₁.hExtEq p₂.hExtEq
        p₁.hExprT p₁.hExprF p₂.hExprT p₂.hExprF }

def curryEval {X Y Z : Ob} (f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y)
    (q : (Mor.bang (Y ^ₜ X) ∘ (Mor.curry f ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))) ≅
         (Mor.bang X ∘ Mor.pi2 (Mor.bang Z) (Mor.bang X)) := term _ _) :
    (Mor.eval ∘ Mor.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X)
      (Mor.curry f ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))
      (Mor.pi2 (Mor.bang Z) (Mor.bang X)) q) ≅ f :=
  { rawT   := Thunk.mk fun () => .curryEval X.raw Y.raw Z.raw f.raw q.raw
    wf     := WfProof.curryEval X.wf Y.wf Z.wf f.wf q.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := f.exprT
    hExprT := f.hExprT
    exprF  := f.exprF
    hExprF := f.hExprF }

def curryUnique {X Y Z : Ob} (f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y)
    (g : Z ⟶ (Y ^ₜ X))
    (q : (Mor.bang (Y ^ₜ X) ∘ (g ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))) ≅
         (Mor.bang X ∘ Mor.pi2 (Mor.bang Z) (Mor.bang X)) := term _ _)
    (p : (Mor.eval ∘ Mor.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X)
           (g ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))
           (Mor.pi2 (Mor.bang Z) (Mor.bang X)) q) ≅ f) :
    g ≅ Mor.curry f :=
  { rawT   := Thunk.mk fun () => .curryUnique X.raw Y.raw Z.raw f.raw g.raw q.raw p.raw
    wf     := WfProof.curryUnique X.wf Y.wf Z.wf f.wf g.wf q.wf p.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () =>
      VM.compileProofCurryUniqueStep true X.kind Z.kind Z.perOpsT f.exprT f.exprF g.exprT g.exprF p.extEqT p.exprT p.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind, Z.hKind]
      exact VM.compileProofCurryUniqueStep_eq true X.raw Y.raw Z.raw f.raw g.raw q.raw p.raw
        Z.hPerOps f.hExprT f.hExprF g.hExprT g.hExprF p.hExtEq p.hExprT p.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofCurryUniqueStep false X.kind Z.kind Z.perOpsT f.exprT f.exprF g.exprT g.exprF p.extEqT p.exprT p.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind, Z.hKind]
      exact VM.compileProofCurryUniqueStep_eq false X.raw Y.raw Z.raw f.raw g.raw q.raw p.raw
        Z.hPerOps f.hExprT f.hExprF g.hExprT g.hExprF p.hExtEq p.hExprT p.hExprF }

def recZ {X : Ob} (z : Ob.top ⟶ X) (s : X ⟶ X) :
    (Mor.natRec z s ∘ Mor.zero) ≅ z :=
  { rawT   := Thunk.mk fun () => .recZ X.raw z.raw s.raw
    wf     := WfProof.recZ z.wf s.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := z.exprT
    hExprT := z.hExprT
    exprF  := z.exprT
    hExprF := z.hExprT }

def recS {X : Ob} (z : Ob.top ⟶ X) (s : X ⟶ X) :
    (Mor.natRec z s ∘ Mor.suc) ≅ (s ∘ Mor.natRec z s) :=
  { rawT   := Thunk.mk fun () => .recS X.raw z.raw s.raw
    wf     := WfProof.recS z.wf s.wf
    extEqT := Thunk.pure .true
    hExtEq := rfl
    exprT  := Thunk.mk fun () => VM.compileProofRecSStep X.kind z.exprT s.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileProofRecSStep_eq true X.raw z.raw s.raw z.hExprT s.hExprT
    exprF  := Thunk.mk fun () => VM.compileProofRecSStep X.kind z.exprT s.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileProofRecSStep_eq false X.raw z.raw s.raw z.hExprT s.hExprT }

def recUnique {X : Ob} (z : Ob.top ⟶ X) (s : X ⟶ X) (f : Ob.nat ⟶ X)
    (pz : (f ∘ Mor.zero) ≅ z) (ps : (f ∘ Mor.suc) ≅ (s ∘ f)) :
    f ≅ Mor.natRec z s :=
  { rawT   := Thunk.mk fun () => .recUnique X.raw z.raw s.raw f.raw pz.raw ps.raw
    wf     := WfProof.recUnique z.wf s.wf f.wf pz.wf ps.wf
    extEqT := Thunk.pure X.kind.isDiscrete
    hExtEq := thunk_pure_eq <| by rw [X.hKind]; exact VM.obKind_isDiscrete X.raw
    exprT  := Thunk.mk fun () =>
      VM.compileProofRecUniqueStep X.kind X.perOpsT s.exprF f.exprT pz.exprT ps.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileProofRecUniqueStep_eq true X.raw z.raw s.raw f.raw pz.raw ps.raw
        X.hPerOps s.hExprF f.hExprT pz.hExprT ps.hExprT
    exprF  := Thunk.mk fun () =>
      VM.compileProofRecUniqueStep X.kind X.perOpsT s.exprF f.exprT pz.exprT ps.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [X.hKind]
      exact VM.compileProofRecUniqueStep_eq false X.raw z.raw s.raw f.raw pz.raw ps.raw
        X.hPerOps s.hExprF f.hExprT pz.hExprT ps.hExprT }

def chiComm {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (Mor.chi mono ∘ f) ≅ (Mor.true ∘ Mor.bang X) :=
  { rawT   := Thunk.mk fun () => .chiComm X.raw Y.raw f.raw mono.raw
    wf     := WfProof.chiComm f.wf mono.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () => VM.compileProofChiCommStep X.perOpsT f.exprT
    hExprT := thunk_mk_strip_eq (VM.compileProofChiCommStep_eq true X.raw Y.raw f.raw mono.raw X.hPerOps f.hExprT)
    exprF  := Thunk.mk fun () => VM.compileProofChiCommStep X.perOpsT f.exprT
    hExprF := thunk_mk_strip_eq (VM.compileProofChiCommStep_eq false X.raw Y.raw f.raw mono.raw X.hPerOps f.hExprT) }

def omegaFactor {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (f ∘ Mor.omega mono) ≅ Mor.pi1 (Mor.chi mono) Mor.true :=
  { rawT   := Thunk.mk fun () => .omegaFactor X.raw Y.raw f.raw mono.raw
    wf     := WfProof.omegaFactor f.wf mono.wf
    extEqT := Thunk.pure Y.kind.isDiscrete
    hExtEq := thunk_pure_eq <| by rw [Y.hKind]; exact VM.obKind_isDiscrete Y.raw
    exprT  := Thunk.mk fun () => VM.compileProofOmegaFactorStep true Y.kind Y.perOpsT
    hExprT := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileProofOmegaFactorStep_eq true X.raw Y.raw f.raw mono.raw Y.hPerOps
    exprF  := Thunk.mk fun () => VM.compileProofOmegaFactorStep false Y.kind Y.perOpsT
    hExprF := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileProofOmegaFactorStep_eq false X.raw Y.raw f.raw mono.raw Y.hPerOps }

def chiUnique {Y : Ob} {f g : Y ⟶ Ob.omega}
    (u : Ob.fib f Mor.true ⟶ Ob.fib g Mor.true)
    (v : Ob.fib g Mor.true ⟶ Ob.fib f Mor.true)
    (p₁ : (Mor.pi1 g Mor.true ∘ u) ≅ Mor.pi1 f Mor.true)
    (p₂ : (Mor.pi1 f Mor.true ∘ v) ≅ Mor.pi1 g Mor.true) : f ≅ g :=
  { rawT   := Thunk.mk fun () => .chiUnique Y.raw f.raw g.raw u.raw v.raw p₁.raw p₂.raw
    wf     := WfProof.chiUnique f.wf g.wf u.wf v.wf p₁.wf p₂.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () =>
      VM.compileProofChiUniqueStep true Y.kind Y.perOpsT f.exprF g.exprF u.exprT v.exprT
        p₁.extEqT p₂.extEqT p₁.exprT p₂.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileProofChiUniqueStep_eq true Y.raw f.raw g.raw u.raw v.raw p₁.raw p₂.raw
        Y.hPerOps f.hExprF g.hExprF u.hExprT v.hExprT p₁.hExtEq p₂.hExtEq p₁.hExprT p₂.hExprT
    exprF  := Thunk.mk fun () =>
      VM.compileProofChiUniqueStep false Y.kind Y.perOpsT f.exprF g.exprF u.exprT v.exprT
        p₁.extEqT p₂.extEqT p₁.exprT p₂.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [Y.hKind]
      exact VM.compileProofChiUniqueStep_eq false Y.raw f.raw g.raw u.raw v.raw p₁.raw p₂.raw
        Y.hPerOps f.hExprF g.hExprF u.hExprT v.hExprT p₁.hExtEq p₂.hExtEq p₁.hExprT p₂.hExprT }

def imIntro {E B : Ob} (p : E ⟶ B) : (Mor.im p ∘ p) ≅ (Mor.true ∘ Mor.bang E) :=
  { rawT   := Thunk.mk fun () => .imIntro E.raw B.raw p.raw
    wf     := WfProof.imIntro p.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () => VM.compileProofImIntroStep true E.kind E.perOpsT p.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [E.hKind]
      exact VM.compileProofImIntroStep_eq true E.raw B.raw p.raw E.hPerOps p.hExprT
    exprF  := Thunk.mk fun () => VM.compileProofImIntroStep false E.kind E.perOpsT p.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [E.hKind]
      exact VM.compileProofImIntroStep_eq false E.raw B.raw p.raw E.hPerOps p.hExprT }

def imElim {E B : Ob} (p : E ⟶ B) (ψ : B ⟶ Ob.omega)
    (h : (ψ ∘ p) ≅ (Mor.true ∘ Mor.bang E)) :
    (ψ ∘ Mor.pi1 (Mor.im p) Mor.true) ≅
      (Mor.true ∘ Mor.bang (Ob.fib (Mor.im p) Mor.true)) :=
  { rawT   := Thunk.mk fun () => .imElim E.raw B.raw p.raw ψ.raw h.raw
    wf     := WfProof.imElim p.wf ψ.wf h.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () => VM.compileProofImElimStep ψ.exprF h.exprT
    hExprT := thunk_mk_strip_eq (VM.compileProofImElimStep_eq true E.raw B.raw p.raw ψ.raw h.raw ψ.hExprF h.hExprT)
    exprF  := Thunk.mk fun () => VM.compileProofImElimStep ψ.exprF h.exprT
    hExprF := thunk_mk_strip_eq (VM.compileProofImElimStep_eq false E.raw B.raw p.raw ψ.raw h.raw ψ.hExprF h.hExprT) }

def imElimParam {P E B : Ob} (p : E ⟶ B)
    (ρ : Ob.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true)) ⟶ Ob.omega)
    (h : (ρ ∘ Mor.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true))
            (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang E))
            (Mor.fib (Mor.im p) Mor.true p (Mor.bang E) (Proof.imIntro p) ∘
             Mor.pi2 (Mor.bang P) (Mor.bang E))
            (Proof.term _ _)) ≅
         (Mor.true ∘ Mor.bang (Ob.fib (Mor.bang P) (Mor.bang E)))) :
    ρ ≅ (Mor.true ∘ Mor.bang (Ob.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true)))) :=
  { rawT   := Thunk.mk fun () => .imElimParam P.raw E.raw B.raw p.raw ρ.raw h.raw
    wf     := WfProof.imElimParam P.wf p.wf ρ.wf h.wf
    extEqT := Thunk.pure .false
    hExtEq := rfl
    exprT  := Thunk.mk fun () => VM.compileProofImElimParamStep P.perOpsT E.perOpsT p.exprT ρ.exprF h.exprT
    hExprT := thunk_mk_strip_eq (VM.compileProofImElimParamStep_eq true P.raw E.raw B.raw p.raw ρ.raw h.raw
      P.hPerOps E.hPerOps p.hExprT ρ.hExprF h.hExprT)
    exprF  := Thunk.mk fun () => VM.compileProofImElimParamStep P.perOpsT E.perOpsT p.exprT ρ.exprF h.exprT
    hExprF := thunk_mk_strip_eq (VM.compileProofImElimParamStep_eq false P.raw E.raw B.raw p.raw ρ.raw h.raw
      P.hPerOps E.hPerOps p.hExprT ρ.hExprF h.hExprT) }

def diagElim {Γ X : Ob}
    (mono : Mor.pi1 (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))
                    (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _)) ≅
            Mor.pi2 (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))
                    (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _)))
    (t u : Γ ⟶ X)
    (h : (Mor.chi mono ∘ Mor.fib (Mor.bang X) (Mor.bang X) t u (Proof.term _ _)) ≅ (Mor.true ∘ Mor.bang Γ)) :
    t ≅ u :=
  { rawT   := Thunk.mk fun () => .diagElim Γ.raw X.raw mono.raw t.raw u.raw h.raw
    wf     := WfProof.diagElim Γ.wf X.wf mono.wf t.wf u.wf h.wf
    extEqT := Thunk.pure X.kind.isDiscrete
    hExtEq := thunk_pure_eq <| by
      rw [X.hKind]
      exact VM.obKind_isDiscrete X.raw
    exprT  := Thunk.mk fun () =>
      VM.compileProofDiagElimStep true Γ.kind X.kind Γ.perOpsT X.perOpsT t.exprT t.exprF u.exprT u.exprF h.exprT
    hExprT := thunk_mk_strip_eq <| by
      rw [Γ.hKind, X.hKind]
      exact VM.compileProofDiagElimStep_eq true Γ.raw X.raw mono.raw t.raw u.raw h.raw
        Γ.hPerOps X.hPerOps t.hExprT t.hExprF u.hExprT u.hExprF h.hExprT
    exprF  := Thunk.mk fun () =>
      VM.compileProofDiagElimStep false Γ.kind X.kind Γ.perOpsT X.perOpsT t.exprT t.exprF u.exprT u.exprF h.exprT
    hExprF := thunk_mk_strip_eq <| by
      rw [Γ.hKind, X.hKind]
      exact VM.compileProofDiagElimStep_eq false Γ.raw X.raw mono.raw t.raw u.raw h.raw
        Γ.hPerOps X.hPerOps t.hExprT t.hExprF u.hExprT u.hExprF h.hExprT }

end Proof

def Mor.imDescParam {P E B Z : Ob} (p : E ⟶ B)
    (f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z)
    (hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))) :
    Ob.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true)) ⟶ Z :=
  { rawT   := Thunk.mk fun () => .imDescParam P.raw E.raw B.raw Z.raw p.raw f.raw hResp.raw
    wf     := WfMor.imDescParam P.wf Z.wf p.wf f.wf hResp.wf
    shapeT := Thunk.pure .other
    hShape := rfl
    exprT  := Thunk.mk fun () =>
      VM.compileMorImDescParamStep Bool.true P.kind Z.kind P.perOpsT B.perOpsT Z.perOpsT f.exprT hResp.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [P.hKind, Z.hKind]
      exact VM.compileMorImDescParamStep_eq Bool.true P.raw E.raw B.raw Z.raw p.raw f.raw hResp.raw
        P.hPerOps B.hPerOps Z.hPerOps f.hExprT hResp.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileMorImDescParamStep Bool.false P.kind Z.kind P.perOpsT B.perOpsT Z.perOpsT f.exprT hResp.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [P.hKind, Z.hKind]
      exact VM.compileMorImDescParamStep_eq Bool.false P.raw E.raw B.raw Z.raw p.raw f.raw hResp.raw
        P.hPerOps B.hPerOps Z.hPerOps f.hExprT hResp.hExprF }

def Proof.imDescParamBeta {P E B Z : Ob} (p : E ⟶ B)
    (f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z)
    (hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))) :
    (Mor.imDescParam p f hResp ∘
      Mor.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true))
        (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang E))
        (Mor.fib (Mor.im p) Mor.true p (Mor.bang E) (Proof.imIntro p) ∘
         Mor.pi2 (Mor.bang P) (Mor.bang E))
        (Proof.term _ _)) ≅ f :=
  { rawT   := Thunk.mk fun () => .imDescParamBeta P.raw E.raw B.raw Z.raw p.raw f.raw hResp.raw
    wf     := WfProof.imDescParamBeta P.wf Z.wf p.wf f.wf hResp.wf
    extEqT := Thunk.pure Z.kind.isDiscrete
    hExtEq := thunk_pure_eq <| by
      rw [Z.hKind]
      exact VM.obKind_isDiscrete Z.raw
    exprT  := Thunk.mk fun () =>
      VM.compileProofImDescParamBetaStep true Z.kind P.perOpsT E.perOpsT B.perOpsT Z.perOpsT
        p.exprT p.exprF f.exprT f.exprF hResp.exprT hResp.exprF
    hExprT := thunk_mk_strip_eq <| by
      rw [Z.hKind]
      exact VM.compileProofImDescParamBetaStep_eq true P.raw E.raw B.raw Z.raw p.raw f.raw hResp.raw
        P.hPerOps E.hPerOps B.hPerOps Z.hPerOps p.hExprT p.hExprF f.hExprT f.hExprF hResp.hExprT hResp.hExprF
    exprF  := Thunk.mk fun () =>
      VM.compileProofImDescParamBetaStep false Z.kind P.perOpsT E.perOpsT B.perOpsT Z.perOpsT
        p.exprT p.exprF f.exprT f.exprF hResp.exprT hResp.exprF
    hExprF := thunk_mk_strip_eq <| by
      rw [Z.hKind]
      exact VM.compileProofImDescParamBetaStep_eq false P.raw E.raw B.raw Z.raw p.raw f.raw hResp.raw
        P.hPerOps E.hPerOps B.hPerOps Z.hPerOps p.hExprT p.hExprF f.hExprT f.hExprF hResp.hExprT hResp.hExprF }

def Ob.isPure (X : Ob) : Bool := X.raw.isPure
def Mor.isPure {X Y : Ob} (f : X ⟶ Y) : Bool := f.raw.isPure
def Proof.isPure {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g) : Bool := p.raw.isPure

theorem Mor.delay_isPure {X Y : Ob} {f : Unit → (X ⟶ Y)} (hf : (f ()).isPure = Bool.true) :
    (Mor.delay f).isPure = Bool.true := hf

theorem Proof.delay_isPure {X Y : Ob} {f g : X ⟶ Y} {p : Unit → (f ≅ g)} (hp : (p ()).isPure = Bool.true) :
    (Proof.delay p).isPure = Bool.true := hp

theorem Mor.delay_isPure_elim {X Y : Ob} {f : Unit → (X ⟶ Y)} (hf : (Mor.delay f).isPure = Bool.true) :
    (f ()).isPure = Bool.true := hf

theorem Proof.delay_isPure_elim {X Y : Ob} {f g : X ⟶ Y} {p : Unit → (f ≅ g)} (hp : (Proof.delay p).isPure = Bool.true) :
    (p ()).isPure = Bool.true := hp

theorem Mor.delayOther_isPure {X Y : Ob} {f : Unit → (X ⟶ Y)} {hS : (f ()).shape = .other}
    (hf : (f ()).isPure = Bool.true) : (Mor.delayOther f hS).isPure = Bool.true := hf

theorem Mor.delayOther_isPure_elim {X Y : Ob} {f : Unit → (X ⟶ Y)} {hS : (f ()).shape = .other}
    (hf : (Mor.delayOther f hS).isPure = Bool.true) : (f ()).isPure = Bool.true := hf

theorem Proof.delayFalse_isPure {X Y : Ob} {f g : X ⟶ Y} {p : Unit → (f ≅ g)}
    {hE : (p ()).extEq = false} (hp : (p ()).isPure = Bool.true) :
    (Proof.delayFalse p hE).isPure = Bool.true := hp

theorem Proof.delayFalse_isPure_elim {X Y : Ob} {f g : X ⟶ Y} {p : Unit → (f ≅ g)}
    {hE : (p ()).extEq = false} (hp : (Proof.delayFalse p hE).isPure = Bool.true) :
    (p ()).isPure = Bool.true := hp

theorem Ob.top_isPure : Ob.top.isPure = true := rfl
theorem Ob.nat_isPure : Ob.nat.isPure = true := rfl
theorem Ob.omega_isPure : Ob.omega.isPure = true := rfl

private theorem wfMor_endpoints_isPure :
    ∀ {m : RawMor} {X Y : RawOb}, WfMor m X Y → m.isPure = true →
      X.isPure = true ∧ Y.isPure = true
  | _, _, _, .id _, h => ⟨h, h⟩
  | _, _, _, .comp _ _, h =>
    ⟨bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))),
     bool_and_right' (bool_and_left' (bool_and_left' h))⟩
  | _, _, _, .bang _, h => ⟨h, rfl⟩
  | _, _, _, .pi1 _ _, h =>
    ⟨h, bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))⟩
  | _, _, _, .pi2 _ _, h =>
    ⟨h, bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h)))⟩
  | _, _, _, .fib _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let h6 := bool_and_left' h5
    let h7 := bool_and_left' h6
    let h8 := bool_and_left' h7
    let hX := h8
    let hY := bool_and_right' h7
    let hS := bool_and_right' h6
    let hZ := bool_and_right' h5
    let hf := bool_and_right' h4
    let hg := bool_and_right' h3
    ⟨hZ, bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hf) hg⟩
  | _, _, _, .eval _ _, h =>
    let hX := bool_and_left' h
    let hY := bool_and_right' h
    let hexp := bool_and_intro' hY hX
    ⟨bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hexp hX) rfl) hexp) hX, hY⟩
  | _, _, _, .curry _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let hX := bool_and_left' h2
    let hY := bool_and_right' h2
    let hZ := bool_and_right' h1
    ⟨hZ, bool_and_intro' hY hX⟩
  | _, _, _, .zero, _ => ⟨rfl, rfl⟩
  | _, _, _, .suc, _ => ⟨rfl, rfl⟩
  | _, _, _, .natRec _ _, h => ⟨rfl, bool_and_left' (bool_and_left' h)⟩
  | _, _, _, .true, _ => ⟨rfl, rfl⟩
  | _, _, _, .chi _ _, h =>
    ⟨bool_and_right' (bool_and_left' (bool_and_left' h)), rfl⟩
  | _, _, _, .omega _ _, h =>
    let hX := bool_and_left' (bool_and_left' (bool_and_left' h))
    let hY := bool_and_right' (bool_and_left' (bool_and_left' h))
    ⟨bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY rfl) rfl) h) rfl, hX⟩
  | _, _, _, .im _, h =>
    ⟨bool_and_right' (bool_and_left' h), rfl⟩
  | _, _, _, .imDescParam _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let hP := bool_and_left' h5
    let hE := bool_and_right' h5
    let hB := bool_and_right' h4
    let hZ := bool_and_right' h3
    let hp := bool_and_right' h2
    let him := bool_and_intro' (bool_and_intro' hE hB) hp
    let hI := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) him) rfl
    ⟨bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hP hI) rfl) hP) hI, hZ⟩

private theorem wfProof_endpoints_isPure :
    ∀ {p : RawProof} {X Y : RawOb} {f g : RawMor}, WfProof p X Y f g → p.isPure = true →
      X.isPure = true ∧ Y.isPure = true ∧ f.isPure = true ∧ g.isPure = true
  | _, _, _, _, _, .refl _, h =>
    let hX := bool_and_left' (bool_and_left' h)
    let hY := bool_and_right' (bool_and_left' h)
    let hf := bool_and_right' h
    ⟨hX, hY, hf, hf⟩
  | _, _, _, _, _, .sym _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let hX := bool_and_left' h3
    let hY := bool_and_right' h3
    let hf := bool_and_right' h2
    let hg := bool_and_right' h1
    ⟨hX, hY, hg, hf⟩
  | _, _, _, _, _, .trans _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let hX := bool_and_left' h5
    let hY := bool_and_right' h5
    let hf := bool_and_right' h4
    let hh := bool_and_right' h2
    ⟨hX, hY, hf, hh⟩
  | _, _, _, _, _, .cong _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let h6 := bool_and_left' h5
    let h7 := bool_and_left' h6
    let hX := bool_and_left' h7
    let hY := bool_and_right' h7
    let hZ := bool_and_right' h6
    let hf₁ := bool_and_right' h5
    let hf₂ := bool_and_right' h4
    let hg₁ := bool_and_right' h3
    let hg₂ := bool_and_right' h2
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hf₁) hg₁
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hf₂) hg₂
    ⟨hX, hZ, hlhs, hrhs⟩
  | _, _, _, _, _, .ass _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let hX := bool_and_left' h5
    let hY := bool_and_right' h5
    let hZ := bool_and_right' h4
    let hU := bool_and_right' h3
    let hf := bool_and_right' h2
    let hg := bool_and_right' h1
    let hh := bool_and_right' h
    let hfg := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY hZ) hU) hf) hg
    let hgh := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hg) hh
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hU) hfg) hh
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hZ) hU) hf) hgh
    ⟨hX, hU, hlhs, hrhs⟩
  | _, _, _, _, _, .leftId _, h =>
    let hX := bool_and_left' (bool_and_left' h)
    let hY := bool_and_right' (bool_and_left' h)
    let hf := bool_and_right' h
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hY) hY) hf
    ⟨hX, hY, hlhs, hf⟩
  | _, _, _, _, _, .rightId _, h =>
    let hX := bool_and_left' (bool_and_left' h)
    let hY := bool_and_right' (bool_and_left' h)
    let hf := bool_and_right' h
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hX) hY) hf) hX
    ⟨hX, hY, hlhs, hf⟩
  | _, _, _, _, _, .term _ _, h =>
    let hX := bool_and_left' (bool_and_left' h)
    let hf := bool_and_right' (bool_and_left' h)
    let hg := bool_and_right' h
    ⟨hX, rfl, hf, hg⟩
  | _, _, _, _, _, .pi1Pi2 _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let hX := bool_and_left' h3
    let hY := bool_and_right' h3
    let hS := bool_and_right' h2
    let hf := bool_and_right' h1
    let hg := bool_and_right' h
    let hfib := h
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hfib hX) hS) hf) hfib
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hfib hY) hS) hg) hfib
    ⟨hfib, hS, hlhs, hrhs⟩
  | _, _, _, _, _, .fib1 _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let h6 := bool_and_left' h5
    let h7 := bool_and_left' h6
    let hX := bool_and_left' h7
    let hY := bool_and_right' h7
    let hS := bool_and_right' h6
    let hZ := bool_and_right' h5
    let hf := bool_and_right' h4
    let hg := bool_and_right' h3
    let hu := bool_and_right' h2
    let hfibOb := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hf) hg
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hfibOb) hX) hfibOb) h
    ⟨hZ, hX, hlhs, hu⟩
  | _, _, _, _, _, .fib2 _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let h6 := bool_and_left' h5
    let h7 := bool_and_left' h6
    let hX := bool_and_left' h7
    let hY := bool_and_right' h7
    let hS := bool_and_right' h6
    let hZ := bool_and_right' h5
    let hf := bool_and_right' h4
    let hg := bool_and_right' h3
    let hv := bool_and_right' h1
    let hfibOb := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hf) hg
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hfibOb) hY) hfibOb) h
    ⟨hZ, hY, hlhs, hv⟩
  | _, _, _, _, _, .fibUnique _ _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let h6 := bool_and_left' h5
    let h7 := bool_and_left' h6
    let h8 := bool_and_left' h7
    let hX := bool_and_left' h8
    let hY := bool_and_right' h8
    let hS := bool_and_right' h7
    let hZ := bool_and_right' h6
    let hf := bool_and_right' h5
    let hg := bool_and_right' h4
    let ha := bool_and_right' h3
    let hb := bool_and_right' h2
    let hfibOb := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hS) hf) hg
    ⟨hZ, hfibOb, ha, hb⟩
  | _, _, _, _, _, .curryEval _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let hX := bool_and_left' h3
    let hY := bool_and_right' h3
    let hZ := bool_and_right' h2
    let hf := bool_and_right' h1
    let hq := bool_and_right' h
    let hexp := bool_and_intro' hY hX
    let hdom := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZ hX) rfl) hZ) hX
    let hmid := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hexp hX) rfl) hexp) hX
    let hev := bool_and_intro' hX hY
    let hcur := bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hf
    let hu := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hdom hZ) hexp) hcur) hdom
    let hpair := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hexp hX) rfl) hdom) hexp) hX) hu) hdom) hq
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hdom hmid) hY) hev) hpair
    ⟨hdom, hY, hlhs, hf⟩
  | _, _, _, _, _, .curryUnique _ _ _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let hX := bool_and_left' h5
    let hY := bool_and_right' h5
    let hZ := bool_and_right' h4
    let hf := bool_and_right' h3
    let hg := bool_and_right' h2
    let hexp := bool_and_intro' hY hX
    let hcur := bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) hZ) hf
    ⟨hZ, hexp, hg, hcur⟩
  | _, _, _, _, _, .recZ _ _, h =>
    let hX := bool_and_left' (bool_and_left' h)
    let hz := bool_and_right' (bool_and_left' h)
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl rfl) hX) h) rfl
    ⟨rfl, hX, hlhs, hz⟩
  | _, _, _, _, _, .recS _ _, h =>
    let hX := bool_and_left' (bool_and_left' h)
    let hs := bool_and_right' h
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl rfl) hX) h) rfl
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hX) hX) hs) h
    ⟨rfl, hX, hlhs, hrhs⟩
  | _, _, _, _, _, .recUnique _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let hX := bool_and_left' h4
    let hz := bool_and_right' h4
    let hs := bool_and_right' h3
    let hf := bool_and_right' h2
    let hrec := bool_and_intro' (bool_and_intro' hX hz) hs
    ⟨rfl, hX, hf, hrec⟩
  | _, _, _, _, _, .chiComm _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let hX := bool_and_left' h2
    let hY := bool_and_right' h2
    let hf := bool_and_right' h1
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX hY) rfl) h) hf
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX rfl) rfl) rfl) hX
    ⟨hX, rfl, hlhs, hrhs⟩
  | _, _, _, _, _, .omegaFactor _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let hX := bool_and_left' h2
    let hY := bool_and_right' h2
    let hf := bool_and_right' h1
    let hdom := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hY rfl) rfl) h) rfl
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hdom hX) hY) hf) h
    ⟨hdom, hY, hlhs, hdom⟩
  | _, _, _, _, _, .chiUnique _ _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let hY := bool_and_left' h5
    let hf := bool_and_right' h5
    let hg := bool_and_right' h4
    ⟨hY, rfl, hf, hg⟩
  | _, _, _, _, _, .imIntro _, h =>
    let hE := bool_and_left' (bool_and_left' h)
    let hB := bool_and_right' (bool_and_left' h)
    let hp := bool_and_right' h
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hE hB) rfl) h) hp
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hE rfl) rfl) rfl) hE
    ⟨hE, rfl, hlhs, hrhs⟩
  | _, _, _, _, _, .imElim _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let hE := bool_and_left' h3
    let hB := bool_and_right' h3
    let hp := bool_and_right' h2
    let hψ := bool_and_right' h1
    let him := bool_and_intro' (bool_and_intro' hE hB) hp
    let hdom := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) him) rfl
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hdom hB) rfl) hψ) hdom
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hdom rfl) rfl) rfl) hdom
    ⟨hdom, rfl, hlhs, hrhs⟩
  | _, _, _, _, _, .imElimParam _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let hP := bool_and_left' h4
    let hE := bool_and_right' h4
    let hB := bool_and_right' h3
    let hp := bool_and_right' h2
    let hρ := bool_and_right' h1
    let him := bool_and_intro' (bool_and_intro' hE hB) hp
    let hI := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) him) rfl
    let hdom := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hP hI) rfl) hP) hI
    let hrhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hdom rfl) rfl) rfl) hdom
    ⟨hdom, rfl, hρ, hrhs⟩
  | _, _, _, _, _, .imDescParamBeta _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let h5 := bool_and_left' h4
    let hP := bool_and_left' h5
    let hE := bool_and_right' h5
    let hB := bool_and_right' h4
    let hZ := bool_and_right' h3
    let hp := bool_and_right' h2
    let hf := bool_and_right' h1
    let hProd := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hP hE) rfl) hP) hE
    let him := bool_and_intro' (bool_and_intro' hE hB) hp
    let hI := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) him) rfl
    let hPImg := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hP hI) rfl) hP) hI
    let hImLift := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hB rfl) rfl) hE) him) rfl) hp) hE) him
    let hU1 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hProd hP) hP) hP) hProd
    let hV1 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hProd hE) hI) hImLift) hProd
    let hBU1 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hProd hP) rfl) hP) hU1
    let hBV1 := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hProd hI) rfl) hI) hV1
    let hTerm := bool_and_intro' (bool_and_intro' hProd hBU1) hBV1
    let hMap := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hP hI) rfl) hProd) hP) hI) hU1) hV1) hTerm
    let hlhs := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hProd hPImg) hZ) h) hMap
    ⟨hProd, hZ, hlhs, hf⟩
  | _, _, _, _, _, .diagElim _ _ _ _ _ _, h =>
    let h1 := bool_and_left' h
    let h2 := bool_and_left' h1
    let h3 := bool_and_left' h2
    let h4 := bool_and_left' h3
    let hΓ := bool_and_left' h4
    let hX := bool_and_right' h4
    let ht := bool_and_right' h2
    let hu := bool_and_right' h1
    ⟨hΓ, hX, ht, hu⟩
  | _, _, _, _, _, .acNat _ _, h => Bool.noConfusion h

theorem Ob.dom_isPure_of_mor {X Y : Ob} {f : X ⟶ Y} (hf : f.isPure = true) :
    X.isPure = true :=
  (wfMor_endpoints_isPure f.wf hf).1

theorem Ob.cod_isPure_of_mor {X Y : Ob} {f : X ⟶ Y} (hf : f.isPure = true) :
    Y.isPure = true :=
  (wfMor_endpoints_isPure f.wf hf).2

theorem Proof.dom_isPure {X Y : Ob} {f g : X ⟶ Y} {p : f ≅ g} (hp : p.isPure = true) :
    X.isPure = true :=
  (wfProof_endpoints_isPure p.wf hp).1

theorem Proof.cod_isPure {X Y : Ob} {f g : X ⟶ Y} {p : f ≅ g} (hp : p.isPure = true) :
    Y.isPure = true :=
  (wfProof_endpoints_isPure p.wf hp).2.1

theorem Proof.lhs_isPure {X Y : Ob} {f g : X ⟶ Y} {p : f ≅ g} (hp : p.isPure = true) :
    f.isPure = true :=
  (wfProof_endpoints_isPure p.wf hp).2.2.1

theorem Proof.rhs_isPure {X Y : Ob} {f g : X ⟶ Y} {p : f ≅ g} (hp : p.isPure = true) :
    g.isPure = true :=
  (wfProof_endpoints_isPure p.wf hp).2.2.2

theorem Ob.fib_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (hf : f.isPure = true) (hg : g.isPure = true) : (Ob.fib f g).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.dom_isPure_of_mor hg))
        (Ob.cod_isPure_of_mor hf))
      hf)
    hg

theorem Ob.exp_isPure {Y X : Ob} (hy : Y.isPure = true) (hx : X.isPure = true) :
    (Y ^ₜ X).isPure = true :=
  bool_and_intro' hy hx

theorem Mor.id_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (Mor.id (X := X)).isPure = Bool.true :=
  hx

theorem Mor.comp_isPure {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (f ∘ g).isPure = Bool.true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hg) (Ob.cod_isPure_of_mor hg))
        (Ob.cod_isPure_of_mor hf))
      hf)
    hg

theorem Mor.bang_isPure {X : Ob} (hx : X.isPure = Bool.true) :
    (Mor.bang X).isPure = Bool.true :=
  hx

theorem Mor.pi1_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (Mor.pi1 f g).isPure = Bool.true :=
  Ob.fib_isPure hf hg

theorem Mor.pi2_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true) :
    (Mor.pi2 f g).isPure = Bool.true :=
  Ob.fib_isPure hf hg

theorem Mor.fib_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (hf : f.isPure = Bool.true) (hg : g.isPure = Bool.true)
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (Mor.fib f g u v p).isPure = Bool.true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro'
            (bool_and_intro'
              (bool_and_intro'
                (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.dom_isPure_of_mor hg))
                (Ob.cod_isPure_of_mor hf))
              (Ob.dom_isPure_of_mor hu))
            hf)
          hg)
        hu)
      hv)
    hp

theorem Mor.eval_isPure {X Y : Ob} (hx : X.isPure = Bool.true) (hy : Y.isPure = Bool.true) :
    (Mor.eval (X := X) (Y := Y)).isPure = Bool.true :=
  bool_and_intro' hx hy

theorem Mor.curry_isPure {X Y Z : Ob} {f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y}
    (hf : f.isPure = Bool.true) : (Mor.curry f).isPure = Bool.true :=
  let hdom : (Z.isPure && X.isPure && Bool.true && Z.isPure && X.isPure) = Bool.true :=
    Ob.dom_isPure_of_mor hf
  let hX := bool_and_right' hdom
  let hZ := bool_and_right' (bool_and_left' hdom)
  bool_and_intro' (bool_and_intro' (bool_and_intro' hX (Ob.cod_isPure_of_mor hf)) hZ) hf

theorem Mor.zero_isPure : Mor.zero.isPure = Bool.true := rfl
theorem Mor.suc_isPure : Mor.suc.isPure = Bool.true := rfl

theorem Mor.natRec_isPure {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X}
    (hz : z.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (Mor.natRec z s).isPure = Bool.true :=
  bool_and_intro' (bool_and_intro' (Ob.cod_isPure_of_mor hz) hz) hs

theorem Mor.true_isPure : Mor.true.isPure = Bool.true := rfl

theorem Mor.chi_isPure {X Y : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    (hf : f.isPure = Bool.true) (hm : mono.isPure = Bool.true) :
    (Mor.chi mono).isPure = Bool.true :=
  bool_and_intro'
    (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.cod_isPure_of_mor hf)) hf)
    hm

theorem Mor.omega_isPure {X Y : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    (hf : f.isPure = Bool.true) (hm : mono.isPure = Bool.true) :
    (Mor.omega mono).isPure = Bool.true :=
  bool_and_intro'
    (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.cod_isPure_of_mor hf)) hf)
    hm

theorem Mor.im_isPure {E B : Ob} {p : E ⟶ B} (hp : p.isPure = Bool.true) :
    (Mor.im p).isPure = Bool.true :=
  bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hp) (Ob.cod_isPure_of_mor hp)) hp

theorem Mor.imDescParam_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z}
    {hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))}
    (hp : p.isPure = Bool.true) (hf : f.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (Mor.imDescParam p f hResp).isPure = Bool.true :=
  let hDom := Ob.dom_isPure_of_mor hf
  let hP := bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' hDom)))
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro' (bool_and_intro' hP (Ob.dom_isPure_of_mor hp)) (Ob.cod_isPure_of_mor hp))
          (Ob.cod_isPure_of_mor hf))
        hp)
      hf)
    hh

theorem Proof.refl_isPure {X Y : Ob} {f : X ⟶ Y} (hf : f.isPure = true) :
    (Proof.refl f).isPure = true :=
  bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.cod_isPure_of_mor hf)) hf

theorem Proof.sym_isPure {X Y : Ob} {f g : X ⟶ Y} {p : f ≅ g} (hp : p.isPure = true) :
    (Proof.sym p).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro' (bool_and_intro' (Proof.dom_isPure hp) (Proof.cod_isPure hp))
        (Proof.lhs_isPure hp))
      (Proof.rhs_isPure hp))
    hp

theorem Proof.trans_isPure {X Y : Ob} {f g h : X ⟶ Y} {p : f ≅ g} {q : g ≅ h}
    (hp : p.isPure = true) (hq : q.isPure = true) : (Proof.trans p q).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro' (bool_and_intro' (Proof.dom_isPure hp) (Proof.cod_isPure hp))
            (Proof.lhs_isPure hp))
          (Proof.rhs_isPure hp))
        (Proof.rhs_isPure hq))
      hp)
    hq

theorem Proof.cong_isPure {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Y}
    {p : f₁ ≅ f₂} {q : g₁ ≅ g₂} (hp : p.isPure = true) (hq : q.isPure = true) :
    (Proof.cong p q).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro'
            (bool_and_intro'
              (bool_and_intro' (bool_and_intro' (Proof.dom_isPure hq) (Proof.cod_isPure hq))
                (Proof.cod_isPure hp))
              (Proof.lhs_isPure hp))
            (Proof.rhs_isPure hp))
          (Proof.lhs_isPure hq))
        (Proof.rhs_isPure hq))
      hp)
    hq

theorem Proof.ass_isPure {X Y Z U : Ob} {f : Z ⟶ U} {g : Y ⟶ Z} {h : X ⟶ Y}
    (hf : f.isPure = true) (hg : g.isPure = true) (hh : h.isPure = true) :
    (Proof.ass f g h).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro'
            (bool_and_intro' (Ob.dom_isPure_of_mor hh) (Ob.dom_isPure_of_mor hg))
            (Ob.dom_isPure_of_mor hf))
          (Ob.cod_isPure_of_mor hf))
        hf)
      hg)
    hh

theorem Proof.leftId_isPure {X Y : Ob} {f : X ⟶ Y} (hf : f.isPure = true) :
    (Proof.leftId f).isPure = true :=
  bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.cod_isPure_of_mor hf)) hf

theorem Proof.rightId_isPure {X Y : Ob} {f : X ⟶ Y} (hf : f.isPure = true) :
    (Proof.rightId f).isPure = true :=
  bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.cod_isPure_of_mor hf)) hf

theorem Proof.term_isPure {X : Ob} {f g : X ⟶ Ob.top}
    (hf : f.isPure = true) (hg : g.isPure = true) : (Proof.term f g).isPure = true :=
  bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) hf) hg

theorem Proof.pi1Pi2_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (hf : f.isPure = true) (hg : g.isPure = true) : (Proof.pi1Pi2 f g).isPure = true :=
  Ob.fib_isPure hf hg

theorem Proof.fib1_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (hf : f.isPure = true) (hg : g.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true) (hp : p.isPure = true) :
    (Proof.fib1 f g u v p).isPure = true :=
  Mor.fib_isPure hf hg hu hv hp

theorem Proof.fib2_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (hf : f.isPure = true) (hg : g.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true) (hp : p.isPure = true) :
    (Proof.fib2 f g u v p).isPure = true :=
  Mor.fib_isPure hf hg hu hv hp

theorem Proof.fibUnique_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {a b : Z ⟶ Ob.fib f g}
    {p₁ : (Mor.pi1 f g ∘ a) ≅ (Mor.pi1 f g ∘ b)}
    {p₂ : (Mor.pi2 f g ∘ a) ≅ (Mor.pi2 f g ∘ b)}
    (hf : f.isPure = true) (hg : g.isPure = true) (ha : a.isPure = true) (hb : b.isPure = true)
    (hp₁ : p₁.isPure = true) (hp₂ : p₂.isPure = true) :
    (Proof.fibUnique p₁ p₂).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro'
            (bool_and_intro'
              (bool_and_intro'
                (bool_and_intro'
                  (bool_and_intro' (Ob.dom_isPure_of_mor hf) (Ob.dom_isPure_of_mor hg))
                  (Ob.cod_isPure_of_mor hf))
                (Ob.dom_isPure_of_mor ha))
              hf)
            hg)
          ha)
        hb)
      hp₁)
    hp₂

theorem Proof.curryEval_isPure {X Y Z : Ob} {f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y}
    {q : (Mor.bang (Y ^ₜ X) ∘ (Mor.curry f ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))) ≅
         (Mor.bang X ∘ Mor.pi2 (Mor.bang Z) (Mor.bang X))}
    (hf : f.isPure = true) (hq : q.isPure = true) : (Proof.curryEval f q).isPure = true :=
  let hdom : (Z.isPure && X.isPure && Bool.true && Z.isPure && X.isPure) = Bool.true :=
    Ob.dom_isPure_of_mor hf
  let hX := bool_and_right' hdom
  let hZ := bool_and_right' (bool_and_left' hdom)
  bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hX (Ob.cod_isPure_of_mor hf)) hZ) hf) hq

theorem Proof.curryUnique_isPure {X Y Z : Ob} {f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y}
    {g : Z ⟶ (Y ^ₜ X)}
    {q : (Mor.bang (Y ^ₜ X) ∘ (g ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))) ≅
         (Mor.bang X ∘ Mor.pi2 (Mor.bang Z) (Mor.bang X))}
    {p : (Mor.eval ∘ Mor.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X)
           (g ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))
           (Mor.pi2 (Mor.bang Z) (Mor.bang X)) q) ≅ f}
    (hf : f.isPure = true) (hg : g.isPure = true) (hq : q.isPure = true) (hp : p.isPure = true) :
    (Proof.curryUnique f g q p).isPure = true :=
  let hdom : (Z.isPure && X.isPure && Bool.true && Z.isPure && X.isPure) = Bool.true :=
    Ob.dom_isPure_of_mor hf
  let hX := bool_and_right' hdom
  let hZ := bool_and_right' (bool_and_left' hdom)
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro' (bool_and_intro' hX (Ob.cod_isPure_of_mor hf)) hZ) hf)
        hg)
      hq)
    hp

theorem Proof.recZ_isPure {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X}
    (hz : z.isPure = true) (hs : s.isPure = true) : (Proof.recZ z s).isPure = true :=
  Mor.natRec_isPure hz hs

theorem Proof.recS_isPure {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X}
    (hz : z.isPure = true) (hs : s.isPure = true) : (Proof.recS z s).isPure = true :=
  Mor.natRec_isPure hz hs

theorem Proof.recUnique_isPure {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X} {f : Ob.nat ⟶ X}
    {pz : (f ∘ Mor.zero) ≅ z} {ps : (f ∘ Mor.suc) ≅ (s ∘ f)}
    (hz : z.isPure = true) (hs : s.isPure = true) (hf : f.isPure = true)
    (hpz : pz.isPure = true) (hps : ps.isPure = true) :
    (Proof.recUnique z s f pz ps).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro' (bool_and_intro' (Ob.cod_isPure_of_mor hz) hz) hs)
        hf)
      hpz)
    hps

theorem Proof.chiComm_isPure {X Y : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    (hf : f.isPure = true) (hm : mono.isPure = true) : (Proof.chiComm mono).isPure = true :=
  Mor.chi_isPure hf hm

theorem Proof.omegaFactor_isPure {X Y : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    (hf : f.isPure = true) (hm : mono.isPure = true) : (Proof.omegaFactor mono).isPure = true :=
  Mor.chi_isPure hf hm

theorem Proof.chiUnique_isPure {Y : Ob} {f g : Y ⟶ Ob.omega}
    {u : Ob.fib f Mor.true ⟶ Ob.fib g Mor.true}
    {v : Ob.fib g Mor.true ⟶ Ob.fib f Mor.true}
    {p₁ : (Mor.pi1 g Mor.true ∘ u) ≅ Mor.pi1 f Mor.true}
    {p₂ : (Mor.pi1 f Mor.true ∘ v) ≅ Mor.pi1 g Mor.true}
    (hf : f.isPure = true) (hg : g.isPure = true)
    (hu : u.isPure = true) (hv : v.isPure = true)
    (hp₁ : p₁.isPure = true) (hp₂ : p₂.isPure = true) :
    (Proof.chiUnique u v p₁ p₂).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro'
          (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hf) hf) hg)
          hu)
        hv)
      hp₁)
    hp₂

theorem Proof.imIntro_isPure {E B : Ob} {p : E ⟶ B} (hp : p.isPure = true) :
    (Proof.imIntro p).isPure = true :=
  Mor.im_isPure hp

theorem Proof.imElim_isPure {E B : Ob} {p : E ⟶ B} {ψ : B ⟶ Ob.omega}
    {h : (ψ ∘ p) ≅ (Mor.true ∘ Mor.bang E)}
    (hp : p.isPure = true) (hψ : ψ.isPure = true) (hh : h.isPure = true) :
    (Proof.imElim p ψ h).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor hp) (Ob.cod_isPure_of_mor hp)) hp)
      hψ)
    hh

theorem Proof.imElimParam_isPure {P E B : Ob} {p : E ⟶ B}
    {ρ : Ob.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true)) ⟶ Ob.omega}
    {h : (ρ ∘ Mor.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true))
            (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang E))
            (Mor.fib (Mor.im p) Mor.true p (Mor.bang E) (Proof.imIntro p) ∘
             Mor.pi2 (Mor.bang P) (Mor.bang E))
            (Proof.term _ _)) ≅
         (Mor.true ∘ Mor.bang (Ob.fib (Mor.bang P) (Mor.bang E)))}
    (hp : p.isPure = true) (hρ : ρ.isPure = true) (hh : h.isPure = true) :
    (Proof.imElimParam p ρ h).isPure = true :=
  let hDom := Ob.dom_isPure_of_mor hρ
  let hP := bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' hDom)))
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro' (bool_and_intro' hP (Ob.dom_isPure_of_mor hp)) (Ob.cod_isPure_of_mor hp))
        hp)
      hρ)
    hh

theorem Proof.imDescParamBeta_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z}
    {hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))}
    (hp : p.isPure = Bool.true) (hf : f.isPure = Bool.true) (hh : hResp.isPure = Bool.true) :
    (Proof.imDescParamBeta p f hResp).isPure = Bool.true :=
  Mor.imDescParam_isPure hp hf hh

theorem Proof.diagElim_isPure {Γ X : Ob}
    {mono : Mor.pi1 (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))
                    (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _)) ≅
            Mor.pi2 (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))
                    (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))}
    {t u : Γ ⟶ X}
    {h : (Mor.chi mono ∘ Mor.fib (Mor.bang X) (Mor.bang X) t u (Proof.term _ _)) ≅ (Mor.true ∘ Mor.bang Γ)}
    (hmono : mono.isPure = true) (ht : t.isPure = true) (hu : u.isPure = true) (hh : h.isPure = true) :
    (Proof.diagElim mono t u h).isPure = true :=
  bool_and_intro'
    (bool_and_intro'
      (bool_and_intro'
        (bool_and_intro' (bool_and_intro' (Ob.dom_isPure_of_mor ht) (Ob.cod_isPure_of_mor ht)) hmono)
        ht)
      hu)
    hh

-- ============================================================
-- O(1) Shape and Extensional-Equality Lemmas
-- ============================================================

theorem Mor.delayOther_shape {X Y : Ob} (f : Unit → (X ⟶ Y)) (hS : (f ()).shape = .other) :
    (Mor.delayOther f hS).shape = .other := rfl

theorem Mor.curry_shape_other {X Y Z : Ob} (f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y) :
    (Mor.curry f).shape = .other := rfl

theorem Mor.omega_shape_other {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (Mor.omega mono).shape = .other := rfl

theorem Mor.im_shape_other {E B : Ob} (p : E ⟶ B) :
    (Mor.im p).shape = .other := rfl

theorem Mor.imDescParam_shape_other {P E B Z : Ob} (p : E ⟶ B)
    (f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z)
    (hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))) :
    (Mor.imDescParam p f hResp).shape = .other := rfl

theorem Mor.eval_shape {X Y : Ob} : (Mor.eval (X := X) (Y := Y)).shape = .eval := rfl
theorem Mor.zero_shape : Mor.zero.shape = .zero := rfl
theorem Mor.bang_shape {X : Ob} : (Mor.bang X).shape = .bang := rfl
theorem Mor.true_shape : Mor.true.shape = .true := rfl
theorem Mor.natRec_shape {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X} : (Mor.natRec z s).shape = .natRec := rfl
theorem Mor.id_shape {X : Ob} : (Mor.id (X := X)).shape = .id := rfl

private theorem compMorShape_cases (kX kY kZ : VM.ObKind) (sf sg : Thunk VM.MorShape) :
    VM.compMorShape kX kY kZ sf sg = .fstCompPi1 ∨
    VM.compMorShape kX kY kZ sf sg = .sndCompPi1 ∨
    VM.compMorShape kX kY kZ sf sg = .numeral ∨
    VM.compMorShape kX kY kZ sf sg = .other := by
  dsimp only [VM.compMorShape]
  cases sf.get.isPi1
  · cases sf.get.isPi2
    · cases (kX.isTop && kY.isNat && kZ.isNat && sf.get.isSuc)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · cases (sg.get.isZero || sg.get.isNumeral)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
    · cases sg.get.isPi1
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
  · cases sg.get.isPi1
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl

theorem Mor.comp_isPi1_false {X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y) :
    (f ∘ g).shape.isPi1 = false := by
  change (VM.compMorShape X.kind Y.kind Z.kind f.shapeT g.shapeT).isPi1 = false
  match compMorShape_cases X.kind Y.kind Z.kind f.shapeT g.shapeT with
  | .inl h => rw [h]; rfl
  | .inr (.inl h) => rw [h]; rfl
  | .inr (.inr (.inl h)) => rw [h]; rfl
  | .inr (.inr (.inr h)) => rw [h]; rfl

theorem Mor.comp_isPi2_false {X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y) :
    (f ∘ g).shape.isPi2 = false := by
  change (VM.compMorShape X.kind Y.kind Z.kind f.shapeT g.shapeT).isPi2 = false
  match compMorShape_cases X.kind Y.kind Z.kind f.shapeT g.shapeT with
  | .inl h => rw [h]; rfl
  | .inr (.inl h) => rw [h]; rfl
  | .inr (.inr (.inl h)) => rw [h]; rfl
  | .inr (.inr (.inr h)) => rw [h]; rfl

theorem Mor.comp_isSuc_false {X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y) :
    (f ∘ g).shape.isSuc = false := by
  change (VM.compMorShape X.kind Y.kind Z.kind f.shapeT g.shapeT).isSuc = false
  match compMorShape_cases X.kind Y.kind Z.kind f.shapeT g.shapeT with
  | .inl h => rw [h]; rfl
  | .inr (.inl h) => rw [h]; rfl
  | .inr (.inr (.inl h)) => rw [h]; rfl
  | .inr (.inr (.inr h)) => rw [h]; rfl

theorem Mor.comp_shape_other_flags {X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y)
    (h1 : f.shape.isPi1 = false) (h2 : f.shape.isPi2 = false) (h3 : f.shape.isSuc = false) :
    (f ∘ g).shape = .other := by
  change VM.compMorShape X.kind Y.kind Z.kind f.shapeT g.shapeT = .other
  dsimp only [VM.compMorShape]
  have hPi1 : f.shapeT.get.isPi1 = false := h1
  have hPi2 : f.shapeT.get.isPi2 = false := h2
  have hSuc : f.shapeT.get.isSuc = false := h3
  rw [hPi1, hPi2, hSuc, Bool.and_false]
  rfl

theorem Mor.comp_shape_other {X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y)
    (hf : f.shape = .other) : (f ∘ g).shape = .other :=
  Mor.comp_shape_other_flags f g (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl)

theorem Mor.comp_comp_shape_other {W X Y Z : Ob} (f : Y ⟶ Z) (g : X ⟶ Y) (h : W ⟶ X) :
    ((f ∘ g) ∘ h).shape = .other :=
  Mor.comp_shape_other_flags (f ∘ g) h
    (Mor.comp_isPi1_false f g) (Mor.comp_isPi2_false f g) (Mor.comp_isSuc_false f g)

theorem Mor.fib_isPi1_false {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} (u : Z ⟶ X) (v : Z ⟶ Y)
    (p : (f ∘ u) ≅ (g ∘ v)) : (Mor.fib f g u v p).shape.isPi1 = false := by
  change (VM.fibMorShape S.kind f.shapeT g.shapeT u.shapeT v.shapeT).isPi1 = false
  dsimp only [VM.fibMorShape]
  cases S.kind.isTop && f.shapeT.get.isBang && g.shapeT.get.isBang
  · rfl
  · cases u.shapeT.get.isId && v.shapeT.get.isId
    · cases u.shapeT.get.isPi2 && v.shapeT.get.isPi1 <;> rfl
    · rfl

theorem Mor.fib_isPi2_false {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} (u : Z ⟶ X) (v : Z ⟶ Y)
    (p : (f ∘ u) ≅ (g ∘ v)) : (Mor.fib f g u v p).shape.isPi2 = false := by
  change (VM.fibMorShape S.kind f.shapeT g.shapeT u.shapeT v.shapeT).isPi2 = false
  dsimp only [VM.fibMorShape]
  cases S.kind.isTop && f.shapeT.get.isBang && g.shapeT.get.isBang
  · rfl
  · cases u.shapeT.get.isId && v.shapeT.get.isId
    · cases u.shapeT.get.isPi2 && v.shapeT.get.isPi1 <;> rfl
    · rfl

theorem Mor.fib_isSuc_false {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} (u : Z ⟶ X) (v : Z ⟶ Y)
    (p : (f ∘ u) ≅ (g ∘ v)) : (Mor.fib f g u v p).shape.isSuc = false := by
  change (VM.fibMorShape S.kind f.shapeT g.shapeT u.shapeT v.shapeT).isSuc = false
  dsimp only [VM.fibMorShape]
  cases S.kind.isTop && f.shapeT.get.isBang && g.shapeT.get.isBang
  · rfl
  · cases u.shapeT.get.isId && v.shapeT.get.isId
    · cases u.shapeT.get.isPi2 && v.shapeT.get.isPi1 <;> rfl
    · rfl

theorem Mor.chi_isPi1_false {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (Mor.chi mono).shape.isPi1 = false := by
  change (VM.chiMorShape Y.isProdT f.shapeT).isPi1 = false
  dsimp only [VM.chiMorShape]
  cases Y.isProdT.get && f.shapeT.get.isDiag <;> rfl

theorem Mor.chi_isPi2_false {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (Mor.chi mono).shape.isPi2 = false := by
  change (VM.chiMorShape Y.isProdT f.shapeT).isPi2 = false
  dsimp only [VM.chiMorShape]
  cases Y.isProdT.get && f.shapeT.get.isDiag <;> rfl

theorem Mor.chi_isSuc_false {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (Mor.chi mono).shape.isSuc = false := by
  change (VM.chiMorShape Y.isProdT f.shapeT).isSuc = false
  dsimp only [VM.chiMorShape]
  cases Y.isProdT.get && f.shapeT.get.isDiag <;> rfl

theorem Proof.delayFalse_extEq {X Y : Ob} {f g : Mor X Y}
    (p : Unit → (f ≅ g)) (hE : (p ()).extEq = false) :
    (Proof.delayFalse p hE).extEq = false := rfl

theorem Proof.trans_extEq_of_left {X Y : Ob} {f g h : X ⟶ Y}
    (p : f ≅ g) (q : g ≅ h)
    (hY : Y.kind.isDiscrete = false) (hp : p.extEq = false) :
    (Proof.trans p q).extEq = false := by
  change VM.isExtEqTransStep Y.kind p.extEqT q.extEqT = false
  dsimp only [VM.isExtEqTransStep]
  have hp' : p.extEqT.get = false := hp
  rw [hY, hp']
  rfl

theorem Proof.trans_extEq_of_right {X Y : Ob} {f g h : X ⟶ Y}
    (p : f ≅ g) (q : g ≅ h)
    (hY : Y.kind.isDiscrete = false) (hq : q.extEq = false) :
    (Proof.trans p q).extEq = false := by
  change VM.isExtEqTransStep Y.kind p.extEqT q.extEqT = false
  dsimp only [VM.isExtEqTransStep]
  have hq' : q.extEqT.get = false := hq
  rw [hY, hq', Bool.and_false]
  rfl

theorem Proof.sym_extEq {X Y : Ob} {f g : X ⟶ Y} (p : f ≅ g)
    (hY : Y.kind.isDiscrete = false) (hp : p.extEq = false) :
    (Proof.sym p).extEq = false := by
  change VM.isExtEqSymStep Y.kind p.extEqT = false
  dsimp only [VM.isExtEqSymStep]
  have hp' : p.extEqT.get = false := hp
  rw [hY, hp']
  rfl

theorem Proof.cong_extEq_of_left {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Y}
    (p : f₁ ≅ f₂) (q : g₁ ≅ g₂)
    (hZ : Z.kind.isDiscrete = false) (hp : p.extEq = false) :
    (Proof.cong p q).extEq = false := by
  change VM.isExtEqCongStep Z.kind p.extEqT q.extEqT = false
  dsimp only [VM.isExtEqCongStep]
  have hp' : p.extEqT.get = false := hp
  rw [hZ, hp']
  rfl

theorem Proof.cong_extEq_of_right {X Y Z : Ob} {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Y}
    (p : f₁ ≅ f₂) (q : g₁ ≅ g₂)
    (hZ : Z.kind.isDiscrete = false) (hq : q.extEq = false) :
    (Proof.cong p q).extEq = false := by
  change VM.isExtEqCongStep Z.kind p.extEqT q.extEqT = false
  dsimp only [VM.isExtEqCongStep]
  have hq' : q.extEqT.get = false := hq
  rw [hZ, hq', Bool.and_false]
  rfl

theorem Proof.chiComm_extEq {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f) :
    (Proof.chiComm mono).extEq = false := rfl

theorem Proof.chiUnique_extEq {Y : Ob} {f g : Y ⟶ Ob.omega}
    (u : Ob.fib f Mor.true ⟶ Ob.fib g Mor.true)
    (v : Ob.fib g Mor.true ⟶ Ob.fib f Mor.true)
    (p₁ : (Mor.pi1 g Mor.true ∘ u) ≅ Mor.pi1 f Mor.true)
    (p₂ : (Mor.pi1 f Mor.true ∘ v) ≅ Mor.pi1 g Mor.true) :
    (Proof.chiUnique u v p₁ p₂).extEq = false := rfl

theorem Proof.imIntro_extEq {E B : Ob} (p : E ⟶ B) :
    (Proof.imIntro p).extEq = false := rfl

theorem Proof.imElim_extEq {E B : Ob} (p : E ⟶ B) (ψ : B ⟶ Ob.omega)
    (h : (ψ ∘ p) ≅ (Mor.true ∘ Mor.bang E)) :
    (Proof.imElim p ψ h).extEq = false := rfl

theorem Proof.imElimParam_extEq {P E B : Ob} (p : E ⟶ B)
    (ρ : Ob.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true)) ⟶ Ob.omega)
    (h : (ρ ∘ Mor.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im p) Mor.true))
            (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang E))
            (Mor.fib (Mor.im p) Mor.true p (Mor.bang E) (Proof.imIntro p) ∘
             Mor.pi2 (Mor.bang P) (Mor.bang E))
            (Proof.term _ _)) ≅
         (Mor.true ∘ Mor.bang (Ob.fib (Mor.bang P) (Mor.bang E)))) :
    (Proof.imElimParam p ρ h).extEq = false := rfl

theorem Proof.imDescParamBeta_extEq {P E B Z : Ob} (p : E ⟶ B)
    (f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z)
    (hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))) :
    (Proof.imDescParamBeta p f hResp).extEq = Z.kind.isDiscrete := rfl

theorem Proof.diagElim_extEq {Γ X : Ob}
    (mono : Mor.pi1 (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))
                    (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _)) ≅
            Mor.pi2 (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _))
                    (Mor.fib (Mor.bang X) (Mor.bang X) Mor.id Mor.id (Proof.term _ _)))
    (t u : Γ ⟶ X)
    (h : (Mor.chi mono ∘ Mor.fib (Mor.bang X) (Mor.bang X) t u (Proof.term _ _)) ≅ (Mor.true ∘ Mor.bang Γ)) :
    (Proof.diagElim mono t u h).extEq = X.kind.isDiscrete := rfl

theorem Proof.curryUnique_extEq {X Y Z : Ob}
    (f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y) (g : Z ⟶ (Y ^ₜ X))
    (q : (Mor.bang (Y ^ₜ X) ∘ (g ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))) ≅
         (Mor.bang X ∘ Mor.pi2 (Mor.bang Z) (Mor.bang X)))
    (p : (Mor.eval ∘ Mor.fib (Mor.bang (Y ^ₜ X)) (Mor.bang X)
           (g ∘ Mor.pi1 (Mor.bang Z) (Mor.bang X))
           (Mor.pi2 (Mor.bang Z) (Mor.bang X)) q) ≅ f) :
    (Proof.curryUnique f g q p).extEq = false := rfl

theorem Proof.omegaFactor_extEq {X Y : Ob} {f : X ⟶ Y} (mono : Mor.pi1 f f ≅ Mor.pi2 f f)
    (hY : Y.kind.isDiscrete = false) :
    (Proof.omegaFactor mono).extEq = false := hY

theorem Proof.fibUnique_extEq_of_not_top {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    {a b : Z ⟶ Ob.fib f g}
    (p₁ : (Mor.pi1 f g ∘ a) ≅ (Mor.pi1 f g ∘ b))
    (p₂ : (Mor.pi2 f g ∘ a) ≅ (Mor.pi2 f g ∘ b))
    (hS : S.kind.isTop = false) :
    (Proof.fibUnique p₁ p₂).extEq = false := by
  change VM.isExtEqFibUniqueStep S.kind p₁.extEqT p₂.extEqT = false
  dsimp only [VM.isExtEqFibUniqueStep]
  cases hk : S.kind
  · rw [hk] at hS; cases hS
  · rfl
  · rfl
  · rfl
  · rfl

theorem Proof.fibUnique_extEq_of_left {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    {a b : Z ⟶ Ob.fib f g}
    (p₁ : (Mor.pi1 f g ∘ a) ≅ (Mor.pi1 f g ∘ b))
    (p₂ : (Mor.pi2 f g ∘ a) ≅ (Mor.pi2 f g ∘ b))
    (hp₁ : p₁.extEq = false) :
    (Proof.fibUnique p₁ p₂).extEq = false := by
  change VM.isExtEqFibUniqueStep S.kind p₁.extEqT p₂.extEqT = false
  dsimp only [VM.isExtEqFibUniqueStep]
  have hp₁' : p₁.extEqT.get = false := hp₁
  cases S.kind
  · rw [hp₁']; rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem Proof.fibUnique_extEq_of_right {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    {a b : Z ⟶ Ob.fib f g}
    (p₁ : (Mor.pi1 f g ∘ a) ≅ (Mor.pi1 f g ∘ b))
    (p₂ : (Mor.pi2 f g ∘ a) ≅ (Mor.pi2 f g ∘ b))
    (hp₂ : p₂.extEq = false) :
    (Proof.fibUnique p₁ p₂).extEq = false := by
  change VM.isExtEqFibUniqueStep S.kind p₁.extEqT p₂.extEqT = false
  dsimp only [VM.isExtEqFibUniqueStep]
  have hp₂' : p₂.extEqT.get = false := hp₂
  cases S.kind
  · rw [hp₂', Bool.and_false]
  · rfl
  · rfl
  · rfl
  · rfl

end Protop
