set_option relaxedAutoImplicit false

namespace Protop

mutual
  inductive RawOb : Type where
    | top   : RawOb
    | fib   : RawOb → RawOb → RawOb → RawMor → RawMor → RawOb
    | exp   : RawOb → RawOb → RawOb
    | nat   : RawOb
    | omega : RawOb
    deriving Repr, BEq

  inductive RawMor : Type where
    | id    : RawOb → RawMor
    | comp  : RawOb → RawOb → RawOb → RawMor → RawMor → RawMor
    | bang  : RawOb → RawMor
    | pi1   : RawOb → RawOb → RawOb → RawMor → RawMor → RawMor
    | pi2   : RawOb → RawOb → RawOb → RawMor → RawMor → RawMor
    | fib   : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawMor
    | eval  : RawOb → RawOb → RawMor
    | curry : RawOb → RawOb → RawOb → RawMor → RawMor
    | zero  : RawMor
    | suc   : RawMor
    | natRec : RawOb → RawMor → RawMor → RawMor
    | true  : RawMor
    | chi   : RawOb → RawOb → RawMor → RawProof → RawMor
    | omega : RawOb → RawOb → RawMor → RawProof → RawMor
    | im    : RawOb → RawOb → RawMor → RawMor
    | imDescParam : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → RawMor
    deriving Repr, BEq

  inductive RawProof : Type where
    | refl        : RawOb → RawOb → RawMor → RawProof
    | sym         : RawOb → RawOb → RawMor → RawMor → RawProof → RawProof
    | trans       : RawOb → RawOb → RawMor → RawMor → RawMor → RawProof → RawProof → RawProof
    | cong        : RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof → RawProof
    | ass         : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawProof
    | leftId      : RawOb → RawOb → RawMor → RawProof
    | rightId     : RawOb → RawOb → RawMor → RawProof
    | term        : RawOb → RawMor → RawMor → RawProof
    | pi1Pi2      : RawOb → RawOb → RawOb → RawMor → RawMor → RawProof
    | fib1        : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof
    | fib2        : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof
    | fibUnique   : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof → RawProof
    | curryEval   : RawOb → RawOb → RawOb → RawMor → RawProof → RawProof
    | curryUnique : RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → RawProof → RawProof
    | recZ        : RawOb → RawMor → RawMor → RawProof
    | recS        : RawOb → RawMor → RawMor → RawProof
    | recUnique   : RawOb → RawMor → RawMor → RawMor → RawProof → RawProof → RawProof
    | chiComm     : RawOb → RawOb → RawMor → RawProof → RawProof
    | omegaFactor : RawOb → RawOb → RawMor → RawProof → RawProof
    | chiUnique   : RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof → RawProof
    | imIntro     : RawOb → RawOb → RawMor → RawProof
    | imElim      : RawOb → RawOb → RawMor → RawMor → RawProof → RawProof
    | imElimParam     : RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → RawProof
    | imDescParamBeta : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → RawProof
    | diagElim        : RawOb → RawOb → RawProof → RawMor → RawMor → RawProof → RawProof
    | acNat       : RawOb → RawOb → RawMor → RawProof → RawProof
    deriving Repr, BEq
end

@[reducible] def rawPair (Z X Y : RawOb) (u v : RawMor) : RawMor :=
  .fib X Y .top Z (.bang X) (.bang Y) u v
    (.term Z (.comp Z X .top (.bang X) u) (.comp Z Y .top (.bang Y) v))

@[reducible] def rawDiag (X : RawOb) : RawMor :=
  rawPair X X X (.id X) (.id X)

@[reducible] def rawProd (X Y : RawOb) : RawOb :=
  .fib X Y .top (.bang X) (.bang Y)

@[reducible] def rawSecLhs (E Γ : RawOb) (p : RawMor) : RawMor :=
  .curry .nat (rawProd Γ .nat) (.exp E .nat)
    (.comp (rawProd (.exp E .nat) .nat) E (rawProd Γ .nat) p (.eval .nat E))

@[reducible] def rawSecRhs (Γ : RawOb) : RawMor :=
  .curry .nat (rawProd Γ .nat) Γ (.id (rawProd Γ .nat))

@[reducible] def rawSecOb (E Γ : RawOb) (p : RawMor) : RawOb :=
  .fib (.exp E .nat) Γ (.exp (rawProd Γ .nat) .nat) (rawSecLhs E Γ p) (rawSecRhs Γ)

@[reducible] def rawSecProj (E Γ : RawOb) (p : RawMor) : RawMor :=
  .pi2 (.exp E .nat) Γ (.exp (rawProd Γ .nat) .nat) (rawSecLhs E Γ p) (rawSecRhs Γ)

@[reducible] def rawImComp (E B : RawOb) (p : RawMor) : RawOb :=
  .fib B .top .omega (.im E B p) .true

@[reducible] def rawImLift (E B : RawOb) (p : RawMor) : RawMor :=
  .fib B .top .omega E (.im E B p) .true p (.bang E) (.imIntro E B p)

@[reducible] def rawProdMap (P₁ Q₁ P₂ Q₂ : RawOb) (u v : RawMor) : RawMor :=
  .fib P₂ Q₂ .top (rawProd P₁ Q₁) (.bang P₂) (.bang Q₂)
    (.comp (rawProd P₁ Q₁) P₁ P₂ u (.pi1 P₁ Q₁ .top (.bang P₁) (.bang Q₁)))
    (.comp (rawProd P₁ Q₁) Q₁ Q₂ v (.pi2 P₁ Q₁ .top (.bang P₁) (.bang Q₁)))
    (.term (rawProd P₁ Q₁)
      (.comp (rawProd P₁ Q₁) P₂ .top (.bang P₂)
        (.comp (rawProd P₁ Q₁) P₁ P₂ u (.pi1 P₁ Q₁ .top (.bang P₁) (.bang Q₁))))
      (.comp (rawProd P₁ Q₁) Q₂ .top (.bang Q₂)
        (.comp (rawProd P₁ Q₁) Q₁ Q₂ v (.pi2 P₁ Q₁ .top (.bang P₁) (.bang Q₁)))))

@[reducible] def rawImParamMap (P E B : RawOb) (p : RawMor) : RawMor :=
  let I := rawImComp E B p
  let q := rawImLift E B p
  .fib P I .top (rawProd P E) (.bang P) (.bang I)
    (.comp (rawProd P E) P P (.id P) (.pi1 P E .top (.bang P) (.bang E)))
    (.comp (rawProd P E) E I q (.pi2 P E .top (.bang P) (.bang E)))
    (.term (rawProd P E)
      (.comp (rawProd P E) P .top (.bang P)
        (.comp (rawProd P E) P P (.id P) (.pi1 P E .top (.bang P) (.bang E))))
      (.comp (rawProd P E) I .top (.bang I)
        (.comp (rawProd P E) E I q (.pi2 P E .top (.bang P) (.bang E)))))

mutual
  inductive WfOb : RawOb → Prop where
    | top   : WfOb .top
    | fib   {X Y S : RawOb} {f g : RawMor} :
        WfOb X → WfOb Y → WfOb S → WfMor f X S → WfMor g Y S → WfOb (.fib X Y S f g)
    | exp   {Y X : RawOb} : WfOb Y → WfOb X → WfOb (.exp Y X)
    | nat   : WfOb .nat
    | omega : WfOb .omega

  inductive WfMor : RawMor → RawOb → RawOb → Prop where
    | id    {X : RawOb} : WfOb X → WfMor (.id X) X X
    | comp  {X Y Z : RawOb} {f g : RawMor} :
        WfMor f Y Z → WfMor g X Y → WfMor (.comp X Y Z f g) X Z
    | bang  {X : RawOb} : WfOb X → WfMor (.bang X) X .top
    | pi1   {X Y S : RawOb} {f g : RawMor} :
        WfMor f X S → WfMor g Y S → WfMor (.pi1 X Y S f g) (.fib X Y S f g) X
    | pi2   {X Y S : RawOb} {f g : RawMor} :
        WfMor f X S → WfMor g Y S → WfMor (.pi2 X Y S f g) (.fib X Y S f g) Y
    | fib   {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof} :
        WfMor f X S → WfMor g Y S → WfMor u Z X → WfMor v Z Y →
        WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) →
        WfMor (.fib X Y S Z f g u v p) Z (.fib X Y S f g)
    | eval  {X Y : RawOb} :
        WfOb X → WfOb Y →
        WfMor (.eval X Y) (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
    | curry {X Y Z : RawOb} {f : RawMor} :
        WfOb X → WfOb Y → WfOb Z →
        WfMor f (.fib Z X .top (.bang Z) (.bang X)) Y →
        WfMor (.curry X Y Z f) Z (.exp Y X)
    | zero  : WfMor .zero .top .nat
    | suc   : WfMor .suc .nat .nat
    | natRec {X : RawOb} {z s : RawMor} :
        WfMor z .top X → WfMor s X X → WfMor (.natRec X z s) .nat X
    | true  : WfMor .true .top .omega
    | chi   {X Y : RawOb} {f : RawMor} {mono : RawProof} :
        WfMor f X Y →
        WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) →
        WfMor (.chi X Y f mono) Y .omega
    | omega {X Y : RawOb} {f : RawMor} {mono : RawProof} :
        WfMor f X Y →
        WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) →
        WfMor (.omega X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) X
    | im {E B : RawOb} {p : RawMor} :
        WfMor p E B → WfMor (.im E B p) B .omega
    | imDescParam {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof} :
        WfOb P → WfOb Z → WfMor p E B → WfMor f (rawProd P E) Z →
        WfProof hResp (rawProd P (.fib E E B p p)) Z
          (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
            (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
          (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
            (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))) →
        WfMor (.imDescParam P E B Z p f hResp) (rawProd P (rawImComp E B p)) Z

  inductive WfProof : RawProof → RawOb → RawOb → RawMor → RawMor → Prop where
    | refl {X Y : RawOb} {f : RawMor} :
        WfMor f X Y → WfProof (.refl X Y f) X Y f f
    | sym {X Y : RawOb} {f g : RawMor} {p : RawProof} :
        WfProof p X Y f g → WfProof (.sym X Y f g p) X Y g f
    | trans {X Y : RawOb} {f g h : RawMor} {p q : RawProof} :
        WfProof p X Y f g → WfProof q X Y g h → WfProof (.trans X Y f g h p q) X Y f h
    | cong {X Y Z : RawOb} {f₁ f₂ g₁ g₂ : RawMor} {p q : RawProof} :
        WfProof p Y Z f₁ f₂ → WfProof q X Y g₁ g₂ →
        WfProof (.cong X Y Z f₁ f₂ g₁ g₂ p q) X Z (.comp X Y Z f₁ g₁) (.comp X Y Z f₂ g₂)
    | ass {X Y Z U : RawOb} {f g h : RawMor} :
        WfMor f Z U → WfMor g Y Z → WfMor h X Y →
        WfProof (.ass X Y Z U f g h) X U
          (.comp X Y U (.comp Y Z U f g) h)
          (.comp X Z U f (.comp X Y Z g h))
    | leftId {X Y : RawOb} {f : RawMor} :
        WfMor f X Y → WfProof (.leftId X Y f) X Y (.comp X Y Y (.id Y) f) f
    | rightId {X Y : RawOb} {f : RawMor} :
        WfMor f X Y → WfProof (.rightId X Y f) X Y (.comp X X Y f (.id X)) f
    | term {X : RawOb} {f g : RawMor} :
        WfMor f X .top → WfMor g X .top → WfProof (.term X f g) X .top f g
    | pi1Pi2 {X Y S : RawOb} {f g : RawMor} :
        WfMor f X S → WfMor g Y S →
        WfProof (.pi1Pi2 X Y S f g) (.fib X Y S f g) S
          (.comp (.fib X Y S f g) X S f (.pi1 X Y S f g))
          (.comp (.fib X Y S f g) Y S g (.pi2 X Y S f g))
    | fib1 {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof} :
        WfMor f X S → WfMor g Y S → WfMor u Z X → WfMor v Z Y →
        WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) →
        WfProof (.fib1 X Y S Z f g u v p) Z X
          (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p))
          u
    | fib2 {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof} :
        WfMor f X S → WfMor g Y S → WfMor u Z X → WfMor v Z Y →
        WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v) →
        WfProof (.fib2 X Y S Z f g u v p) Z Y
          (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p))
          v
    | fibUnique {X Y S Z : RawOb} {f g a b : RawMor} {p₁ p₂ : RawProof} :
        WfMor f X S → WfMor g Y S →
        WfMor a Z (.fib X Y S f g) → WfMor b Z (.fib X Y S f g) →
        WfProof p₁ Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
                       (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b) →
        WfProof p₂ Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
                       (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b) →
        WfProof (.fibUnique X Y S Z f g a b p₁ p₂) Z (.fib X Y S f g) a b
    | curryEval {X Y Z : RawOb} {f : RawMor} {q : RawProof} :
        WfOb X → WfOb Y → WfOb Z →
        WfMor f (.fib Z X .top (.bang Z) (.bang X)) Y →
        WfProof q (.fib Z X .top (.bang Z) (.bang X)) .top
          (.comp (.fib Z X .top (.bang Z) (.bang X)) (.exp Y X) .top
            (.bang (.exp Y X))
            (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
              (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
          (.comp (.fib Z X .top (.bang Z) (.bang X)) X .top
            (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) →
        WfProof (.curryEval X Y Z f q) (.fib Z X .top (.bang Z) (.bang X)) Y
          (.comp (.fib Z X .top (.bang Z) (.bang X))
            (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
            (.eval X Y)
            (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X))
              (.bang (.exp Y X)) (.bang X)
              (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
                (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
              (.pi2 Z X .top (.bang Z) (.bang X))
              q))
          f
    | curryUnique {X Y Z : RawOb} {f g : RawMor} {q p : RawProof} :
        WfOb X → WfOb Y → WfOb Z →
        WfMor f (.fib Z X .top (.bang Z) (.bang X)) Y →
        WfMor g Z (.exp Y X) →
        WfProof q (.fib Z X .top (.bang Z) (.bang X)) .top
          (.comp (.fib Z X .top (.bang Z) (.bang X)) (.exp Y X) .top
            (.bang (.exp Y X))
            (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
              g (.pi1 Z X .top (.bang Z) (.bang X))))
          (.comp (.fib Z X .top (.bang Z) (.bang X)) X .top
            (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))) →
        WfProof p (.fib Z X .top (.bang Z) (.bang X)) Y
          (.comp (.fib Z X .top (.bang Z) (.bang X))
            (.fib (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) Y
            (.eval X Y)
            (.fib (.exp Y X) X .top (.fib Z X .top (.bang Z) (.bang X))
              (.bang (.exp Y X)) (.bang X)
              (.comp (.fib Z X .top (.bang Z) (.bang X)) Z (.exp Y X)
                g (.pi1 Z X .top (.bang Z) (.bang X)))
              (.pi2 Z X .top (.bang Z) (.bang X))
              q))
          f →
        WfProof (.curryUnique X Y Z f g q p) Z (.exp Y X) g (.curry X Y Z f)
    | recZ {X : RawOb} {z s : RawMor} :
        WfMor z .top X → WfMor s X X →
        WfProof (.recZ X z s) .top X (.comp .top .nat X (.natRec X z s) .zero) z
    | recS {X : RawOb} {z s : RawMor} :
        WfMor z .top X → WfMor s X X →
        WfProof (.recS X z s) .nat X
          (.comp .nat .nat X (.natRec X z s) .suc)
          (.comp .nat X X s (.natRec X z s))
    | recUnique {X : RawOb} {z s f : RawMor} {pz ps : RawProof} :
        WfMor z .top X → WfMor s X X → WfMor f .nat X →
        WfProof pz .top X (.comp .top .nat X f .zero) z →
        WfProof ps .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f) →
        WfProof (.recUnique X z s f pz ps) .nat X f (.natRec X z s)
    | chiComm {X Y : RawOb} {f : RawMor} {mono : RawProof} :
        WfMor f X Y →
        WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) →
        WfProof (.chiComm X Y f mono) X .omega
          (.comp X Y .omega (.chi X Y f mono) f)
          (.comp X .top .omega .true (.bang X))
    | omegaFactor {X Y : RawOb} {f : RawMor} {mono : RawProof} :
        WfMor f X Y →
        WfProof mono (.fib X X Y f f) X (.pi1 X X Y f f) (.pi2 X X Y f f) →
        WfProof (.omegaFactor X Y f mono) (.fib Y .top .omega (.chi X Y f mono) .true) Y
          (.comp (.fib Y .top .omega (.chi X Y f mono) .true) X Y f (.omega X Y f mono))
          (.pi1 Y .top .omega (.chi X Y f mono) .true)
    | chiUnique {Y : RawOb} {f g u v : RawMor} {p₁ p₂ : RawProof} :
        WfMor f Y .omega → WfMor g Y .omega →
        WfMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) →
        WfMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) →
        WfProof p₁ (.fib Y .top .omega f .true) Y
          (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y
            (.pi1 Y .top .omega g .true) u)
          (.pi1 Y .top .omega f .true) →
        WfProof p₂ (.fib Y .top .omega g .true) Y
          (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y
            (.pi1 Y .top .omega f .true) v)
          (.pi1 Y .top .omega g .true) →
        WfProof (.chiUnique Y f g u v p₁ p₂) Y .omega f g
    | imIntro {E B : RawOb} {p : RawMor} :
        WfMor p E B →
        WfProof (.imIntro E B p) E .omega
          (.comp E B .omega (.im E B p) p)
          (.comp E .top .omega .true (.bang E))
    | imElim {E B : RawOb} {p ψ : RawMor} {h : RawProof} :
        WfMor p E B → WfMor ψ B .omega →
        WfProof h E .omega (.comp E B .omega ψ p) (.comp E .top .omega .true (.bang E)) →
        WfProof (.imElim E B p ψ h) (.fib B .top .omega (.im E B p) .true) .omega
          (.comp (.fib B .top .omega (.im E B p) .true) B .omega ψ (.pi1 B .top .omega (.im E B p) .true))
          (.comp (.fib B .top .omega (.im E B p) .true) .top .omega .true (.bang (.fib B .top .omega (.im E B p) .true)))
    | imElimParam {P E B : RawOb} {p ρ : RawMor} {h : RawProof} :
        WfOb P → WfMor p E B → WfMor ρ (rawProd P (rawImComp E B p)) .omega →
        WfProof h (rawProd P E) .omega
          (.comp (rawProd P E) (rawProd P (rawImComp E B p)) .omega ρ (rawImParamMap P E B p))
          (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))) →
        WfProof (.imElimParam P E B p ρ h) (rawProd P (rawImComp E B p)) .omega
          ρ
          (.comp (rawProd P (rawImComp E B p)) .top .omega .true (.bang (rawProd P (rawImComp E B p))))
    | imDescParamBeta {P E B Z : RawOb} {p f : RawMor} {hResp : RawProof} :
        WfOb P → WfOb Z → WfMor p E B → WfMor f (rawProd P E) Z →
        WfProof hResp (rawProd P (.fib E E B p p)) Z
          (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
            (rawProdMap P (.fib E E B p p) P E (.id P) (.pi1 E E B p p)))
          (.comp (rawProd P (.fib E E B p p)) (rawProd P E) Z f
            (rawProdMap P (.fib E E B p p) P E (.id P) (.pi2 E E B p p))) →
        WfProof (.imDescParamBeta P E B Z p f hResp) (rawProd P E) Z
          (.comp (rawProd P E) (rawProd P (rawImComp E B p)) Z
            (.imDescParam P E B Z p f hResp) (rawImParamMap P E B p))
          f
    | diagElim {Γ X : RawOb} {mono : RawProof} {t u : RawMor} {h : RawProof} :
        WfOb Γ → WfOb X →
        WfProof mono (.fib X X (rawProd X X) (rawDiag X) (rawDiag X)) X
          (.pi1 X X (rawProd X X) (rawDiag X) (rawDiag X))
          (.pi2 X X (rawProd X X) (rawDiag X) (rawDiag X)) →
        WfMor t Γ X → WfMor u Γ X →
        WfProof h Γ .omega
          (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
          (.comp Γ .top .omega .true (.bang Γ)) →
        WfProof (.diagElim Γ X mono t u h) Γ X t u
    | acNat {E Γ : RawOb} {p : RawMor} {hSurj : RawProof} :
        WfMor p E (rawProd Γ .nat) →
        WfProof hSurj (rawProd Γ .nat) .omega
          (.im E (rawProd Γ .nat) p)
          (.comp (rawProd Γ .nat) .top .omega .true (.bang (rawProd Γ .nat))) →
        WfProof (.acNat E Γ p hSurj) Γ .omega
          (.im (rawSecOb E Γ p) Γ (rawSecProj E Γ p))
          (.comp Γ .top .omega .true (.bang Γ))
end

-- ============================================================
-- Purity (absence of acNat) and structural equality (zero axioms)
-- ============================================================

mutual
  def RawOb.isPure : RawOb → Bool
    | .top => true
    | .fib X Y S f g => X.isPure && Y.isPure && S.isPure && f.isPure && g.isPure
    | .exp Y X => Y.isPure && X.isPure
    | .nat => true
    | .omega => true

  def RawMor.isPure : RawMor → Bool
    | .id X => X.isPure
    | .comp X Y Z f g => X.isPure && Y.isPure && Z.isPure && f.isPure && g.isPure
    | .bang X => X.isPure
    | .pi1 X Y S f g => X.isPure && Y.isPure && S.isPure && f.isPure && g.isPure
    | .pi2 X Y S f g => X.isPure && Y.isPure && S.isPure && f.isPure && g.isPure
    | .fib X Y S Z f g u v p =>
      X.isPure && Y.isPure && S.isPure && Z.isPure &&
      f.isPure && g.isPure && u.isPure && v.isPure && p.isPure
    | .eval X Y => X.isPure && Y.isPure
    | .curry X Y Z f => X.isPure && Y.isPure && Z.isPure && f.isPure
    | .zero => true
    | .suc => true
    | .natRec X z s => X.isPure && z.isPure && s.isPure
    | .true => true
    | .chi X Y f mono => X.isPure && Y.isPure && f.isPure && mono.isPure
    | .omega X Y f mono => X.isPure && Y.isPure && f.isPure && mono.isPure
    | .im E B p => E.isPure && B.isPure && p.isPure
    | .imDescParam P E B Z p f hResp =>
      P.isPure && E.isPure && B.isPure && Z.isPure && p.isPure && f.isPure && hResp.isPure

  def RawProof.isPure : RawProof → Bool
    | .refl X Y f => X.isPure && Y.isPure && f.isPure
    | .sym X Y f g p => X.isPure && Y.isPure && f.isPure && g.isPure && p.isPure
    | .trans X Y f g h p q =>
      X.isPure && Y.isPure && f.isPure && g.isPure && h.isPure && p.isPure && q.isPure
    | .cong X Y Z f₁ f₂ g₁ g₂ p q =>
      X.isPure && Y.isPure && Z.isPure &&
      f₁.isPure && f₂.isPure && g₁.isPure && g₂.isPure && p.isPure && q.isPure
    | .ass X Y Z U f g h =>
      X.isPure && Y.isPure && Z.isPure && U.isPure && f.isPure && g.isPure && h.isPure
    | .leftId X Y f => X.isPure && Y.isPure && f.isPure
    | .rightId X Y f => X.isPure && Y.isPure && f.isPure
    | .term X f g => X.isPure && f.isPure && g.isPure
    | .pi1Pi2 X Y S f g => X.isPure && Y.isPure && S.isPure && f.isPure && g.isPure
    | .fib1 X Y S Z f g u v p =>
      X.isPure && Y.isPure && S.isPure && Z.isPure &&
      f.isPure && g.isPure && u.isPure && v.isPure && p.isPure
    | .fib2 X Y S Z f g u v p =>
      X.isPure && Y.isPure && S.isPure && Z.isPure &&
      f.isPure && g.isPure && u.isPure && v.isPure && p.isPure
    | .fibUnique X Y S Z f g a b p₁ p₂ =>
      X.isPure && Y.isPure && S.isPure && Z.isPure &&
      f.isPure && g.isPure && a.isPure && b.isPure && p₁.isPure && p₂.isPure
    | .curryEval X Y Z f q => X.isPure && Y.isPure && Z.isPure && f.isPure && q.isPure
    | .curryUnique X Y Z f g q p =>
      X.isPure && Y.isPure && Z.isPure && f.isPure && g.isPure && q.isPure && p.isPure
    | .recZ X z s => X.isPure && z.isPure && s.isPure
    | .recS X z s => X.isPure && z.isPure && s.isPure
    | .recUnique X z s f pz ps =>
      X.isPure && z.isPure && s.isPure && f.isPure && pz.isPure && ps.isPure
    | .chiComm X Y f mono => X.isPure && Y.isPure && f.isPure && mono.isPure
    | .omegaFactor X Y f mono => X.isPure && Y.isPure && f.isPure && mono.isPure
    | .chiUnique Y f g u v p₁ p₂ =>
      Y.isPure && f.isPure && g.isPure && u.isPure && v.isPure && p₁.isPure && p₂.isPure
    | .imIntro E B p => E.isPure && B.isPure && p.isPure
    | .imElim E B p ψ h => E.isPure && B.isPure && p.isPure && ψ.isPure && h.isPure
    | .imElimParam P E B p ρ h => P.isPure && E.isPure && B.isPure && p.isPure && ρ.isPure && h.isPure
    | .imDescParamBeta P E B Z p f hResp =>
      P.isPure && E.isPure && B.isPure && Z.isPure && p.isPure && f.isPure && hResp.isPure
    | .diagElim Γ X mono t u h => Γ.isPure && X.isPure && mono.isPure && t.isPure && u.isPure && h.isPure
    | .acNat _ _ _ _ => false
end

@[reducible] def rawObCase {α : Type} (b : RawOb) (dflt : α)
    (onTop : α := dflt)
    (onFib : RawOb → RawOb → RawOb → RawMor → RawMor → α := fun _ _ _ _ _ => dflt)
    (onExp : RawOb → RawOb → α := fun _ _ => dflt)
    (onNat : α := dflt)
    (onOmega : α := dflt) : α :=
  match b with
  | .top => onTop
  | .fib X Y S f g => onFib X Y S f g
  | .exp Y X => onExp Y X
  | .nat => onNat
  | .omega => onOmega

@[reducible] def rawMorCase {α : Type} (b : RawMor) (dflt : α)
    (onId : RawOb → α := fun _ => dflt)
    (onComp : RawOb → RawOb → RawOb → RawMor → RawMor → α := fun _ _ _ _ _ => dflt)
    (onBang : RawOb → α := fun _ => dflt)
    (onPi1 : RawOb → RawOb → RawOb → RawMor → RawMor → α := fun _ _ _ _ _ => dflt)
    (onPi2 : RawOb → RawOb → RawOb → RawMor → RawMor → α := fun _ _ _ _ _ => dflt)
    (onFib : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → α :=
      fun _ _ _ _ _ _ _ _ _ => dflt)
    (onEval : RawOb → RawOb → α := fun _ _ => dflt)
    (onCurry : RawOb → RawOb → RawOb → RawMor → α := fun _ _ _ _ => dflt)
    (onZero : α := dflt)
    (onSuc : α := dflt)
    (onNatRec : RawOb → RawMor → RawMor → α := fun _ _ _ => dflt)
    (onTrue : α := dflt)
    (onChi : RawOb → RawOb → RawMor → RawProof → α := fun _ _ _ _ => dflt)
    (onOmega : RawOb → RawOb → RawMor → RawProof → α := fun _ _ _ _ => dflt)
    (onIm : RawOb → RawOb → RawMor → α := fun _ _ _ => dflt)
    (onImDescParam : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → α :=
      fun _ _ _ _ _ _ _ => dflt) : α :=
  match b with
  | .id X => onId X
  | .comp X Y Z f g => onComp X Y Z f g
  | .bang X => onBang X
  | .pi1 X Y S f g => onPi1 X Y S f g
  | .pi2 X Y S f g => onPi2 X Y S f g
  | .fib X Y S Z f g u v p => onFib X Y S Z f g u v p
  | .eval X Y => onEval X Y
  | .curry X Y Z f => onCurry X Y Z f
  | .zero => onZero
  | .suc => onSuc
  | .natRec X z s => onNatRec X z s
  | .true => onTrue
  | .chi X Y f m => onChi X Y f m
  | .omega X Y f m => onOmega X Y f m
  | .im E B p => onIm E B p
  | .imDescParam P E B Z p f hResp => onImDescParam P E B Z p f hResp

@[reducible] def rawProofCase {α : Type} (b : RawProof) (dflt : α)
    (onRefl : RawOb → RawOb → RawMor → α := fun _ _ _ => dflt)
    (onSym : RawOb → RawOb → RawMor → RawMor → RawProof → α := fun _ _ _ _ _ => dflt)
    (onTrans : RawOb → RawOb → RawMor → RawMor → RawMor → RawProof → RawProof → α :=
      fun _ _ _ _ _ _ _ => dflt)
    (onCong : RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof → α :=
      fun _ _ _ _ _ _ _ _ _ => dflt)
    (onAss : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → α :=
      fun _ _ _ _ _ _ _ => dflt)
    (onLeftId : RawOb → RawOb → RawMor → α := fun _ _ _ => dflt)
    (onRightId : RawOb → RawOb → RawMor → α := fun _ _ _ => dflt)
    (onTerm : RawOb → RawMor → RawMor → α := fun _ _ _ => dflt)
    (onPi1Pi2 : RawOb → RawOb → RawOb → RawMor → RawMor → α := fun _ _ _ _ _ => dflt)
    (onFib1 : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → α :=
      fun _ _ _ _ _ _ _ _ _ => dflt)
    (onFib2 : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → α :=
      fun _ _ _ _ _ _ _ _ _ => dflt)
    (onFibUnique : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof → α :=
      fun _ _ _ _ _ _ _ _ _ _ => dflt)
    (onCurryEval : RawOb → RawOb → RawOb → RawMor → RawProof → α := fun _ _ _ _ _ => dflt)
    (onCurryUnique : RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → RawProof → α :=
      fun _ _ _ _ _ _ _ => dflt)
    (onRecZ : RawOb → RawMor → RawMor → α := fun _ _ _ => dflt)
    (onRecS : RawOb → RawMor → RawMor → α := fun _ _ _ => dflt)
    (onRecUnique : RawOb → RawMor → RawMor → RawMor → RawProof → RawProof → α :=
      fun _ _ _ _ _ _ => dflt)
    (onChiComm : RawOb → RawOb → RawMor → RawProof → α := fun _ _ _ _ => dflt)
    (onOmegaFactor : RawOb → RawOb → RawMor → RawProof → α := fun _ _ _ _ => dflt)
    (onChiUnique : RawOb → RawMor → RawMor → RawMor → RawMor → RawProof → RawProof → α :=
      fun _ _ _ _ _ _ _ => dflt)
    (onImIntro : RawOb → RawOb → RawMor → α := fun _ _ _ => dflt)
    (onImElim : RawOb → RawOb → RawMor → RawMor → RawProof → α := fun _ _ _ _ _ => dflt)
    (onImElimParam : RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → α := fun _ _ _ _ _ _ => dflt)
    (onImDescParamBeta : RawOb → RawOb → RawOb → RawOb → RawMor → RawMor → RawProof → α :=
      fun _ _ _ _ _ _ _ => dflt)
    (onDiagElim : RawOb → RawOb → RawProof → RawMor → RawMor → RawProof → α := fun _ _ _ _ _ _ => dflt)
    (onAcNat : RawOb → RawOb → RawMor → RawProof → α := fun _ _ _ _ => dflt) : α :=
  match b with
  | .refl X Y f => onRefl X Y f
  | .sym X Y f g p => onSym X Y f g p
  | .trans X Y f g h p q => onTrans X Y f g h p q
  | .cong X Y Z f₁ f₂ g₁ g₂ p q => onCong X Y Z f₁ f₂ g₁ g₂ p q
  | .ass X Y Z U f g h => onAss X Y Z U f g h
  | .leftId X Y f => onLeftId X Y f
  | .rightId X Y f => onRightId X Y f
  | .term X f g => onTerm X f g
  | .pi1Pi2 X Y S f g => onPi1Pi2 X Y S f g
  | .fib1 X Y S Z f g u v p => onFib1 X Y S Z f g u v p
  | .fib2 X Y S Z f g u v p => onFib2 X Y S Z f g u v p
  | .fibUnique X Y S Z f g a b p q => onFibUnique X Y S Z f g a b p q
  | .curryEval X Y Z f q => onCurryEval X Y Z f q
  | .curryUnique X Y Z f g q p => onCurryUnique X Y Z f g q p
  | .recZ X z s => onRecZ X z s
  | .recS X z s => onRecS X z s
  | .recUnique X z s f pz ps => onRecUnique X z s f pz ps
  | .chiComm X Y f m => onChiComm X Y f m
  | .omegaFactor X Y f m => onOmegaFactor X Y f m
  | .chiUnique Y f g u v p q => onChiUnique Y f g u v p q
  | .imIntro E B p => onImIntro E B p
  | .imElim E B p ψ h => onImElim E B p ψ h
  | .imElimParam P E B p ρ h => onImElimParam P E B p ρ h
  | .imDescParamBeta P E B Z p f hResp => onImDescParamBeta P E B Z p f hResp
  | .diagElim Γ X mono t u h => onDiagElim Γ X mono t u h
  | .acNat E Γ p h => onAcNat E Γ p h

mutual
  def rawObEq : RawOb → RawOb → Bool
    | .top, b => rawObCase b false (onTop := true)
    | .fib X₁ Y₁ S₁ f₁ g₁, b => rawObCase b false (onFib := fun X₂ Y₂ S₂ f₂ g₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂)
    | .exp Y₁ X₁, b => rawObCase b false (onExp := fun Y₂ X₂ =>
        rawObEq Y₁ Y₂ && rawObEq X₁ X₂)
    | .nat, b => rawObCase b false (onNat := true)
    | .omega, b => rawObCase b false (onOmega := true)

  def rawMorEq : RawMor → RawMor → Bool
    | .id X₁, b => rawMorCase b false (onId := fun X₂ => rawObEq X₁ X₂)
    | .comp X₁ Y₁ Z₁ f₁ g₁, b => rawMorCase b false (onComp := fun X₂ Y₂ Z₂ f₂ g₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq Z₁ Z₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂)
    | .bang X₁, b => rawMorCase b false (onBang := fun X₂ => rawObEq X₁ X₂)
    | .pi1 X₁ Y₁ S₁ f₁ g₁, b => rawMorCase b false (onPi1 := fun X₂ Y₂ S₂ f₂ g₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂)
    | .pi2 X₁ Y₁ S₁ f₁ g₁, b => rawMorCase b false (onPi2 := fun X₂ Y₂ S₂ f₂ g₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂)
    | .fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁, b =>
      rawMorCase b false (onFib := fun X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawObEq Z₁ Z₂ &&
        rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawMorEq u₁ u₂ && rawMorEq v₁ v₂ && rawProofEq p₁ p₂)
    | .eval X₁ Y₁, b => rawMorCase b false (onEval := fun X₂ Y₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂)
    | .curry X₁ Y₁ Z₁ f₁, b => rawMorCase b false (onCurry := fun X₂ Y₂ Z₂ f₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq Z₁ Z₂ && rawMorEq f₁ f₂)
    | .zero, b => rawMorCase b false (onZero := true)
    | .suc, b => rawMorCase b false (onSuc := true)
    | .natRec X₁ z₁ s₁, b => rawMorCase b false (onNatRec := fun X₂ z₂ s₂ =>
        rawObEq X₁ X₂ && rawMorEq z₁ z₂ && rawMorEq s₁ s₂)
    | .true, b => rawMorCase b false (onTrue := true)
    | .chi X₁ Y₁ f₁ m₁, b => rawMorCase b false (onChi := fun X₂ Y₂ f₂ m₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawProofEq m₁ m₂)
    | .omega X₁ Y₁ f₁ m₁, b => rawMorCase b false (onOmega := fun X₂ Y₂ f₂ m₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawProofEq m₁ m₂)
    | .im E₁ B₁ p₁, b => rawMorCase b false (onIm := fun E₂ B₂ p₂ =>
        rawObEq E₁ E₂ && rawObEq B₁ B₂ && rawMorEq p₁ p₂)
    | .imDescParam P₁ E₁ B₁ Z₁ p₁ f₁ h₁, b =>
      rawMorCase b false (onImDescParam := fun P₂ E₂ B₂ Z₂ p₂ f₂ h₂ =>
        rawObEq P₁ P₂ && rawObEq E₁ E₂ && rawObEq B₁ B₂ && rawObEq Z₁ Z₂ &&
        rawMorEq p₁ p₂ && rawMorEq f₁ f₂ && rawProofEq h₁ h₂)

  def rawProofEq : RawProof → RawProof → Bool
    | .refl X₁ Y₁ f₁, b => rawProofCase b false (onRefl := fun X₂ Y₂ f₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂)
    | .sym X₁ Y₁ f₁ g₁ p₁, b => rawProofCase b false (onSym := fun X₂ Y₂ f₂ g₂ p₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawProofEq p₁ p₂)
    | .trans X₁ Y₁ f₁ g₁ h₁ p₁ q₁, b =>
      rawProofCase b false (onTrans := fun X₂ Y₂ f₂ g₂ h₂ p₂ q₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawMorEq h₁ h₂ &&
        rawProofEq p₁ p₂ && rawProofEq q₁ q₂)
    | .cong X₁ Y₁ Z₁ f₁ f₂ g₁ g₂ p₁ q₁, b =>
      rawProofCase b false (onCong := fun X₂ Y₂ Z₂ f₁' f₂' g₁' g₂' p₂ q₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq Z₁ Z₂ &&
        rawMorEq f₁ f₁' && rawMorEq f₂ f₂' && rawMorEq g₁ g₁' && rawMorEq g₂ g₂' &&
        rawProofEq p₁ p₂ && rawProofEq q₁ q₂)
    | .ass X₁ Y₁ Z₁ U₁ f₁ g₁ h₁, b =>
      rawProofCase b false (onAss := fun X₂ Y₂ Z₂ U₂ f₂ g₂ h₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq Z₁ Z₂ && rawObEq U₁ U₂ &&
        rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawMorEq h₁ h₂)
    | .leftId X₁ Y₁ f₁, b => rawProofCase b false (onLeftId := fun X₂ Y₂ f₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂)
    | .rightId X₁ Y₁ f₁, b => rawProofCase b false (onRightId := fun X₂ Y₂ f₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂)
    | .term X₁ f₁ g₁, b => rawProofCase b false (onTerm := fun X₂ f₂ g₂ =>
        rawObEq X₁ X₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂)
    | .pi1Pi2 X₁ Y₁ S₁ f₁ g₁, b =>
      rawProofCase b false (onPi1Pi2 := fun X₂ Y₂ S₂ f₂ g₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂)
    | .fib1 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁, b =>
      rawProofCase b false (onFib1 := fun X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawObEq Z₁ Z₂ &&
        rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawMorEq u₁ u₂ && rawMorEq v₁ v₂ && rawProofEq p₁ p₂)
    | .fib2 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁, b =>
      rawProofCase b false (onFib2 := fun X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawObEq Z₁ Z₂ &&
        rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawMorEq u₁ u₂ && rawMorEq v₁ v₂ && rawProofEq p₁ p₂)
    | .fibUnique X₁ Y₁ S₁ Z₁ f₁ g₁ a₁ b₁ p₁ q₁, b =>
      rawProofCase b false (onFibUnique := fun X₂ Y₂ S₂ Z₂ f₂ g₂ a₂ b₂ p₂ q₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq S₁ S₂ && rawObEq Z₁ Z₂ &&
        rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawMorEq a₁ a₂ && rawMorEq b₁ b₂ &&
        rawProofEq p₁ p₂ && rawProofEq q₁ q₂)
    | .curryEval X₁ Y₁ Z₁ f₁ q₁, b =>
      rawProofCase b false (onCurryEval := fun X₂ Y₂ Z₂ f₂ q₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq Z₁ Z₂ && rawMorEq f₁ f₂ && rawProofEq q₁ q₂)
    | .curryUnique X₁ Y₁ Z₁ f₁ g₁ q₁ p₁, b =>
      rawProofCase b false (onCurryUnique := fun X₂ Y₂ Z₂ f₂ g₂ q₂ p₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawObEq Z₁ Z₂ &&
        rawMorEq f₁ f₂ && rawMorEq g₁ g₂ && rawProofEq q₁ q₂ && rawProofEq p₁ p₂)
    | .recZ X₁ z₁ s₁, b => rawProofCase b false (onRecZ := fun X₂ z₂ s₂ =>
        rawObEq X₁ X₂ && rawMorEq z₁ z₂ && rawMorEq s₁ s₂)
    | .recS X₁ z₁ s₁, b => rawProofCase b false (onRecS := fun X₂ z₂ s₂ =>
        rawObEq X₁ X₂ && rawMorEq z₁ z₂ && rawMorEq s₁ s₂)
    | .recUnique X₁ z₁ s₁ f₁ pz₁ ps₁, b =>
      rawProofCase b false (onRecUnique := fun X₂ z₂ s₂ f₂ pz₂ ps₂ =>
        rawObEq X₁ X₂ && rawMorEq z₁ z₂ && rawMorEq s₁ s₂ && rawMorEq f₁ f₂ &&
        rawProofEq pz₁ pz₂ && rawProofEq ps₁ ps₂)
    | .chiComm X₁ Y₁ f₁ m₁, b => rawProofCase b false (onChiComm := fun X₂ Y₂ f₂ m₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawProofEq m₁ m₂)
    | .omegaFactor X₁ Y₁ f₁ m₁, b =>
      rawProofCase b false (onOmegaFactor := fun X₂ Y₂ f₂ m₂ =>
        rawObEq X₁ X₂ && rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawProofEq m₁ m₂)
    | .chiUnique Y₁ f₁ g₁ u₁ v₁ p₁ q₁, b =>
      rawProofCase b false (onChiUnique := fun Y₂ f₂ g₂ u₂ v₂ p₂ q₂ =>
        rawObEq Y₁ Y₂ && rawMorEq f₁ f₂ && rawMorEq g₁ g₂ &&
        rawMorEq u₁ u₂ && rawMorEq v₁ v₂ && rawProofEq p₁ p₂ && rawProofEq q₁ q₂)
    | .imIntro E₁ B₁ p₁, b => rawProofCase b false (onImIntro := fun E₂ B₂ p₂ =>
        rawObEq E₁ E₂ && rawObEq B₁ B₂ && rawMorEq p₁ p₂)
    | .imElim E₁ B₁ p₁ ψ₁ h₁, b =>
      rawProofCase b false (onImElim := fun E₂ B₂ p₂ ψ₂ h₂ =>
        rawObEq E₁ E₂ && rawObEq B₁ B₂ && rawMorEq p₁ p₂ && rawMorEq ψ₁ ψ₂ && rawProofEq h₁ h₂)
    | .imElimParam P₁ E₁ B₁ p₁ ρ₁ h₁, b =>
      rawProofCase b false (onImElimParam := fun P₂ E₂ B₂ p₂ ρ₂ h₂ =>
        rawObEq P₁ P₂ && rawObEq E₁ E₂ && rawObEq B₁ B₂ &&
        rawMorEq p₁ p₂ && rawMorEq ρ₁ ρ₂ && rawProofEq h₁ h₂)
    | .imDescParamBeta P₁ E₁ B₁ Z₁ p₁ f₁ h₁, b =>
      rawProofCase b false (onImDescParamBeta := fun P₂ E₂ B₂ Z₂ p₂ f₂ h₂ =>
        rawObEq P₁ P₂ && rawObEq E₁ E₂ && rawObEq B₁ B₂ && rawObEq Z₁ Z₂ &&
        rawMorEq p₁ p₂ && rawMorEq f₁ f₂ && rawProofEq h₁ h₂)
    | .diagElim Γ₁ X₁ m₁ t₁ u₁ h₁, b =>
      rawProofCase b false (onDiagElim := fun Γ₂ X₂ m₂ t₂ u₂ h₂ =>
        rawObEq Γ₁ Γ₂ && rawObEq X₁ X₂ && rawProofEq m₁ m₂ &&
        rawMorEq t₁ t₂ && rawMorEq u₁ u₂ && rawProofEq h₁ h₂)
    | .acNat E₁ Γ₁ p₁ h₁, b =>
      rawProofCase b false (onAcNat := fun E₂ Γ₂ p₂ h₂ =>
        rawObEq E₁ E₂ && rawObEq Γ₁ Γ₂ && rawMorEq p₁ p₂ && rawProofEq h₁ h₂)
end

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

mutual
  theorem rawObEq_eq : ∀ {a b : RawOb}, rawObEq a b = true → a = b
    | .top, .top, _ => rfl
    | .fib X₁ Y₁ S₁ f₁ g₁, .fib X₂ Y₂ S₂ f₂ g₂, h => by
      have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
      have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
      have h3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
      have h4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
      have h5 := rawMorEq_eq (bool_and_right' h)
      subst h1 h2 h3 h4 h5; rfl
    | .exp Y₁ X₁, .exp Y₂ X₂, h => by
      have h1 := rawObEq_eq (bool_and_left' h)
      have h2 := rawObEq_eq (bool_and_right' h)
      subst h1 h2; rfl
    | .nat, .nat, _ => rfl
    | .omega, .omega, _ => rfl
    | .top, .fib _ _ _ _ _, h | .top, .exp _ _, h | .top, .nat, h | .top, .omega, h
    | .fib _ _ _ _ _, .top, h | .fib _ _ _ _ _, .exp _ _, h | .fib _ _ _ _ _, .nat, h | .fib _ _ _ _ _, .omega, h
    | .exp _ _, .top, h | .exp _ _, .fib _ _ _ _ _, h | .exp _ _, .nat, h | .exp _ _, .omega, h
    | .nat, .top, h | .nat, .fib _ _ _ _ _, h | .nat, .exp _ _, h | .nat, .omega, h
    | .omega, .top, h | .omega, .fib _ _ _ _ _, h | .omega, .exp _ _, h | .omega, .nat, h =>
      Bool.noConfusion h

  theorem rawMorEq_eq : ∀ {a b : RawMor}, rawMorEq a b = true → a = b
    | .id X₁, b, h => by
      cases b with
      | id X₂ => exact congrArg RawMor.id (rawObEq_eq h)
      | _ => exact Bool.noConfusion h
    | .comp X₁ Y₁ Z₁ f₁ g₁, b, h => by
      cases b with
      | comp X₂ Y₂ Z₂ f₂ g₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h5 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4 h5; rfl
      | _ => exact Bool.noConfusion h
    | .bang X₁, b, h => by
      cases b with
      | bang X₂ => exact congrArg RawMor.bang (rawObEq_eq h)
      | _ => exact Bool.noConfusion h
    | .pi1 X₁ Y₁ S₁ f₁ g₁, b, h => by
      cases b with
      | pi1 X₂ Y₂ S₂ f₂ g₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h5 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4 h5; rfl
      | _ => exact Bool.noConfusion h
    | .pi2 X₁ Y₁ S₁ f₁ g₁, b, h => by
      cases b with
      | pi2 X₂ Y₂ S₂ f₂ g₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h5 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4 h5; rfl
      | _ => exact Bool.noConfusion h
    | .fib X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁, b, h => by
      cases b with
      | fib X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have h3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))
        have h4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have h5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have h6 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h7 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h8 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h9 := rawProofEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl
      | _ => exact Bool.noConfusion h
    | .eval X₁ Y₁, b, h => by
      cases b with
      | eval X₂ Y₂ =>
        have h1 := rawObEq_eq (bool_and_left' h)
        have h2 := rawObEq_eq (bool_and_right' h)
        subst h1 h2; rfl
      | _ => exact Bool.noConfusion h
    | .curry X₁ Y₁ Z₁ f₁, b, h => by
      cases b with
      | curry X₂ Y₂ Z₂ f₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' h)))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h3 := rawObEq_eq (bool_and_right' (bool_and_left' h))
        have h4 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4; rfl
      | _ => exact Bool.noConfusion h
    | .zero, b, h => by
      cases b with
      | zero => rfl
      | _ => exact Bool.noConfusion h
    | .suc, b, h => by
      cases b with
      | suc => rfl
      | _ => exact Bool.noConfusion h
    | .natRec X₁ z₁ s₁, b, h => by
      cases b with
      | natRec X₂ z₂ s₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have h2 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h3 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3; rfl
      | _ => exact Bool.noConfusion h
    | .true, b, h => by
      cases b with
      | «true» => rfl
      | _ => exact Bool.noConfusion h
    | .chi X₁ Y₁ f₁ m₁, b, h => by
      cases b with
      | chi X₂ Y₂ f₂ m₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' h)))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h3 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h4 := rawProofEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4; rfl
      | _ => exact Bool.noConfusion h
    | .omega X₁ Y₁ f₁ m₁, b, h => by
      cases b with
      | omega X₂ Y₂ f₂ m₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' h)))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h3 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h4 := rawProofEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4; rfl
      | _ => exact Bool.noConfusion h
    | .im E₁ B₁ p₁, b, h => by
      cases b with
      | im E₂ B₂ p₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' h))
        have h3 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3; rfl
      | _ => exact Bool.noConfusion h
    | .imDescParam P₁ E₁ B₁ Z₁ p₁ f₁ h₁, b, h => by
      cases b with
      | imDescParam P₂ E₂ B₂ Z₂ p₂ f₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c7 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7; rfl
      | _ => exact Bool.noConfusion h

  theorem rawProofEq_eq : ∀ {a b : RawProof}, rawProofEq a b = true → a = b
    | .refl X₁ Y₁ f₁, b, h => by
      cases b with
      | refl X₂ Y₂ f₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' h))
        have h3 := rawMorEq_eq (bool_and_right' h)
        subst h1 h2 h3; rfl
      | _ => exact Bool.noConfusion h
    | .sym X₁ Y₁ f₁ g₁ p₁, b, h => by
      cases b with
      | sym X₂ Y₂ f₂ g₂ p₂ =>
        have h1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have h3 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have h4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have h5 := rawProofEq_eq (bool_and_right' h)
        subst h1 h2 h3 h4 h5; rfl
      | _ => exact Bool.noConfusion h
    | .trans X₁ Y₁ f₁ g₁ h₁ p₁ q₁, b, h => by
      cases b with
      | trans X₂ Y₂ f₂ g₂ h₂ p₂ q₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c6 := rawProofEq_eq (bool_and_right' (bool_and_left' h))
        have c7 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7; rfl
      | _ => exact Bool.noConfusion h
    | .cong X₁ Y₁ Z₁ f₁ f₂ g₁ g₂ p₁ q₁, b, h => by
      cases b with
      | cong X₂ Y₂ Z₂ f₁' f₂' g₁' g₂' p₂ q₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c7 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c8 := rawProofEq_eq (bool_and_right' (bool_and_left' h))
        have c9 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7 c8 c9; rfl
      | _ => exact Bool.noConfusion h
    | .ass X₁ Y₁ Z₁ U₁ f₁ g₁ h₁, b, h => by
      cases b with
      | ass X₂ Y₂ Z₂ U₂ f₂ g₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c7 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7; rfl
      | _ => exact Bool.noConfusion h
    | .leftId X₁ Y₁ f₁, b, h => by
      cases b with
      | leftId X₂ Y₂ f₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' h))
        have c3 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3; rfl
      | _ => exact Bool.noConfusion h
    | .rightId X₁ Y₁ f₁, b, h => by
      cases b with
      | rightId X₂ Y₂ f₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' h))
        have c3 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3; rfl
      | _ => exact Bool.noConfusion h
    | .term X₁ f₁ g₁, b, h => by
      cases b with
      | term X₂ f₂ g₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have c2 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c3 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3; rfl
      | _ => exact Bool.noConfusion h
    | .pi1Pi2 X₁ Y₁ S₁ f₁ g₁, b, h => by
      cases b with
      | pi1Pi2 X₂ Y₂ S₂ f₂ g₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c5 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5; rfl
      | _ => exact Bool.noConfusion h
    | .fib1 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁, b, h => by
      cases b with
      | fib1 X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))
        have c4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c7 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c8 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c9 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7 c8 c9; rfl
      | _ => exact Bool.noConfusion h
    | .fib2 X₁ Y₁ S₁ Z₁ f₁ g₁ u₁ v₁ p₁, b, h => by
      cases b with
      | fib2 X₂ Y₂ S₂ Z₂ f₂ g₂ u₂ v₂ p₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))
        have c4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c7 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c8 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c9 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7 c8 c9; rfl
      | _ => exact Bool.noConfusion h
    | .fibUnique X₁ Y₁ S₁ Z₁ f₁ g₁ a₁ b₁ p₁ q₁, b, h => by
      cases b with
      | fibUnique X₂ Y₂ S₂ Z₂ f₂ g₂ a₂ b₂ p₂ q₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))))
        have c4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c7 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c8 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c9 := rawProofEq_eq (bool_and_right' (bool_and_left' h))
        have c10 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7 c8 c9 c10; rfl
      | _ => exact Bool.noConfusion h
    | .curryEval X₁ Y₁ Z₁ f₁ q₁, b, h => by
      cases b with
      | curryEval X₂ Y₂ Z₂ f₂ q₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c5 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5; rfl
      | _ => exact Bool.noConfusion h
    | .curryUnique X₁ Y₁ Z₁ f₁ g₁ q₁ p₁, b, h => by
      cases b with
      | curryUnique X₂ Y₂ Z₂ f₂ g₂ q₂ p₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c6 := rawProofEq_eq (bool_and_right' (bool_and_left' h))
        have c7 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7; rfl
      | _ => exact Bool.noConfusion h
    | .recZ X₁ z₁ s₁, b, h => by
      cases b with
      | recZ X₂ z₂ s₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have c2 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c3 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3; rfl
      | _ => exact Bool.noConfusion h
    | .recS X₁ z₁ s₁, b, h => by
      cases b with
      | recS X₂ z₂ s₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have c2 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c3 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3; rfl
      | _ => exact Bool.noConfusion h
    | .recUnique X₁ z₁ s₁ f₁ pz₁ ps₁, b, h => by
      cases b with
      | recUnique X₂ z₂ s₂ f₂ pz₂ ps₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c2 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c5 := rawProofEq_eq (bool_and_right' (bool_and_left' h))
        have c6 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6; rfl
      | _ => exact Bool.noConfusion h
    | .chiComm X₁ Y₁ f₁ m₁, b, h => by
      cases b with
      | chiComm X₂ Y₂ f₂ m₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' h)))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c4 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4; rfl
      | _ => exact Bool.noConfusion h
    | .omegaFactor X₁ Y₁ f₁ m₁, b, h => by
      cases b with
      | omegaFactor X₂ Y₂ f₂ m₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' h)))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c4 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4; rfl
      | _ => exact Bool.noConfusion h
    | .chiUnique Y₁ f₁ g₁ u₁ v₁ p₁ q₁, b, h => by
      cases b with
      | chiUnique Y₂ f₂ g₂ u₂ v₂ p₂ q₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c2 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c6 := rawProofEq_eq (bool_and_right' (bool_and_left' h))
        have c7 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7; rfl
      | _ => exact Bool.noConfusion h
    | .imIntro E₁ B₁ p₁, b, h => by
      cases b with
      | imIntro E₂ B₂ p₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' h))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' h))
        have c3 := rawMorEq_eq (bool_and_right' h)
        subst c1 c2 c3; rfl
      | _ => exact Bool.noConfusion h
    | .imElim E₁ B₁ p₁ ψ₁ h₁, b, h => by
      cases b with
      | imElim E₂ B₂ p₂ ψ₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c5 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5; rfl
      | _ => exact Bool.noConfusion h
    | .imElimParam P₁ E₁ B₁ p₁ ρ₁ h₁, b, h => by
      cases b with
      | imElimParam P₂ E₂ B₂ p₂ ρ₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c6 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6; rfl
      | _ => exact Bool.noConfusion h
    | .imDescParamBeta P₁ E₁ B₁ Z₁ p₁ f₁ h₁, b, h => by
      cases b with
      | imDescParamBeta P₂ E₂ B₂ Z₂ p₂ f₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))))))
        have c3 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c4 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c6 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c7 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6 c7; rfl
      | _ => exact Bool.noConfusion h
    | .diagElim Γ₁ X₁ m₁ t₁ u₁ h₁, b, h => by
      cases b with
      | diagElim Γ₂ X₂ m₂ t₂ u₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h)))))
        have c3 := rawProofEq_eq (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))))
        have c4 := rawMorEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c5 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c6 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4 c5 c6; rfl
      | _ => exact Bool.noConfusion h
    | .acNat E₁ Γ₁ p₁ h₁, b, h => by
      cases b with
      | acNat E₂ Γ₂ p₂ h₂ =>
        have c1 := rawObEq_eq (bool_and_left' (bool_and_left' (bool_and_left' h)))
        have c2 := rawObEq_eq (bool_and_right' (bool_and_left' (bool_and_left' h)))
        have c3 := rawMorEq_eq (bool_and_right' (bool_and_left' h))
        have c4 := rawProofEq_eq (bool_and_right' h)
        subst c1 c2 c3 c4; rfl
      | _ => exact Bool.noConfusion h
end

end Protop
