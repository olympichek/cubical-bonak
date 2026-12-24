# Leibniz equality

A path from $x$ to $y$ transports elements of $P(x)$ to $P(y)$ for every small family $P$. The **Leibniz principle** `Leibniz` says that this canonical map is an equivalence. The form `SplitLeibniz` asks for a chosen preimage with its equation. Both formulations are [logically equivalent to relational parametricity](#relational-parametricity) and follow from [univalent parametricity](#univalent-parametricity).

```agda
module Bonak.Parametricity.Leibniz where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp⊥; isProp→isSet; isSet; isSet⊤; isSet⊎)
open import Bonak.Lib.Equiv using
  (J; Path; _≃_; equiv; iso; isEquiv; equiv-proof; fiber; pathToEquiv;
   ua; ua-gluePt; ua-unglue)
open import Bonak.Lib.Relations using (Rigid)
open import Bonak.Parametricity.Universe using (Class)
import Bonak.Lib.Identity as Id

LeibnizEq : (A : Set) → A → A → Set₁
LeibnizEq A x y = (P : A → Set) → P x → P y

encode : (A : Set) (x y : A) → x ≡ y → LeibnizEq A x y
encode A x y p P = subst P p

Leibniz : Set₁
Leibniz = (A : Set) (x y : A) → isEquiv (encode A x y)

SplitLeibniz : Set₁
SplitLeibniz = (A : Set) (x y : A) (e : LeibnizEq A x y) → fiber (encode A x y) e

preimage : Leibniz → SplitLeibniz
preimage l A x y e = fst (equiv-proof (l A x y) e)
```

## Relational parametricity

Following [Abel et al., §5](https://doi.org/10.1017/S0956796820000155), `ParamL` asks every Leibniz operation to preserve every small relation between two families. The relation may vary with the index. Ordinary transport preserves it by transporting the witness along the two paths of inputs. A chosen preimage then suffices for an arbitrary operation.

```agda
ParamL : Set₁
ParamL = (A : Set) (x y : A) (e : LeibnizEq A x y)
  (P Q : A → Set) (R : (z : A) → P z → Q z → Set) (v : P x) (w : Q x) →
  R x v w → R y (e P v) (e Q w)

SplitLeibniz→ParamL : SplitLeibniz → ParamL
SplitLeibniz→ParamL l A x y e P Q R v w r =
  let p , eq = l A x y e
  in subst (λ u → R y (u P v) (u Q w)) eq
    (transport (λ i → R (p i) (subst-filler P p v i) (subst-filler Q p w i)) r)

Leibniz→ParamL : Leibniz → ParamL
Leibniz→ParamL l = SplitLeibniz→ParamL (preimage l)
```

For the converse, take the graph of a map of families. Preservation of this relation says exactly that the operation commutes with the map.

```agda
Naturality : Set₁
Naturality = (A : Set) (x y : A) (e : LeibnizEq A x y)
  (P Q : A → Set) (f : ∀ z → P z → Q z) (v : P x) →
  f y (e P v) ≡ e Q (f x v)

ParamL→Naturality : ParamL → Naturality
ParamL→Naturality r A x y e P Q f v =
  r A x y e P Q (λ z u w → f z u ≡ w) v (f x v) refl
```

Evaluate a Leibniz operation on the family of paths from `x` to recover a path. Path induction gives the first inverse law. For the other, apply naturality to the map sending each path to transport of the chosen input. Transport along reflexivity computes up to `transportRefl`.

```agda
decode : {A : Set} {x y : A} → LeibnizEq A x y → x ≡ y
decode {x = x} e = e (x ≡_) refl

decode-encode : {A : Set} {x y : A} (p : x ≡ y) → decode (encode A x y p) ≡ p
decode-encode {A} {x} =
  J (λ y p → decode (encode A x y p) ≡ p) (transportRefl refl)

encode-decode : Naturality → {A : Set} {x y : A} (e : LeibnizEq A x y) →
  encode A x y (decode e) ≡ e
encode-decode n {A} {x} {y} e i P v =
  (n A x y e (x ≡_) P (λ z p → subst P p v) refl ∙ cong (e P) (transportRefl v)) i

Naturality→Leibniz : Naturality → Leibniz
Naturality→Leibniz n A x y =
  snd (equiv (iso (encode A x y) decode decode-encode (encode-decode n)))

ParamL→Leibniz : ParamL → Leibniz
ParamL→Leibniz r = Naturality→Leibniz (ParamL→Naturality r)

ParamL→SplitLeibniz : ParamL → SplitLeibniz
ParamL→SplitLeibniz r = preimage (ParamL→Leibniz r)

SplitLeibniz→Leibniz : SplitLeibniz → Leibniz
SplitLeibniz→Leibniz l = ParamL→Leibniz (SplitLeibniz→ParamL l)

ParamL↔SplitLeibniz : (ParamL → SplitLeibniz) × (SplitLeibniz → ParamL)
ParamL↔SplitLeibniz = ParamL→SplitLeibniz , SplitLeibniz→ParamL

ParamL↔Leibniz : (ParamL → Leibniz) × (Leibniz → ParamL)
ParamL↔Leibniz = ParamL→Leibniz , Leibniz→ParamL
```

## Naturality and the endpoint rule

Apply naturality to two copies of $A$. On the first copy a family records paths, and on the second it carries a free type argument. Changing the free argument from empty to unit leaves the observed path unchanged.

```agda
module _ (L : SplitLeibniz) where
  natural : {A : Set} {x y : A} (e : LeibnizEq A x y)
    (P Q : A → Set) (u : ∀ a → P a → Q a) (v : P x) →
    u y (e P v) ≡ e Q (u x v)
  natural {A} {x} {y} = ParamL→Naturality (SplitLeibniz→ParamL L) A x y

  endpoints : {A : Set} {x y : A} (r : Set → x ≡ y) → r ⊥ ≡ r ⊤
  endpoints {A} {x} {y} r = sym (decode-encode (r ⊥)) ∙
      natural {A = K} {x = x , false} {y = y , false} e (T ⊥) (T ⊤) u refl
      ∙ decode-encode (r ⊤)
    where
    K = Σ A (λ _ → Bool)
    T : Set → K → Set
    T X (a , false) = x ≡ a
    T X (a , true) = X
    u : ∀ a → T ⊥ a → T ⊤ a
    u (a , false) p = p
    u (a , true) ()
    e : LeibnizEq K (x , false) (y , false)
    e P = subst (λ a → P (a , false)) (r (P (x , true)))
```

## Inductive identities

Converting a path to an inductive identity preserves transport up to a path. Thus the same assumption supplies the endpoint rule for inductive identities.

```agda
Endpoint : Set₁
Endpoint = (A : Set) (x y : A) (f : Set → x Id.≡ y) → f ⊥ Id.≡ f ⊤

endpoint : SplitLeibniz → Endpoint
endpoint l A x y f = Id.identity
  (sym (Id.round (f ⊥)) ∙ cong Id.identity (endpoints l (λ X → Id.line (f X)))
   ∙ Id.round (f ⊤))
```

## Factoring a map with cubical paths

For $f : R → A$, use the intermediate type of pairs of $a : A$ and a function from the index type to the fibre over $a$. Projection is an equivalence at the empty index. Insertion is an equivalence at the unit index.

```agda
module PathSpan {R A : Set} (f : R → A) where
  C : Set → Set
  C T = Σ[ a ∈ A ] (T → fiber f a)

  put : (T : Set) → R → C T
  put T r = f r , λ _ → r , refl

  atZero : C ⊥ ≃ A
  atZero = equiv (iso fst (λ a → a , λ ())
    (λ { (a , h) i → a , funExtP {u = λ ()} {v = h} (λ ()) i }) (λ _ → refl))

  one : R ≃ C ⊤
  one = equiv (iso (put ⊤) (λ w → w .snd tt .fst) (λ _ → refl) sec)
    where
    sec : (w : C ⊤) → put ⊤ (w .snd tt .fst) ≡ w
    sec (a , h) i = h tt .snd i , λ _ → h tt .fst , λ j → h tt .snd (i ∧ j)
```

## Univalent parametricity

[Lord’s univalent parametricity axiom](https://arxiv.org/abs/2612.30913v1) pairs small univalence with superconnectedness of the universe. Superconnectedness says that for each small target, sending a point to the constant function on the universe is an equivalence. In particular every function from the universe to a small type agrees at the empty and unit types.

```agda
constant : {A : Set} → A → Set → A
constant a _ = a

Superconnected : Set₁
Superconnected = (A : Set) → isEquiv (constant {A})

UPA : Set₁
UPA = ((X Y : Set) → isEquiv (pathToEquiv {A = X} {B = Y})) × Superconnected
```

To prove naturality for a map `f`, factor it pointwise using [the intermediate type](#factoring-a-map-with-cubical-paths). Apply `e` to the intermediate family and project back to the fixed small type `Q y`. The unit endpoint gives the left side of naturality, and the empty endpoint gives the right side. Cubical univalence supplies the paths identifying both endpoints, so the proof needs only the superconnectedness component of `UPA`.

```agda
Superconnected→Naturality : Superconnected → Naturality
Superconnected→Naturality sc A x y e P Q f v = atUnit ∙ uniform ∙ atEmpty
  where
  module V (z : A) = PathSpan (f z)

  observe : Set → Q y
  observe T = fst (e (λ z → V.C z T) (V.put x T v))

  uniform : observe ⊤ ≡ observe ⊥
  uniform = let _ , p = fst (equiv-proof (sc (Q y)) observe)
            in sym (cong (λ h → h ⊤) p) ∙ cong (λ h → h ⊥) p

  atUnit : f y (e P v) ≡ observe ⊤
  atUnit i = fst (ua-unglue (V.one y) i
    (e (λ z → ua (V.one z) i) (ua-gluePt (V.one x) i v)))

  atEmpty : observe ⊥ ≡ e Q (f x v)
  atEmpty i = ua-unglue (V.atZero y) i
    (e (λ z → ua (V.atZero z) i) (ua-gluePt (V.atZero x) i (V.put x ⊥ v)))

Superconnected→Leibniz : Superconnected → Leibniz
Superconnected→Leibniz sc = Naturality→Leibniz (Superconnected→Naturality sc)

UPA→Leibniz : UPA → Leibniz
UPA→Leibniz u = Superconnected→Leibniz (snd u)

UPA→SplitLeibniz : UPA → SplitLeibniz
UPA→SplitLeibniz u = preimage (UPA→Leibniz u)

UPA→ParamL : UPA → ParamL
UPA→ParamL u = SplitLeibniz→ParamL (UPA→SplitLeibniz u)
```

## Formal labels

A name picks an argument of the variable type of labels. The names form a set, while the labels range over all types in a universe.

```agda
record Names : Set₁ where
  constructor names
  field
    N : Set
    disc : isSet N
open Names public

extra : Names → Names
extra J = names (N J ⊎ ⊤) (isSet⊎ (disc J) isSet⊤)

none : Names
none = names ⊥ (isProp→isSet isProp⊥)
```

## Factoring inside a universe

The rest of this page works over the universe of a [class](/Bonak/Parametricity/Universe.lagda.md) `V` of small types, and all families of fillers consist of codes of `V`. The intermediate types of the factorization belong to `V` as well, because the small type `T` occurs only as the index of a product. The endpoint rule therefore applies with `T` ranging over all small types, for any choice of `V`.

```agda
module Within (V : Class) where
  open Class V

  module CodeSpan {R A : Universe} (f : Dom R → Dom A) where
    open PathSpan f public
    span : Set → Universe
    span T = C T , containsΣ (snd A) λ a → containsΠ λ _ →
      containsΣ (snd R) λ r → contains≡ (snd A) (f r) a

    onePath : R ≡ span ⊤
    onePath = code≡ (ua one)

    zeroPath : span ⊥ ≡ A
    zeroPath = code≡ (ua atZero)
```

## Weakening

Adding a family with specified inputs preserves rigidity of an earlier section. Apply the endpoint rule to the observed loop while [factoring the map](#factoring-inside-a-universe) from the given family to the terminal family.

```agda
  module Weaken {Γ : Set₁} (B S : Γ → Set) (b : (γ : Γ) → S γ → B γ)
                (X : Γ → Set) (x : ∀ γ → X γ) where
    old : (γ : Γ) (A : B γ → Universe) (a : (s : S γ) → Dom (A (b γ s))) → X γ
    old γ _ _ = x γ

    weaken : SplitLeibniz → Rigid x → Rigid old
    weaken L h p i j γ A a = proof γ A a i j
      where
      atUnit : (γ : Γ) → (λ j → p j γ (λ _ → `⊤) (λ _ → tt)) ≡ refl
      atUnit γ k j = h (λ m δ → p m δ (λ _ → `⊤) (λ _ → tt)) k j γ
      proof : (γ : Γ) (A : B γ → Universe) (a : ∀ s → Dom (A (b γ s))) →
              (λ j → p j γ A a) ≡ refl
      proof γ A a = toOne ∙ sym (endpoints L observe) ∙ toZero ∙ atUnit γ
        where
        module W (y : B γ) = CodeSpan {A y} {`⊤} (λ _ → tt)
        observe : Set → x γ ≡ x γ
        observe T j = p j γ (λ y → W.span y T) (λ s → W.put (b γ s) T (a s))
        toOne : (λ j → p j γ A a) ≡ observe ⊤
        toOne i j = p j γ (λ y → W.onePath y i)
          (λ s → ua-gluePt (W.one (b γ s)) i (a s))
        toZero : observe ⊥ ≡ (λ j → p j γ (λ _ → `⊤) (λ _ → tt))
        toZero i j = p j γ (λ y → W.zeroPath y i)
          (λ s → ua-gluePt (W.atZero (b γ s)) i (W.put (b γ s) ⊥ (a s)))
```

## Selecting a cell

For a row with boundary map `b`, the fibre of `b` over a boundary is the free choice of a filler. It belongs to `V` when the types of positions and boundaries do. An assignment of fillers gives a map from this free family to the assigned one. We observe both the selected boundary and its filler so that projection always lands in a fixed small type.

```agda
  module Choose (B S : Universe) (b : Dom S → Dom B) (t : Dom S) where
    Input : (Dom B → Universe) → Set
    Input A = (s : Dom S) → Dom (A (b s))

    Free : Dom B → Universe
    Free y = fiber b y , containsΣ (snd S) λ s → contains≡ (snd B) (b s) y
    generators : Input Free
    generators s = s , refl

    Cell : (Dom B → Universe) → Set
    Cell A = Σ (Dom B) (λ y → Dom (A y))
    Loop : Set₁
    Loop = (A : Dom B → Universe) (a : Input A) → Path (Cell A) (b t , a t) (b t , a t)

    module _ (L : SplitLeibniz) (k : Loop) (A : Dom B → Universe) (a : Input A) where
      f : (y : Dom B) → Dom (Free y) → Dom (A y)
      f y (s , p) = subst (λ z → Dom (A z)) p (a s)
      module W (y : Dom B) = CodeSpan {Free y} {A y} (f y)
      w : (T : Set) → Input (λ y → W.span y T)
      w T s = W.put (b s) T (generators s)
      v : Input A
      v s = f (b s) (generators s)

      map : Cell Free → Cell A
      map (y , r) = y , f y r

      observe : Set → Path (Cell A) (b t , v t) (b t , v t)
      observe T j = let y , z = k (λ y → W.span y T) (w T) j in y , z .fst
      fromOne : cong map (k Free generators) ≡ observe ⊤
      fromOne i j =
        let y , z = k (λ u → W.onePath u i)
                      (λ s → ua-gluePt (W.one (b s)) i (generators s)) j
        in y , ua-unglue (W.one y) i z .fst

      fromZero : observe ⊥ ≡ k A v
      fromZero i j =
        let y , z = k (λ u → W.zeroPath u i)
                      (λ s → ua-gluePt (W.atZero (b s)) i (w ⊥ s)) j
        in y , ua-unglue (W.atZero y) i z

      transfer : k Free generators ≡ refl → k A a ≡ refl
      transfer c = subst (λ u → k A u ≡ refl) (funExtP λ s → transportRefl (a s))
        (sym fromZero ∙ endpoints L observe ∙ sym fromOne ∙ cong (cong map) c)
```

## Rigidity of a selection

The total space of the free family retracts onto the type of positions. A loop at a selected position therefore controls a loop at the selected boundary and filler together.

```agda
  module Row {Γ : Set₁} (B S : Γ → Universe) (b : (γ : Γ) → Dom (S γ) → Dom (B γ))
             (t : (γ : Γ) → Dom (S γ)) where
    module C (γ : Γ) = Choose (B γ) (S γ) (b γ) (t γ)
    choose : (γ : Γ) (A : Dom (B γ) → Universe) (a : C.Input γ A) → C.Cell γ A
    choose γ A a = b γ (t γ) , a (t γ)

    projection : SplitLeibniz → Rigid t → Rigid choose
    projection L ht p i j γ A a =
      C.transfer γ L (λ X u l → p l γ X u) A a (λ r s → q γ r s) i j
      where
      loop : (x : Γ) → let u = choose x (C.Free x) (C.generators x) in u ≡ u
      loop x m = p m x (C.Free x) (C.generators x)
      q : (x : Γ) → loop x ≡ refl
      q x = collapse ∙ finish
        where
        finish : (λ m → b x (loop x m .snd .fst) , loop x m .snd .fst , refl) ≡ refl
        finish i m = let s = ht (λ j δ → loop δ j .snd .fst) i m x in b x s , s , refl
        collapse : loop x ≡ (λ m → b x (loop x m .snd .fst) , loop x m .snd .fst , refl)
        collapse i m = let y , s , e = loop x m in e (~ i) , s , λ j → e (~ i ∧ j)
```

The first application selects a label by its name. The names form a set, so they have a code in `V`.

```agda
  Arg : Names → Universe → Set
  Arg J T = N J → Dom T

  select : (H J : Names) → SplitLeibniz → (f : N J → N H) →
    Rigid {A = (T : Universe) → Arg H T → Arg J T} (λ T c j → c (f j))
  select H J L f p i j T c t =
    M.transfer L k (λ _ → T) c centre i j .snd
    where
    module M = Choose `⊤ (`Set (N H) (disc H)) (λ _ → tt) (f t)
    k : M.Loop
    k A a r = tt , p r (A tt) a t
    centre : k M.Free M.generators ≡ refl
    centre r s = tt , disc H (f t) (f t)
      (λ a → p a (M.Free tt) M.generators t .fst) refl r s , refl
```
