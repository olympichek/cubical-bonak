# Cubical prelude

This module collects path operations, truncation lemmas and the types of sets and groupoids using Agda’s built-in cubical primitives.

```agda
module Bonak.Lib.Prelude where

open import Agda.Primitive public
  using (Level; lzero; lsuc; _⊔_; Set)
open import Agda.Primitive.Cubical public
  renaming ( primIMin to infixr 20 _∧_ ; primIMax to infixr 20 _∨_
           ; primINeg to infix 30 ~_ ; primTransp to transp
           ; primHComp to hcomp′ ; primComp to comp′ )
  using    ( I; i0; i1; Partial; IsOne; itIsOne )
open import Agda.Builtin.Cubical.Path public
  using (PathP; _≡_)
open import Agda.Builtin.Cubical.Sub public
  renaming (primSubOut to outS)
  using (Sub; inS)
open import Agda.Builtin.Sigma public
  using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit public
  using (⊤; tt)
open import Agda.Builtin.Bool public
  using (Bool; true; false)
open import Agda.Builtin.Nat public
  using (zero; suc) renaming (Nat to ℕ)

infixr 2 _or_
_or_ : Bool → Bool → Bool
true  or _ = true
false or b = b
```

Iterated successors are written postfix, as in `n +2`. They are pattern synonyms, so each use elaborates to `suc` constructors and stays visible to the termination checker in the arguments of recursive calls.

```agda
infixl 5 _+1 _+2 _+3 _+4

pattern _+1 n = suc n
pattern _+2 n = suc (suc n)
pattern _+3 n = suc (suc (suc n))
pattern _+4 n = suc (suc (suc (suc n)))

private variable
  ℓ ℓ' ℓ'' : Level
  A B C : Set ℓ
```

## Extending a family at one index

Given a function on `F n`, `extendAt` extends it to all `F p` by returning a fixed value at other indices. At numeral indices the result computes by comparing the two numbers one successor at a time.

```agda
extendAt : {B : Set ℓ} → B → (n : ℕ) (F : ℕ → Set ℓ') → (F n → B) → (p : ℕ) → F p → B
extendAt b zero    F f zero    = f
extendAt b zero    F f (suc p) = λ _ → b
extendAt b (suc n) F f zero    = λ _ → b
extendAt b (suc n) F f (suc p) = extendAt b n (λ m → F (suc m)) f p
```

## Σ-types

```agda
infixr 4 _×_
_×_ : Set ℓ → Set ℓ' → Set (ℓ ⊔ ℓ')
A × B = Σ A (λ _ → B)

Σ-syntax : (A : Set ℓ) → (A → Set ℓ') → Set (ℓ ⊔ ℓ')
Σ-syntax = Σ
syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B
```

## Paths and transport

```agda
refl : {x : A} → x ≡ x
refl {x = x} _ = x

sym : {x y : A} → x ≡ y → y ≡ x
sym p i = p (~ i)

cong : {B : A → Set ℓ'} (f : (a : A) → B a) {x y : A}
       (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)

congP : {B : A → Set ℓ'} {C : A → Set ℓ''}
        (f : (x : A) → B x → C x)
        {x y : A} {p : x ≡ y} {u : B x} {v : B y}
        → PathP (λ i → B (p i)) u v
        → PathP (λ i → C (p i)) (f x u) (f y v)
congP f {p = p} q i = f (p i) (q i)

cong₂ : (f : A → B → C) {x y : A} {u v : B}
        → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f p q i = f (p i) (q i)

transport : {A B : Set ℓ} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

subst : (P : A → Set ℓ') {x y : A} → x ≡ y → P x → P y
subst P p u = transport (λ i → P (p i)) u

subst-filler : (P : A → Set ℓ') {x y : A} (p : x ≡ y) (u : P x)
               → PathP (λ i → P (p i)) u (subst P p u)
subst-filler P p u i =
  transp (λ j → P (p (i ∧ j))) (~ i) u

transportRefl : {A : Set ℓ} (x : A) → transport refl x ≡ x
transportRefl {A = A} x i = transp (λ _ → A) i x

substRefl : (P : A → Set ℓ') {x : A} (u : P x) → subst P refl u ≡ u
substRefl P u = transportRefl u
```

`Unit*` is the unit type at an arbitrary universe level.

```agda
record Unit* {ℓ} : Set ℓ where
  constructor tt*
```

## Extending a prefix

`Snoc A B` pairs a prefix `pre : A` with its last filler `fil : B pre`. With record η disabled, Agda does not automatically expand an unknown prefix into a pair of projections.

```agda
record Snoc (A : Set₁) (B : A → Set₁) : Set₁ where
  no-eta-equality; pattern
  constructor snoc
  field
    pre : A
    fil : B pre
```

## Composition

`fill′` extends the initial value `u0` along the family `A`, agreeing with `u` on the specified faces. At `i1` it computes to `comp′ A u u0`. The homogeneous filler `hfill` uses `hcomp′` in a fixed type.

```agda
fill′ : (A : I → Set ℓ) {φ : I} (u : (i : I) → Partial φ (A i))
        (u0 : Sub (A i0) φ (u i0)) (i : I) → A i
fill′ A {φ} u u0 i =
  comp′ (λ j → A (i ∧ j))
        (λ j → λ { (φ = i1) → u (i ∧ j) itIsOne
                 ; (i = i0) → outS u0 })
        (outS u0)

hfill : {A : Set ℓ} {φ : I} (u : (i : I) → Partial φ A)
        (u0 : Sub A φ (u i0)) (i : I) → A
hfill {φ = φ} u u0 i =
  hcomp′ (λ j → λ { (φ = i1) → u (i ∧ j) itIsOne
                  ; (i = i0) → outS u0 })
         (outS u0)

infixr 30 _∙_
_∙_ : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i =
  hcomp′ (λ j → λ { (i = i0) → x
                  ; (i = i1) → q j })
         (p i)
```

## Function extensionality

```agda
funExtP : {T : Set ℓ} {P : I → T → Set ℓ'}
          {u : (t : T) → P i0 t} {v : (t : T) → P i1 t}
          → ((t : T) → PathP (λ i → P i t) (u t) (v t))
          → PathP (λ i → (t : T) → P i t) u v
funExtP h i t = h t i
```

## Truncation levels

The index of `isNType` counts from propositions at zero. Each successor requires the preceding level for every path type, so sets have index 1 and groupoids have index 2.

```agda
isProp : Set ℓ → Set ℓ
isProp A = (x y : A) → x ≡ y

isNType : ℕ → Set ℓ → Set ℓ
isNType zero = isProp
isNType (suc n) A = (x y : A) → isNType n (x ≡ y)

isSet : Set ℓ → Set ℓ
isSet = isNType 1

isGroupoid : Set ℓ → Set ℓ
isGroupoid = isNType 2
```

A retract inherits the truncation level of its ambient type. At each successor level, `back` and `law` exhibit the corresponding retraction on paths.

```agda
truncatedRetract : (k : ℕ) (f : A → B) (g : B → A) (h : (x : A) → g (f x) ≡ x)
                   → isNType k B → isNType k A
truncatedRetract zero f g h t x y = sym (h x) ∙ cong g (t (f x) (f y)) ∙ h y
truncatedRetract (suc k) f g h t x y =
  truncatedRetract k (cong f) back law (t (f x) (f y))
  where
  back : f x ≡ f y → x ≡ y
  back p i = hcomp′ (λ j → λ { (i = i0) → h x j ; (i = i1) → h y j }) (g (p i))

  law : (p : x ≡ y) → back (cong f p) ≡ p
  law p m i = hcomp′ (λ j → λ { (i = i0) → h x j ; (i = i1) → h y j
                               ; (m = i1) → h (p i) j }) (g (f (p i)))
```

## Propositions and sets

```agda
isProp→isSet : isProp A → isSet A
isProp→isSet h a b p q j i =
  hcomp′ (λ k → λ { (i = i0) → h a a k
                  ; (i = i1) → h a b k
                  ; (j = i0) → h a (p i) k
                  ; (j = i1) → h a (q i) k })
         a
```

A dependent path is the same as a path from the transport of its left endpoint.

```agda
PathP≡Path : (P : I → Set ℓ) (p : P i0) (q : P i1)
             → PathP P p q ≡ (transport (λ i → P i) p ≡ q)
PathP≡Path P p q i =
  PathP (λ j → P (i ∨ j)) (transp (λ j → P (i ∧ j)) (~ i) p) q

toPathP : {P : I → Set ℓ} {x : P i0} {y : P i1}
          → transport (λ i → P i) x ≡ y → PathP P x y
toPathP h = transport (sym (PathP≡Path _ _ _)) h

fromPathP : {P : I → Set ℓ} {x : P i0} {y : P i1}
            → PathP P x y → transport (λ i → P i) x ≡ y
fromPathP {P = P} p i = transp (λ j → P (i ∨ j)) i (p i)

isNTypePathP : (n : ℕ) (P : I → Set ℓ) → isNType (suc n) (P i1)
               → (x : P i0) (y : P i1) → isNType n (PathP P x y)
isNTypePathP n P h x y =
  subst (isNType n) (sym (PathP≡Path P x y)) (h (transport (λ i → P i) x) y)

isSet→isPropPathP : (P : I → Set ℓ) → isSet (P i1)
                    → (x : P i0) (y : P i1) → isProp (PathP P x y)
isSet→isPropPathP = isNTypePathP 0

isProp→PathP : {P : I → Set ℓ} (h : (i : I) → isProp (P i))
               (x : P i0) (y : P i1) → PathP P x y
isProp→PathP {P = P} h x y = toPathP (h i1 (transport (λ i → P i) x) y)
```

Sets are closed under dependent products and sums.

```agda
isProp⊤ : isProp ⊤
isProp⊤ _ _ _ = tt

isSet⊤ : isSet ⊤
isSet⊤ = isProp→isSet isProp⊤

isSetΠ : {B : A → Set ℓ'} → ((a : A) → isSet (B a))
         → isSet ((a : A) → B a)
isSetΠ sB f g p q j i a = sB a (f a) (g a) (λ k → p k a) (λ k → q k a) j i

isSetΣ : {B : A → Set ℓ'} → isSet A → ((a : A) → isSet (B a))
         → isSet (Σ A B)
isSetΣ {B = B} sA sB u v p q = λ j i → α j i , β j i
  where
  α : (λ i → fst (p i)) ≡ (λ i → fst (q i))
  α = sA (fst u) (fst v) (λ i → fst (p i)) (λ i → fst (q i))
  β : PathP (λ j → PathP (λ i → B (α j i)) (snd u) (snd v))
            (λ i → snd (p i)) (λ i → snd (q i))
  β = isProp→PathP
        (λ j → isSet→isPropPathP (λ i → B (α j i)) (sB (fst v))
               (snd u) (snd v))
        (λ i → snd (p i)) (λ i → snd (q i))
```

## Groupoids

```agda
isSet→isGroupoid : isSet A → isGroupoid A
isSet→isGroupoid h x y = isProp→isSet (h x y)

isGroupoid⊤ : isGroupoid ⊤
isGroupoid⊤ = isSet→isGroupoid isSet⊤

isGroupoidΠ : {B : A → Set ℓ'} → ((a : A) → isGroupoid (B a))
              → isGroupoid ((a : A) → B a)
isGroupoidΠ gB f g p q α β j i k a =
  gB a (f a) (g a) (λ m → p m a) (λ m → q m a)
       (λ m n → α m n a) (λ m n → β m n a) j i k

isGroupoid→isSetPathP : (P : I → Set ℓ) → isGroupoid (P i1)
                        → (x : P i0) (y : P i1) → isSet (PathP P x y)
isGroupoid→isSetPathP = isNTypePathP 1

isGroupoidΣ : {B : A → Set ℓ'} → isGroupoid A
              → ((a : A) → isGroupoid (B a)) → isGroupoid (Σ A B)
isGroupoidΣ {B = B} gA gB u v p q α β = λ m j i → base m j i , over m j i
  where
  base : PathP (λ _ → (λ i → fst (p i)) ≡ (λ i → fst (q i)))
               (λ j i → fst (α j i)) (λ j i → fst (β j i))
  base = gA (fst u) (fst v) (λ i → fst (p i)) (λ i → fst (q i))
            (λ j i → fst (α j i)) (λ j i → fst (β j i))
  over : PathP (λ m → PathP (λ j → PathP (λ i → B (base m j i))
                                   (snd u) (snd v))
                       (λ i → snd (p i)) (λ i → snd (q i)))
               (λ j i → snd (α j i)) (λ j i → snd (β j i))
  over = isProp→PathP
    (λ m → isSet→isPropPathP
      (λ j → PathP (λ i → B (base m j i)) (snd u) (snd v))
      (isGroupoid→isSetPathP (λ i → B (fst (q i))) (gB (fst v))
        (snd u) (snd v))
      (λ i → snd (p i)) (λ i → snd (q i)))
    (λ j i → snd (α j i)) (λ j i → snd (β j i))
```

## Types of sets and groupoids

An `HSet` is a type with a proof that it is a set, and an `HGpd` is a type with a proof that it is a groupoid. Both are closed under the unit type, Σ-types and Π-types.

```agda
record HSet (ℓ : Level) : Set (lsuc ℓ) where
  constructor hset
  field
    Dom : Set ℓ
    isSetDom : isSet Dom
open HSet public

hunit : HSet lzero
hunit = hset ⊤ isSet⊤

hΣ : (A : HSet ℓ) (B : Dom A → HSet ℓ') → HSet (ℓ ⊔ ℓ')
hΣ A B = hset (Σ (Dom A) (λ a → Dom (B a)))
              (isSetΣ (isSetDom A) (λ a → isSetDom (B a)))

hΠ : (A : Set ℓ) (B : A → HSet ℓ') → HSet (ℓ ⊔ ℓ')
hΠ A B = hset ((a : A) → Dom (B a)) (isSetΠ (λ a → isSetDom (B a)))


record HGpd (ℓ : Level) : Set (lsuc ℓ) where
  constructor hgpd
  field
    GDom : Set ℓ
    isGroupoidDom : isGroupoid GDom
open HGpd public

hpaths : {A : HGpd ℓ} (x y : GDom A) → HSet ℓ
hpaths {A = A} x y = hset (x ≡ y) (isGroupoidDom A x y)

gunit : HGpd lzero
gunit = hgpd ⊤ isGroupoid⊤

gΣ : (A : HGpd ℓ) (B : GDom A → HGpd ℓ') → HGpd (ℓ ⊔ ℓ')
gΣ A B = hgpd (Σ (GDom A) (λ a → GDom (B a)))
              (isGroupoidΣ (isGroupoidDom A) (λ a → isGroupoidDom (B a)))

gΠ : (A : Set ℓ) (B : A → HGpd ℓ') → HGpd (ℓ ⊔ ℓ')
gΠ A B = hgpd ((a : A) → GDom (B a))
              (isGroupoidΠ (λ a → isGroupoidDom (B a)))
```
