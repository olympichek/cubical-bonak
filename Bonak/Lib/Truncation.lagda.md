# Truncation levels, sets and groupoids

A type is a proposition when any two of its elements are equal, and each further truncation level asks the same of the path types one level down. This module shows that the levels are closed under dependent sums and products, packages sets and groupoids with their proofs, and proves that coproducts of sets, the booleans and the natural numbers are sets.

```agda
module Bonak.Lib.Truncation where

open import Bonak.Lib.Prelude

private variable
  ℓ ℓ' : Level
  A B : Set ℓ
```

## Truncation levels

The predicates `isTruncated` and `isNType` use the same index, counting from propositions at zero. Each successor requires the preceding level for every path type, so sets have index 1 and groupoids have index 2.

```agda
isProp : Set ℓ → Set ℓ
isProp A = (x y : A) → x ≡ y

isTruncated : ℕ → Set ℓ → Set ℓ
isTruncated zero = isProp
isTruncated (suc n) A = (x y : A) → isTruncated n (x ≡ y)

isNType : ℕ → Set ℓ → Set ℓ
isNType = isTruncated

isSet : Set ℓ → Set ℓ
isSet = isTruncated 1

isGroupoid : Set ℓ → Set ℓ
isGroupoid = isTruncated 2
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

A [dependent path](/Bonak/Lib/Prelude.lagda.md#dependent-paths) inherits its truncation bound from the fibre at its right endpoint.

```agda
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

## Closure under sums and products

For a dependent sum, the first component of a path is a path in the base and the second is a dependent path over it. For a function type, the path is a family of paths.

```agda
isProp⊤ : isProp ⊤
isProp⊤ _ _ _ = tt

isProp⊥ : isProp ⊥
isProp⊥ ()

isNType⊤ : (n : ℕ) → isNType n ⊤
isNType⊤ zero = isProp⊤
isNType⊤ (suc n) x y = truncatedRetract n (λ _ → tt) (λ _ → refl)
  (λ _ → refl) (isNType⊤ n)

isNTypeΠ : {B : A → Set ℓ'} (n : ℕ) →
  (∀ a → isNType n (B a)) → isNType n ((a : A) → B a)
isNTypeΠ zero h f g i x = h x (f x) (g x) i
isNTypeΠ {A = A} {B} (suc n) h f g =
  truncatedRetract {B = (x : A) → f x ≡ g x} n
    (λ p x i → p i x) (λ t i x → t x i) (λ _ → refl)
    (isNTypeΠ n (λ x → h x (f x) (g x)))

private
  paths : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} (x y : Σ A B) → Set (ℓ ⊔ ℓ')
  paths {B = B} x y = Σ (fst x ≡ fst y) λ p →
    PathP (λ i → B (p i)) (snd x) (snd y)

isNTypeΣ : {B : A → Set ℓ'} (n : ℕ) → isNType n A →
  (∀ a → isNType n (B a)) → isNType n (Σ A B)
isNTypeΣ zero h k x y i = h (fst x) (fst y) i ,
  isProp→PathP (λ j → k (h (fst x) (fst y) j)) (snd x) (snd y) i
isNTypeΣ {B = B} (suc n) h k x y =
  truncatedRetract {B = paths x y} n
    (λ p → (λ i → fst (p i)) , (λ i → snd (p i)))
    (λ p i → fst p i , snd p i) (λ _ → refl)
    (isNTypeΣ n (h (fst x) (fst y))
      (λ p → isNTypePathP n (λ i → B (p i)) (k (fst y)) (snd x) (snd y)))
```

## Sets and groupoids

Specializing the closure proofs to levels zero, one and two gives the operations on propositions, sets and groupoids.

```agda
isPropΠ : {B : A → Set ℓ'} → ((a : A) → isProp (B a)) → isProp ((a : A) → B a)
isPropΠ = isNTypeΠ 0

isSet⊤ : isSet ⊤
isSet⊤ = isNType⊤ 1

isSetΠ : {B : A → Set ℓ'} → ((a : A) → isSet (B a)) → isSet ((a : A) → B a)
isSetΠ = isNTypeΠ 1

isSetΣ : {B : A → Set ℓ'} → isSet A → ((a : A) → isSet (B a)) → isSet (Σ A B)
isSetΣ = isNTypeΣ 1

isSet→isGroupoid : isSet A → isGroupoid A
isSet→isGroupoid h x y = isProp→isSet (h x y)

isGroupoid⊤ : isGroupoid ⊤
isGroupoid⊤ = isNType⊤ 2

isGroupoidΠ : {B : A → Set ℓ'} → ((a : A) → isGroupoid (B a)) →
              isGroupoid ((a : A) → B a)
isGroupoidΠ = isNTypeΠ 2

isGroupoidΣ : {B : A → Set ℓ'} → isGroupoid A →
              ((a : A) → isGroupoid (B a)) → isGroupoid (Σ A B)
isGroupoidΣ = isNTypeΣ 2

isGroupoid→isSetPathP : (P : I → Set ℓ) → isGroupoid (P i1)
                        → (x : P i0) (y : P i1) → isSet (PathP P x y)
isGroupoid→isSetPathP = isNTypePathP 1
```

Having a given truncation level is a proposition. Two proofs that a type is a proposition agree because its path types are propositions. At a successor level the predicate is a product of predicates of the preceding level.

```agda
isPropIsNType : (n : ℕ) → isProp (isNType n A)
isPropIsNType zero f g i a b = isProp→isSet f a b (f a b) (g a b) i
isPropIsNType (suc n) = isPropΠ λ _ → isPropΠ λ _ → isPropIsNType n

isPropIsSet : isProp (isSet A)
isPropIsSet = isPropIsNType 1

isPropIsGroupoid : isProp (isGroupoid A)
isPropIsGroupoid = isPropIsNType 2
```

A type of a given truncation level also has every higher level. In particular a set has every level from one onwards.

```agda
isNTypeSuc : (n : ℕ) → isNType n A → isNType (suc n) A
isNTypeSuc zero = isProp→isSet
isNTypeSuc (suc n) h x y = isNTypeSuc n (h x y)

isSet→isNType : (n : ℕ) → isSet A → isNType (suc n) A
isSet→isNType zero h = h
isSet→isNType (suc n) h = isNTypeSuc (suc n) (isSet→isNType n h)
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

## Sethood of basic types

To show that a type is a set, it suffices to assign each pair a proposition that implies equality and holds on the diagonal. Path induction shows that decoding retracts the encoding.

```agda
private
  setByCode : ∀ {A : Set} (R : A → A → Set) (base : ∀ x → R x x)
    (decode : ∀ x y → R x y → x ≡ y) → (∀ x → decode x x (base x) ≡ refl) →
    (∀ x y → isProp (R x y)) → isSet A
  setByCode R base decode β prop x y = truncatedRetract 0 enc (decode x y)
    (pathInduction (λ z p → decode x z (enc p) ≡ p)
       (cong (decode x x) (transportRefl (base x)) ∙ β x)) (prop x y)
    where
    enc : ∀ {z} → x ≡ z → R x z
    enc p = subst (R x) p (base x)
```

### Coproducts and booleans

The code for a path between elements in the same summand of a [coproduct](/Bonak/Lib/Prelude.lagda.md#basic-types) is a path between their arguments. Different summands have empty code.

```agda
module _ {A B : Set} where
  private
    Code : A ⊎ B → A ⊎ B → Set
    Code (inl a) (inl b) = a ≡ b
    Code (inr a) (inr b) = a ≡ b
    Code (inl _) (inr _) = ⊥
    Code (inr _) (inl _) = ⊥

    base : ∀ x → Code x x
    base (inl _) = refl
    base (inr _) = refl

    decode : ∀ x y → Code x y → x ≡ y
    decode (inl _) (inl _) = cong inl
    decode (inr _) (inr _) = cong inr
    decode (inl _) (inr _) ()
    decode (inr _) (inl _) ()

    decodeBase : ∀ x → decode x x (base x) ≡ refl
    decodeBase (inl _) = refl
    decodeBase (inr _) = refl

  isSet⊎ : isSet A → isSet B → isSet (A ⊎ B)
  isSet⊎ h k = setByCode Code base decode decodeBase unique
    where
    unique : ∀ a b → isProp (Code a b)
    unique (inl a) (inl b) = h a b
    unique (inr a) (inr b) = k a b
    unique (inl _) (inr _) = isProp⊥
    unique (inr _) (inl _) = isProp⊥
```

The booleans are a retract of the coproduct of two unit types.

```agda
isSetBool : isSet Bool
isSetBool = truncatedRetract 1
  (λ { false → inl tt ; true → inr tt }) (λ { (inl _) → false ; (inr _) → true })
  (λ { false → refl ; true → refl }) (isSet⊎ isSet⊤ isSet⊤)
```

### Natural numbers

Stripping matching successors reduces the code for equality to the unit or empty type.

```agda
private
  code : ℕ → ℕ → Set
  code zero zero = ⊤
  code zero (suc _) = ⊥
  code (suc _) zero = ⊥
  code (suc a) (suc b) = code a b

  unique : ∀ a b → isProp (code a b)
  unique zero zero _ _ = refl
  unique zero (suc _) ()
  unique (suc _) zero ()
  unique (suc a) (suc b) = unique a b

  base : ∀ a → code a a
  base zero = tt
  base (suc n) = base n

  decode : ∀ a b → code a b → a ≡ b
  decode zero zero _ = refl
  decode (suc n) (suc m) p = cong suc (decode n m p)

  decodeBase : ∀ n → decode n n (base n) ≡ refl
  decodeBase zero = refl
  decodeBase (suc n) = cong (cong suc) (decodeBase n)

isSetℕ : isSet ℕ
isSetℕ = setByCode code base decode decodeBase unique
```
