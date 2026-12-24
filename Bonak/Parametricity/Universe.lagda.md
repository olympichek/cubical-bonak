# Universes of small types

The [ν-types](/Bonak/Parametricity/νType.lagda.md) and the [histories](/Bonak/Parametricity/SST.lagda.md) are defined over a universe that says which small types may occur as fillers. This page defines such universes and gives two instances. One contains all small types and the other contains the types of a given truncation height.

```agda
module Bonak.Parametricity.Universe where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→PathP; isSet; isSet⊤;
  isNType; isPropIsNType; isNType⊤; isNTypeΣ; isNTypeΠ; isNTypeSuc; isSet→isNType)
```

## Closure properties

A universe is a predicate `Contains` on small types. A *code* is a small type together with a proof of the predicate, and `El` forgets the proof. The operations on codes therefore compute to the corresponding operations on types.

Frames, layers and paintings are built with the unit type, dependent sums and dependent products. A universe is closed under products indexed by any small type, whether or not it contains the index type. Closure under paths and the presence of all sets are used only in proofs, where the filler families under test are built from fibres and from sets of names.

```agda
record Universe : Set₁ where
  field
    Contains : Set → Set
    isPropContains : (A : Set) → isProp (Contains A)
    contains⊤ : Contains ⊤
    containsΣ : {A : Set} {B : A → Set} →
      Contains A → ((x : A) → Contains (B x)) → Contains (Σ A B)
    containsΠ : {T : Set} {B : T → Set} →
      ((t : T) → Contains (B t)) → Contains ((t : T) → B t)
    contains≡ : {A : Set} → Contains A → (x y : A) → Contains (x ≡ y)
    containsSet : {A : Set} → isSet A → Contains A

  Code : Set₁
  Code = Σ Set Contains

  El : Code → Set
  El = fst

  `⊤ : Code
  `⊤ = ⊤ , contains⊤

  `Σ : (a : Code) → (El a → Code) → Code
  `Σ a b = Σ (El a) (λ x → El (b x)) , containsΣ (snd a) (λ x → snd (b x))

  `Π : (T : Set) → (T → Code) → Code
  `Π T b = ((t : T) → El (b t)) , containsΠ (λ t → snd (b t))

  `Set : (A : Set) → isSet A → Code
  `Set A h = A , containsSet h
```

Since `Contains` is a proposition, a path between the underlying types lifts to a path between codes.

```agda
  code≡ : {a b : Code} → El a ≡ El b → a ≡ b
  code≡ {a} {b} p i =
    p i , isProp→PathP (λ j → isPropContains (p j)) (snd a) (snd b) i
```

## All small types

A code of `AllTypes` is a small type paired with the element of the unit type.

```agda
AllTypes : Universe
AllTypes = record
  { Contains = λ _ → ⊤
  ; isPropContains = λ _ _ _ → refl
  ; contains⊤ = tt
  ; containsΣ = λ _ _ → tt
  ; containsΠ = λ _ → tt
  ; contains≡ = λ _ _ _ → tt
  ; containsSet = λ _ → tt }
```

## Types of a given height

The universe `HTypes h` contains the types of truncation height $h$. Height zero means sets and height one means groupoids. The predicate `isNType` counts from propositions at zero, so the proof is at index $h + 1$.

```agda
HTypes : ℕ → Universe
HTypes h = record
  { Contains = isNType (suc h)
  ; isPropContains = λ _ → isPropIsNType (suc h)
  ; contains⊤ = isNType⊤ (suc h)
  ; containsΣ = λ {_} {B} a b → isNTypeΣ {B = B} (suc h) a b
  ; containsΠ = λ {_} {B} b → isNTypeΠ {B = B} (suc h) b
  ; contains≡ = λ a x y → isNTypeSuc h (a x y)
  ; containsSet = isSet→isNType h }

HType : ℕ → Set₁
HType h = Universe.Code (HTypes h)
```
