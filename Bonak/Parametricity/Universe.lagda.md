# Universes of small types

The [ν-types](/Bonak/Parametricity/νType.lagda.md) and the [histories](/Bonak/Parametricity/SST.lagda.md) are defined over a universe whose elements are the small types that may occur as fillers. Such a universe is determined by a class of small types with suitable closure properties. This page defines these classes and gives two instances. One contains all small types and the other contains the types of a given truncation height.

```agda
module Bonak.Parametricity.Universe where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→PathP; isSet; isSet⊤;
  isNType; isPropIsNType; isNType⊤; isNTypeΣ; isNTypeΠ; isNTypeSuc; isSet→isNType)
```

## Closure properties

A `Class` is a predicate `Contains` on small types with the closure properties below. Its `Universe` is the type of small types with a proof of the predicate. We call such a pair a *code*, and `Dom` gives its underlying type, as for the types `HSet` and `HGpd` of [sets and groupoids](/Bonak/Lib/Truncation.lagda.md#types-of-sets-and-groupoids). The operations on codes therefore compute to the corresponding operations on types.

Frames, layers and paintings are built with the unit type, dependent sums and dependent products. A class is closed under products indexed by any small type, whether or not it contains the index type. Closure under paths and the presence of all sets are used only in proofs, where the filler families under test are built from fibres and from sets of names.

```agda
record Class : Set₁ where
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

  Universe : Set₁
  Universe = Σ Set Contains

  Dom : Universe → Set
  Dom = fst

  `⊤ : Universe
  `⊤ = ⊤ , contains⊤

  `Σ : (a : Universe) → (Dom a → Universe) → Universe
  `Σ a b = Σ (Dom a) (λ x → Dom (b x)) , containsΣ (snd a) (λ x → snd (b x))

  `Π : (T : Set) → (T → Universe) → Universe
  `Π T b = ((t : T) → Dom (b t)) , containsΠ (λ t → snd (b t))

  `Set : (A : Set) → isSet A → Universe
  `Set A h = A , containsSet h
```

Since `Contains` is a proposition, a path between the underlying types lifts to a path between codes.

```agda
  code≡ : {a b : Universe} → Dom a ≡ Dom b → a ≡ b
  code≡ {a} {b} p i =
    p i , isProp→PathP (λ j → isPropContains (p j)) (snd a) (snd b) i
```

## All small types

The class `AllTypes` contains every small type. A code is then a small type paired with the element of the unit type.

```agda
AllTypes : Class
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

The class `HTypes h` contains the types of truncation height $h$. Height zero means sets and height one means groupoids. The predicate `isNType` counts from propositions at zero, so the proof is at index $h + 1$.

```agda
HTypes : ℕ → Class
HTypes h = record
  { Contains = isNType (suc h)
  ; isPropContains = λ _ → isPropIsNType (suc h)
  ; contains⊤ = isNType⊤ (suc h)
  ; containsΣ = λ {_} {B} a b → isNTypeΣ {B = B} (suc h) a b
  ; containsΠ = λ {_} {B} b → isNTypeΠ {B = B} (suc h) b
  ; contains≡ = λ a x y → isNTypeSuc h (a x y)
  ; containsSet = isSet→isNType h }

HType : ℕ → Set₁
HType h = Class.Universe (HTypes h)
```
