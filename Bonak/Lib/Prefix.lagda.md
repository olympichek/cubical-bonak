# Prefixes

A prefix is a finite sequence of fillers in which the type of each filler depends on the earlier ones. The record `Snoc` extends a prefix by one filler. The function `extendAt` extends a function defined at one index of a family over the natural numbers to every index.

```agda
module Bonak.Lib.Prefix where

open import Bonak.Lib.Prelude

private variable
  ℓ ℓ' ℓ'' : Level
  B : Set ℓ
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

## Extending a family at one index

Given a function on `F n`, `extendAt` extends it to all `F p` by returning a fixed value at other indices. At numeral indices the result computes by comparing the two numbers one successor at a time.

```agda
extendAt : {B : Set ℓ} → B → (n : ℕ) (F : ℕ → Set ℓ') → (F n → B) → (p : ℕ) → F p → B
extendAt b zero    F f zero    = f
extendAt b zero    F f (suc p) = λ _ → b
extendAt b (suc n) F f zero    = λ _ → b
extendAt b (suc n) F f (suc p) = extendAt b n (λ m → F (suc m)) f p
```

## Computing with a family extended at one index

At its own index, `extendAt` returns the supplied family. Applying a function before or after extension gives the same result when the default value is mapped along with the family. Both proofs work at variable indices.

```agda
extendAt-self : (b : B) (n : ℕ) (Q : ℕ → Set ℓ') (f : Q n → B) (x : Q n) →
                extendAt b n Q f n x ≡ f x
extendAt-self b zero Q f x = refl
extendAt-self b (suc n) Q f x = extendAt-self b n (λ j → Q (suc j)) f x

extendAt-map : {B : Set ℓ} {C : Set ℓ'} (b : B) (g : B → C)
               (n : ℕ) (Q : ℕ → Set ℓ'') (f : Q n → B) (p : ℕ) (x : Q p) →
               extendAt (g b) n Q (λ y → g (f y)) p x ≡ g (extendAt b n Q f p x)
extendAt-map b g zero Q f zero x = refl
extendAt-map b g zero Q f (suc p) x = refl
extendAt-map b g (suc n) Q f zero x = refl
extendAt-map b g (suc n) Q f (suc p) x =
  extendAt-map b g n (λ j → Q (suc j)) f p x
```
