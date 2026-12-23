# Universes closed under dependent sums

A code represents a small type by a path from its decoding. This presentation keeps formation proofs separate from computation on the underlying types.

```agda
module Bonak.Parametricity.Universe where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isTruncated; isNType; isNTypeΣ; isNTypeΠ; isNType⊤)
open import Bonak.Lib.Equiv using (iso; via)
```

Closure under dependent sums is independent of the face labels, so it is a field of the universe.

```agda
record Universe : Set₂ where
  field
    Code : Set₁
    El : Code → Set

  Contains : Set → Set₁
  Contains X = Σ[ c ∈ Code ] (El c ≡ X)

  field
    sum : {A : Set} {B : A → Set} →
          Contains A → ((x : A) → Contains (B x)) → Contains (Σ A B)
open Universe public
```

The closure properties of boundaries depend on the type `T` of face labels. The empty frame is terminal. A layer takes a dependent product over `T`, even when `T` itself has no code in the universe.

```agda
record BoundaryClosure (T : Set) (V : Universe) : Set₁ where
  field
    unit : Contains V ⊤
    product : {B : T → Set} →
              ((t : T) → Contains V (B t)) → Contains V ((t : T) → B t)
open BoundaryClosure public

TypeUniverse : Universe
Code TypeUniverse = Set
El TypeUniverse A = A
sum TypeUniverse {A} {B} _ _ = Σ A B , refl

TypeUniverse-closed : (T : Set) → BoundaryClosure T TypeUniverse
unit (TypeUniverse-closed T) = ⊤ , refl
product (TypeUniverse-closed T) {B} _ = ((t : T) → B t) , refl
```

## Truncation heights

A code in `HType n` pairs a small type with a proof of `isTruncated n`. Equivalently, `NType n` pairs the type with a proof of `isNType n`. All three of `HType n`, `NType n` and `HTypeUniverse n` count from propositions at zero, with sets at one and groupoids at two.

```agda
HType : ℕ → Set₁
HType n = Σ[ A ∈ Set ] isTruncated n A

NType : ℕ → Set₁
NType = HType

module _ (n : ℕ) where
  private
    Member : Set → Set₁
    Member A = Σ[ c ∈ NType n ] (fst c ≡ A)

    witness : {A : Set} → Member A → isNType n A
    witness (c , p) = subst (isNType n) p (snd c)

  HTypeUniverse : Universe
  Code HTypeUniverse = HType n
  El HTypeUniverse = fst
  sum HTypeUniverse {A} {B} a b =
    (Σ A B , isNTypeΣ {B = B} n (witness a) (λ x → witness (b x))) , refl

  HTypeUniverse-closed : (T : Set) → BoundaryClosure T HTypeUniverse
  unit (HTypeUniverse-closed T) = (⊤ , isNType⊤ n) , refl
  product (HTypeUniverse-closed T) {B} b =
    (((t : T) → B t) , isNTypeΠ {B = B} n (λ t → witness (b t))) , refl
```

## One or two labels

A product over one label is equivalent to its entry. Two labels give a pair, so the sum operation with a constant fibre suffices.

```agda
unary : (V : Universe) → Contains V ⊤ → BoundaryClosure ⊤ V
unit (unary V u) = u
product (unary V u) {B} b = subst (Contains V)
  (via (iso (λ x _ → x) (λ f → f tt) (λ _ → refl) (λ _ → refl))) (b tt)

binary : (V : Universe) → Contains V ⊤ → BoundaryClosure Bool V
unit (binary V u) = u
product (binary V u) {B} b =
  subst (Contains V) (via (iso tabulate entries (λ _ → refl) section))
    (sum V {B = λ _ → B true} (b false) (λ _ → b true))
  where
  tabulate : B false × B true → (t : Bool) → B t
  tabulate x false = fst x
  tabulate x true = snd x

  entries : ((t : Bool) → B t) → B false × B true
  entries f = f false , f true

  section : (f : (t : Bool) → B t) → tabulate (entries f) ≡ f
  section f = funExtP λ { false → refl ; true → refl }
```
