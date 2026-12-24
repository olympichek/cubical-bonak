# Cofibrant ranks

The inner theory has no type of functions on [ranks](/Bonak/Parametricity/TwoLTT/Strict.lagda.md#ranks), because ranks form a strict type. A strict type is *cofibrant* if the dependent functions from it into inner types do form inner types, and these are contractible whenever all values are. This page derives what cofibrancy of the type of ranks says about sequences and their limits.

```agda
{-# OPTIONS --two-level #-}
module Bonak.Parametricity.TwoLTT.Cofibrant where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv
open import Bonak.Lib.Identity using (linesAreIdentities) renaming (_≡_ to _≡ᵉ_)
open import Bonak.Lib.Sigma using (Σ-iso)
open import Bonak.Parametricity.TwoLTT.Strict
```

## Cofibrancy

The inner type `Π∞ Y` represents the strict type `(a : A) → Y a`. The maps `lam` and `app` are inverse up to strict equality. The second inverse law is stated as `unique`: an element of `Π∞ Y` is determined by its values.

```agda
private variable
  ℓ : Level

record Cofibrant (A : SSet) (ℓ : Level) : SSet (lsuc ℓ) where
  field
    Π∞ : (A → Set ℓ) → Set ℓ
    lam : {Y : A → Set ℓ} → ((a : A) → Y a) → Π∞ Y
    app : {Y : A → Set ℓ} → Π∞ Y → (a : A) → Y a
    β : {Y : A → Set ℓ} (f : (a : A) → Y a) (a : A) → app {Y} (lam f) a == f a
    unique : {Y : A → Set ℓ} {x y : Π∞ Y} →
             ((a : A) → app {Y} x a == app {Y} y a) → x == y
    contract : {Y : A → Set ℓ} → ((a : A) → isContr (Y a)) → isContr (Π∞ Y)
```

Contractibility gives function extensionality for inner paths. The pairs of a value and a path to it from `app x a` form a contractible type at every `a`. Hence `x` with constant paths and `y` with the given paths are equal families of such pairs.

```agda
module _ {A : SSet} (c : Cofibrant A ℓ) (open Cofibrant c) where
  private
    along-ends : {X : Set ℓ} {x x' y y' : X} → x == x' → y == y' → x ≡ y → x' ≡ y'
    along-ends eq eq p = p

  funExt∞ : {Y : A → Set ℓ} {x y : Π∞ Y} →
            ((a : A) → app {Y} x a ≡ app {Y} y a) → x ≡ y
  funExt∞ {Y} {x} {y} h =
    along-ends (values _ x (λ _ → eq)) (values _ y (λ _ → eq))
      (cong value (isContr→isProp (contract based) (lam (λ a → app x a , refl))
        (lam (λ a → app y a , h a))))
    where
    Based : A → Set ℓ
    Based a = Σ[ b ∈ Y a ] (app x a ≡ b)

    based : (a : A) → isContr (Based a)
    based a = isContrSingl (app x a)

    value : Π∞ Based → Π∞ Y
    value u = lam (λ a → fst (app u a))

    values : (f : (a : A) → Based a) (t : Π∞ Y) →
             ((a : A) → fst (f a) == app t a) → value (lam f) == t
    values f t e = unique λ a → β _ a ▷ˢ con fst (β f a) ▷ˢ e a
```

## From ranks to inner numbers

Suppose that the type of ranks is cofibrant. Then a family of elements at every rank extends to all inner numbers. The construction is an ordinary induction on the inner number, because the remaining family is again an element of an inner type.

```agda
module Ranks (c : Cofibrant Rank ℓ) where
  open Cofibrant c public

  extend∞ : (Y : ℕ → Set ℓ) → Π∞ (λ k → Y (num k)) → (n : ℕ) → Y n
  extend∞ Y x zero = app x z
  extend∞ Y x (suc n) = extend∞ (λ m → Y (suc m)) (lam (λ k → app x (s k))) n
```

At a numeral the extension has the given value, up to strict equality. Conversely, a function on the inner numbers is the extension of its restriction to numerals.

```agda
  extend∞-num : (Y : ℕ → Set ℓ) (x : Π∞ (λ k → Y (num k))) (k : Rank) →
                extend∞ Y x (num k) == app x k
  extend∞-num Y x z = eq
  extend∞-num Y x (s k) = extend∞-num (λ m → Y (suc m)) _ k ▷ˢ β _ k

  extend∞-restrict : (Y : ℕ → Set ℓ) (f : (n : ℕ) → Y n) (n : ℕ) →
                     extend∞ Y (lam (λ k → f (num k))) n ≡ f n
  extend∞-restrict Y f zero = strict (β _ z)
  extend∞-restrict Y f (suc n) =
    cong (λ x → extend∞ (λ m → Y (suc m)) x n)
      (strict (unique λ k → β _ k ▷ˢ β _ (s k) ▷ˢ rev (β _ k)))
    ∙ extend∞-restrict (λ m → Y (suc m)) (λ m → f (suc m)) n
```

Therefore a family of equivalences at the ranks gives an equivalence between functions on inner numbers and functions on ranks.

```agda
  restrictIso : {A : ℕ → Set ℓ} {B : Rank → Set ℓ} →
                ((k : Rank) → A (num k) ≃ B k) → Iso ((n : ℕ) → A n) (Π∞ B)
  restrictIso {A} {B} e = iso
    (λ f → lam (λ k → fst (e k) (f (num k))))
    (λ y → extend∞ A (back∞ y))
    (λ f i n → (cong (λ x → extend∞ A x n) (funExt∞ c λ k →
        strict (β _ k) ∙ cong (invEq (e k)) (strict (β _ k))
        ∙ retEq (e k) (f (num k)) ∙ sym (strict (β _ k)))
      ∙ extend∞-restrict A f n) i)
    (λ y → funExt∞ c λ k →
      strict (β _ k ▷ˢ con (fst (e k)) (extend∞-num A (back∞ y) k ▷ˢ β _ k))
      ∙ secEq (e k) (app y k))
    where
    back∞ : Π∞ B → Π∞ (λ k → A (num k))
    back∞ y = lam (λ k → invEq (e k) (app y k))
```

## Limits

A sequence of types may be indexed by inner numbers or by ranks. In either case an element of its limit consists of a point at every index and an identity at every step. The limit over the ranks is an inner type because the type of ranks is cofibrant.

```agda
Limitℕ : (A : ℕ → Set ℓ) → ((n : ℕ) → A (suc n) → A n) → Set ℓ
Limitℕ A r = Σ[ u ∈ ((n : ℕ) → A n) ] ((n : ℕ) → r n (u (suc n)) ≡ᵉ u n)

module Limits (c : Cofibrant Rank ℓ) where
  open Ranks c

  Limit : (B : Rank → Set ℓ) → ((k : Rank) → B (s k) → B k) → Set ℓ
  Limit B r = Σ[ y ∈ Π∞ B ] Π∞ (λ k → r k (app y (s k)) ≡ app y k)
```

If two sequences are equivalent at the ranks and the equivalences commute with their maps, then their limits are equivalent.

```agda
  module _ {A : ℕ → Set ℓ} (r : (n : ℕ) → A (suc n) → A n)
           {B : Rank → Set ℓ} (t : (k : Rank) → B (s k) → B k)
           (e : (k : Rank) → A (num k) ≃ B k)
           (h : (k : Rank) (x : A (suc (num k))) →
                t k (fst (e (s k)) x) ≡ fst (e k) (r (num k) x)) where
    private
      step : (k : Rank) (x : A (suc (num k))) (y : A (num k)) {p : B (s k)} {q : B k} →
             p == fst (e (s k)) x → q == fst (e k) y →
             (r (num k) x ≡ᵉ y) ≃ (t k p ≡ q)
      step k x y eq eq = compEquiv (invEquiv (linesAreIdentities _ _))
        (compEquiv
          (pathToEquiv λ i → ua-gluePt (e k) i (r (num k) x) ≡ ua-gluePt (e k) i y)
          (pathToEquiv λ i → h k x (~ i) ≡ fst (e k) y))

    Limitℕ≃Limit : Limitℕ A r ≃ Limit B t
    Limitℕ≃Limit = equiv (Σ-iso (restrictIso e) λ u →
      restrictIso λ k → step k (u (suc (num k))) (u (num k)) (β _ (s k)) (β _ k))
```

The point at rank `k` of the image is the image of the point at `num k`.

```agda
    Limitℕ≃Limit-app : (x : Limitℕ A r) (k : Rank) →
      app (fst (fst Limitℕ≃Limit x)) k == fst (e k) (fst x (num k))
    Limitℕ≃Limit-app x = β _
```
