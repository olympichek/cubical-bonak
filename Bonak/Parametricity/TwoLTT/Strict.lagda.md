# Strict equality and external numbers

Two-level type theory adds an outer layer of strict types to the inner theory. In Agda the strict types live in the universes `SSet`. This page defines strict equality between elements of inner types and the external natural numbers, which we call *ranks*.

```agda
{-# OPTIONS --two-level #-}
module Bonak.Parametricity.TwoLTT.Strict where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Identity using ()
  renaming (_≡_ to _≡ᵉ_; refl to same; subst to substᵉ)
```

## Strict equality

The equality `_==_` relates elements of one type. The heterogeneous equality `_≅_` relates elements of two types and is inhabited only when the types are strictly equal as well. Both satisfy uniqueness of identity proofs.

```agda
infix 4 _==_ _≅_
data _==_ {ℓ} {A : Set ℓ} (x : A) : A → SSet ℓ where
  eq : x == x

data _≅_ {A : Set} (x : A) : {B : Set} → B → SSet₁ where
  heq : x ≅ x

private variable
  ℓ ℓ' : Level
  A B C : Set ℓ

con : (f : A → B) {x y : A} → x == y → f x == f y
con f eq = eq

rev : {x y : A} → x == y → y == x
rev eq = eq

along : (P : A → SSet ℓ') {x y : A} → x == y → P x → P y
along P eq u = u

infixr 30 _▷ˢ_
_▷ˢ_ : {x y z : A} → x == y → y == z → x == z
eq ▷ˢ q = q
```

Strictly equal elements are also equal in both senses of the inner theory, by an inductive identity and by a cubical path.

```agda
path : {x y : A} → x == y → x ≡ᵉ y
path eq = same

strict : {x y : A} → x == y → x ≡ y
strict eq = refl
```

Congruence for a dependent function of two arguments takes a strict equality of the first arguments and a heterogeneous one of the second.

```agda
revᴴ : {A B : Set} {x : A} {y : B} → x ≅ y → y ≅ x
revᴴ heq = heq

infixr 30 _▷_
_▷_ : {A B C : Set} {x : A} {y : B} {z : C} → x ≅ y → y ≅ z → x ≅ z
heq ▷ q = q

conᴴ : {X : Set} {P Q : X → Set} (f : (x : X) → P x → Q x)
       {x y : X} {u : P x} {v : P y} → x == y → u ≅ v → f x u ≅ f y v
conᴴ f eq heq = heq

pair : {X : Set} {P : X → Set} {x y : X} {u : P x} {v : P y} →
       x == y → u ≅ v → _==_ {A = Σ X P} (x , u) (y , v)
pair eq heq = eq

pairᴴ : {X : Set} {P : X → Set} {Q : (x : X) → P x → Set} {x y : X}
        {u : P x} {v : P y} {a : Q x u} {b : Q y v} → x == y → u ≅ v → a ≅ b →
        _≅_ {A = Σ (P x) (Q x)} (u , a) {B = Σ (P y) (Q y)} (v , b)
pairᴴ eq heq heq = heq
```

## Identities that come from strict equalities

`IsPath a` says that the inner identity `a` is reflexivity, which includes a strict equality of its endpoints. Transport along such an identity does not change the transported element.

```agda
data IsPath {A : Set} {x : A} : {y : A} → x ≡ᵉ y → SSet where
  isPath : IsPath same

path-isPath : {A : Set} {x y : A} (e : x == y) → IsPath (path e)
path-isPath eq = isPath

substᵉ-strict : {A : Set} (P : A → Set) {x y : A} {a : x ≡ᵉ y} →
                IsPath a → (u : P x) → substᵉ P a u ≅ u
substᵉ-strict P isPath u = heq

backwards : {A : Set} {x y : A} {a : x ≡ᵉ y} → IsPath a → y == x
backwards isPath = eq
```

## Outer function extensionality

Two-level type theory includes function extensionality for strict equality. Agda does not provide it, so the comparison takes the instance for inner functions as a hypothesis.

```agda
StrictExt : SSet₁
StrictExt = {A : Set} {B : A → Set} {f g : (a : A) → B a} →
            ((a : A) → f a == g a) → f == g

extᴴ : StrictExt → {X A : Set} {B : X → A → Set} {x y : X} → x == y →
       {f : (a : A) → B x a} {g : (a : A) → B y a} →
       ((a : A) → f a ≅ g a) → f ≅ g
extᴴ ext eq {f} {g} h = close (ext λ a → homogeneous (h a))
  where
  homogeneous : {A : Set} {x y : A} → x ≅ y → x == y
  homogeneous heq = eq
  close : {A : Set} {x y : A} → x == y → x ≅ y
  close eq = heq
```

## Ranks

A rank `n` has an inner numeral `num n`. There is no map in the other direction, because an inner number cannot be eliminated into a strict type.

```agda
data Rank : SSet where
  z : Rank
  s : Rank → Rank

num : Rank → ℕ
num z = zero
num (s n) = suc (num n)
```
