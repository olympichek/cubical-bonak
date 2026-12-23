# Cubical prelude

This module collects Agda’s built-in cubical primitives, operations on paths and basic types for indexed families. See [truncation levels](/Bonak/Lib/Truncation.lagda.md) for propositions, sets and groupoids.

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

## Path induction

```agda
pathInduction : {x y : A} (P : ∀ y → x ≡ y → Set ℓ') →
                P x refl → (p : x ≡ y) → P y p
pathInduction P d p = transport (λ i → P (p i) (λ j → p (i ∧ j))) d
```

## Dependent paths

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
```

## Raising the universe level

`Lift` places a type one universe higher. Its constructor and projection cancel by conversion.

```agda
record Lift (A : Set ℓ) : Set (lsuc ℓ) where
  constructor raiseLift
  field lowerLift : A
open Lift public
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
