# Inductive identities and cubical paths

Transport along the constructor of an inductive identity computes on a variable family. The maps `line` and `identity` relate such identities to cubical paths.

```agda
module Bonak.Lib.Identity where

import Bonak.Lib.Prelude as C
open import Bonak.Lib.Equiv using (_≃_; equiv; iso; ua; ua-unglue; J)
open import Agda.Primitive using (Level)
open import Agda.Builtin.Equality public

private
  variable
    i j : Level
    A : Set i
    x y : A

subst : (P : A → Set j) → x ≡ y → P x → P y
subst P refl u = u

line : x ≡ y → x C.≡ y
line refl = C.refl

identity : x C.≡ y → x ≡ y
identity {x = x} p = C.subst (λ t → x ≡ t) p refl

identity-line : (p : x ≡ y) → identity (line p) C.≡ p
identity-line refl = C.transportRefl refl
```

## A path between the two presentations

The maps `line` and `identity` are inverse, so univalence gives a path from the type of cubical paths to the type of inductive identities. At `i` its points act on every family of small types, by the cubical transport at the first endpoint and by the inductive one at the second.

```agda
line-identity : (p : x C.≡ y) → line (identity p) C.≡ p
line-identity = J (λ y p → line (identity p) C.≡ p) (C.cong line (C.transportRefl refl))

linesAreIdentities : (x y : A) → (x C.≡ y) ≃ (x ≡ y)
linesAreIdentities x y = equiv (iso identity line line-identity identity-line)

Between : C.I → {A : Set i} → A → A → Set i
Between k x y = ua (linesAreIdentities x y) k

substBetween : (k : C.I) {A : Set i} (P : A → Set j) {x y : A} →
               Between k x y → P x → P y
substBetween k P {x} {y} p u = C.hcomp′ (λ m → λ
  { (k = C.i0) → agree p (C.~ m)
  ; (k = C.i1) → subst P p u }) (subst P (ua-unglue (linesAreIdentities x y) k p) u)
  where
  agree : (p : x C.≡ y) → C.subst P p u C.≡ subst P (identity p) u
  agree = J (λ y p → C.subst P p u C.≡ subst P (identity p) u)
    (C.transportRefl u C.∙ C.cong (λ q → subst P q u) (C.sym (C.transportRefl refl)))
```
