# Inductive identities and cubical paths

Transport along the constructor of an inductive identity computes on a variable family. Cubical paths provide function extensionality. The maps `line` and `identity` let us use both presentations in one proof.

```agda
module Bonak.Lib.Identity where

import Bonak.Lib.Prelude as C
open import Bonak.Lib.Truncation using (isSet)
open import Agda.Primitive using (Level; _⊔_) public
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ) public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Equality public

private
  variable
    i j : Level
    A : Set i
    B : Set j
    x y z : A

subst : (P : A → Set j) → x ≡ y → P x → P y
subst P refl u = u

ap : (f : A → B) → x ≡ y → f x ≡ f y
ap f refl = refl

sym : x ≡ y → y ≡ x
sym refl = refl

infixr 30 _∙_
_∙_ : x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

line : x ≡ y → x C.≡ y
line refl = C.refl

identity : x C.≡ y → x ≡ y
identity {x = x} p = C.subst (λ t → x ≡ t) p refl

ext : ∀ {i j} {X : Set i} {Y : X → Set j} {f g : (a : X) → Y a} →
      (∀ a → f a ≡ g a) → f ≡ g
ext h = identity (λ i a → line (h a) i)

round : (p : x ≡ y) → identity (line p) C.≡ p
round refl = C.transportRefl refl

setId : {A : Set} → isSet A → {x y : A} → (p q : x ≡ y) → p C.≡ q
setId h p q = C.sym (round p) C.∙ C.cong identity (h _ _ (line p) (line q))
              C.∙ round q

Null : {A : Set} {x : A} → x ≡ x → Set
Null p = refl ≡ p

forgetLoop : {A B : Set} (f : A → B) {x : A} (p : x ≡ x) → isSet A →
             Null (ap f p)
forgetLoop f p h = identity (C.cong (ap f) (setId h refl p))
```
