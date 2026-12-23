# The ν-semi-shape category

A word from $n$ to $m$ has length $m$ and keeps exactly $n$ positions. Every other position carries a label. Composition substitutes the first word into the kept positions of the second, starting at face zero.

The word type recurses on the target dimension. At a positive target the first letter either supplies a label (`skip`) or uses a source position (`keep`). The latter case uses `Lower` to require a positive source dimension.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Shape where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet; isSet⊤; isSetΣ; isSet⊎)
open import Bonak.Lib.Category using (Category)
open import Bonak.Lib.LeProp

module Words (A : Set) where
  private variable
    n m p l : ℕ

  Lower : (ℕ → Set) → ℕ → Set
  Lower W zero = ⊥
  Lower W (suc n) = W n

  Word : ℕ → ℕ → Set
  Word n (suc m) = (A × Word n m) ⊎ Lower (λ l → Word l m) n
  Word zero zero = ⊤
  Word (suc n) zero = ⊥

  {-# INJECTIVE_FOR_INFERENCE Word #-}

  pattern nil = tt
  pattern skip a w = inl (a , w)
  pattern keep w = inr w

  identity : (n : ℕ) → Word n n
  identity zero = nil
  identity (suc n) = keep (identity n)

  infixl 30 _then_
  _then_ : Word n m → Word m p → Word n p
  _then_ {p = suc p} f (skip a g) = skip a (f then g)
  _then_ {m = zero} {p = suc p} f (keep ())
  _then_ {m = suc m} {p = suc p} (skip a f) (keep g) = skip a (f then g)
  _then_ {zero} {suc m} {suc p} (keep ()) (keep g)
  _then_ {suc n} {suc m} {suc p} (keep f) (keep g) = keep (f then g)
  _then_ {m = zero} {p = zero} f _ = f
  _then_ {m = suc m} {p = zero} f ()

  left : (f : Word n m) → identity n then f ≡ f
  left {m = suc m} (skip a f) = cong (skip a) (left f)
  left {zero} {suc m} (keep ())
  left {suc n} {suc m} (keep f) = cong keep (left f)
  left {zero} {zero} nil = refl
  left {suc n} {zero} ()

  right : (f : Word n m) → f then identity m ≡ f
  right {n} {zero} f = refl
  right {m = suc m} (skip a f) = cong (skip a) (right f)
  right {zero} {suc m} (keep ())
  right {suc n} {suc m} (keep f) = cong keep (right f)

  assoc : (f : Word n m) (g : Word m p) (h : Word p l)
        → (f then g) then h ≡ f then (g then h)
  assoc {l = suc l} f g (skip a h) = cong (skip a) (assoc f g h)
  assoc {p = zero} {l = suc l} f g (keep ())
  assoc {p = suc p} {l = suc l} f (skip a g) (keep h) = cong (skip a) (assoc f g h)
  assoc {m = zero} {suc p} {suc l} f (keep ()) (keep h)
  assoc {n} {suc m} {suc p} {suc l} (skip a f) (keep g) (keep h) =
    cong (skip a) (assoc f g h)
  assoc {zero} {suc m} {suc p} {suc l} (keep ()) (keep g) (keep h)
  assoc {suc n} {suc m} {suc p} {suc l} (keep f) (keep g) (keep h) =
    cong keep (assoc f g h)
  assoc {p = zero} {l = zero} f g h = refl
  assoc {p = suc p} {l = zero} f g ()

  wordSet : isSet A → (n m : ℕ) → isSet (Word n m)
  wordSet s zero zero = isSet⊤
  wordSet s (suc n) zero ()
  wordSet s zero (suc m) = isSet⊎ (isSetΣ s (λ _ → wordSet s 0 m)) (λ ())
  wordSet s (suc n) (suc m) =
    isSet⊎ (isSetΣ s (λ _ → wordSet s (suc n) m)) (wordSet s n m)

```

The generating coface `δ` keeps the first $q$ positions, inserts one label and keeps the remaining positions. Its exchange law follows by removing the common initial sequence of kept positions.

```agda
  δ : (n q : ℕ) → .(q ≤ n) → A → Word n (suc n)
  δ n zero _ a = skip a (identity n)
  δ zero (suc q) ()
  δ (suc n) (suc q) h a = keep (δ n q h a)

  exchange : (n q : ℕ) .(h : q ≤ n) (r : ℕ) .(k : r ≤ q) (a b : A)
           → δ n q h a then δ (suc n) r (k ↕ ↑ h) b
           ≡ δ n r (k ↕ h) b then δ (suc n) (suc q) h a
  exchange n q h zero k a b =
    λ i → skip b ((right (δ n q h a) ∙ sym (left (δ n q h a))) i)
  exchange n zero h (suc r) ()
  exchange zero (suc q) ()
  exchange (suc n) (suc q) h (suc r) k a b = cong keep (exchange n q h r k a b)

νSemiShape : (A : Set) → isSet A → Category lzero lzero
νSemiShape A s = record
  { ob = ℕ
  ; Hom[_,_] = Word
  ; id = identity _
  ; _⋆_ = _then_
  ; ⋆IdL = left
  ; ⋆IdR = right
  ; ⋆Assoc = assoc
  ; isSetHom = wordSet s _ _
  }
  where open Words A
```
