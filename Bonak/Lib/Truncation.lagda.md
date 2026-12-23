# Truncation levels, sets and groupoids

```agda
module Bonak.Lib.Truncation where

open import Bonak.Lib.Prelude

private variable
  ℓ ℓ' : Level
  A B : Set ℓ
```

## Truncation levels

The index of `isNType` counts from propositions at zero. Each successor requires the preceding level for every path type, so sets have index 1 and groupoids have index 2.

```agda
isProp : Set ℓ → Set ℓ
isProp A = (x y : A) → x ≡ y

isNType : ℕ → Set ℓ → Set ℓ
isNType zero = isProp
isNType (suc n) A = (x y : A) → isNType n (x ≡ y)

isSet : Set ℓ → Set ℓ
isSet = isNType 1

isGroupoid : Set ℓ → Set ℓ
isGroupoid = isNType 2
```

A retract inherits the truncation level of its ambient type. At each successor level, `back` and `law` exhibit the corresponding retraction on paths.

```agda
truncatedRetract : (k : ℕ) (f : A → B) (g : B → A) (h : (x : A) → g (f x) ≡ x)
                   → isNType k B → isNType k A
truncatedRetract zero f g h t x y = sym (h x) ∙ cong g (t (f x) (f y)) ∙ h y
truncatedRetract (suc k) f g h t x y =
  truncatedRetract k (cong f) back law (t (f x) (f y))
  where
  back : f x ≡ f y → x ≡ y
  back p i = hcomp′ (λ j → λ { (i = i0) → h x j ; (i = i1) → h y j }) (g (p i))

  law : (p : x ≡ y) → back (cong f p) ≡ p
  law p m i = hcomp′ (λ j → λ { (i = i0) → h x j ; (i = i1) → h y j
                               ; (m = i1) → h (p i) j }) (g (f (p i)))
```

## Propositions and sets

```agda
isProp→isSet : isProp A → isSet A
isProp→isSet h a b p q j i =
  hcomp′ (λ k → λ { (i = i0) → h a a k
                  ; (i = i1) → h a b k
                  ; (j = i0) → h a (p i) k
                  ; (j = i1) → h a (q i) k })
         a
```

A [dependent path](/Bonak/Lib/Prelude.lagda.md#dependent-paths) inherits its truncation bound from the fibre at its right endpoint.

```agda
isNTypePathP : (n : ℕ) (P : I → Set ℓ) → isNType (suc n) (P i1)
               → (x : P i0) (y : P i1) → isNType n (PathP P x y)
isNTypePathP n P h x y =
  subst (isNType n) (sym (PathP≡Path P x y)) (h (transport (λ i → P i) x) y)

isSet→isPropPathP : (P : I → Set ℓ) → isSet (P i1)
                    → (x : P i0) (y : P i1) → isProp (PathP P x y)
isSet→isPropPathP = isNTypePathP 0

isProp→PathP : {P : I → Set ℓ} (h : (i : I) → isProp (P i))
               (x : P i0) (y : P i1) → PathP P x y
isProp→PathP {P = P} h x y = toPathP (h i1 (transport (λ i → P i) x) y)
```

Sets are closed under dependent products and sums.

```agda
isProp⊤ : isProp ⊤
isProp⊤ _ _ _ = tt

isSet⊤ : isSet ⊤
isSet⊤ = isProp→isSet isProp⊤

isSetΠ : {B : A → Set ℓ'} → ((a : A) → isSet (B a))
         → isSet ((a : A) → B a)
isSetΠ sB f g p q j i a = sB a (f a) (g a) (λ k → p k a) (λ k → q k a) j i

isSetΣ : {B : A → Set ℓ'} → isSet A → ((a : A) → isSet (B a))
         → isSet (Σ A B)
isSetΣ {B = B} sA sB u v p q = λ j i → α j i , β j i
  where
  α : (λ i → fst (p i)) ≡ (λ i → fst (q i))
  α = sA (fst u) (fst v) (λ i → fst (p i)) (λ i → fst (q i))
  β : PathP (λ j → PathP (λ i → B (α j i)) (snd u) (snd v))
            (λ i → snd (p i)) (λ i → snd (q i))
  β = isProp→PathP
        (λ j → isSet→isPropPathP (λ i → B (α j i)) (sB (fst v))
               (snd u) (snd v))
        (λ i → snd (p i)) (λ i → snd (q i))
```

## Groupoids

```agda
isSet→isGroupoid : isSet A → isGroupoid A
isSet→isGroupoid h x y = isProp→isSet (h x y)

isGroupoid⊤ : isGroupoid ⊤
isGroupoid⊤ = isSet→isGroupoid isSet⊤

isGroupoidΠ : {B : A → Set ℓ'} → ((a : A) → isGroupoid (B a))
              → isGroupoid ((a : A) → B a)
isGroupoidΠ gB f g p q α β j i k a =
  gB a (f a) (g a) (λ m → p m a) (λ m → q m a)
       (λ m n → α m n a) (λ m n → β m n a) j i k

isGroupoid→isSetPathP : (P : I → Set ℓ) → isGroupoid (P i1)
                        → (x : P i0) (y : P i1) → isSet (PathP P x y)
isGroupoid→isSetPathP = isNTypePathP 1

isGroupoidΣ : {B : A → Set ℓ'} → isGroupoid A
              → ((a : A) → isGroupoid (B a)) → isGroupoid (Σ A B)
isGroupoidΣ {B = B} gA gB u v p q α β = λ m j i → base m j i , over m j i
  where
  base : PathP (λ _ → (λ i → fst (p i)) ≡ (λ i → fst (q i)))
               (λ j i → fst (α j i)) (λ j i → fst (β j i))
  base = gA (fst u) (fst v) (λ i → fst (p i)) (λ i → fst (q i))
            (λ j i → fst (α j i)) (λ j i → fst (β j i))
  over : PathP (λ m → PathP (λ j → PathP (λ i → B (base m j i))
                                   (snd u) (snd v))
                       (λ i → snd (p i)) (λ i → snd (q i)))
               (λ j i → snd (α j i)) (λ j i → snd (β j i))
  over = isProp→PathP
    (λ m → isSet→isPropPathP
      (λ j → PathP (λ i → B (base m j i)) (snd u) (snd v))
      (isGroupoid→isSetPathP (λ i → B (fst (q i))) (gB (fst v))
        (snd u) (snd v))
      (λ i → snd (p i)) (λ i → snd (q i)))
    (λ j i → snd (α j i)) (λ j i → snd (β j i))
```

## Types of sets and groupoids

An `HSet` is a type with a proof that it is a set, and an `HGpd` is a type with a proof that it is a groupoid. Both are closed under the unit type, Σ-types and Π-types.

```agda
record HSet (ℓ : Level) : Set (lsuc ℓ) where
  constructor hset
  field
    Dom : Set ℓ
    isSetDom : isSet Dom
open HSet public

hunit : HSet lzero
hunit = hset ⊤ isSet⊤

hΣ : (A : HSet ℓ) (B : Dom A → HSet ℓ') → HSet (ℓ ⊔ ℓ')
hΣ A B = hset (Σ (Dom A) (λ a → Dom (B a)))
              (isSetΣ (isSetDom A) (λ a → isSetDom (B a)))

hΠ : (A : Set ℓ) (B : A → HSet ℓ') → HSet (ℓ ⊔ ℓ')
hΠ A B = hset ((a : A) → Dom (B a)) (isSetΠ (λ a → isSetDom (B a)))


record HGpd (ℓ : Level) : Set (lsuc ℓ) where
  constructor hgpd
  field
    GDom : Set ℓ
    isGroupoidDom : isGroupoid GDom
open HGpd public

hpaths : {A : HGpd ℓ} (x y : GDom A) → HSet ℓ
hpaths {A = A} x y = hset (x ≡ y) (isGroupoidDom A x y)

gunit : HGpd lzero
gunit = hgpd ⊤ isGroupoid⊤

gΣ : (A : HGpd ℓ) (B : GDom A → HGpd ℓ') → HGpd (ℓ ⊔ ℓ')
gΣ A B = hgpd (Σ (GDom A) (λ a → GDom (B a)))
              (isGroupoidΣ (isGroupoidDom A) (λ a → isGroupoidDom (B a)))

gΠ : (A : Set ℓ) (B : A → HGpd ℓ') → HGpd (ℓ ⊔ ℓ')
gΠ A B = hgpd ((a : A) → GDom (B a))
              (isGroupoidΠ (λ a → isGroupoidDom (B a)))
```
