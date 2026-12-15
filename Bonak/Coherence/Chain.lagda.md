# Chains of dependent paths

A chain follows a sequence of paths between types. Its endpoints are prescribed. The chain stores each intermediate point once, so the two paths meeting there share an endpoint by construction.

```agda
module Bonak.Coherence.Chain where

open import Bonak.Lib.Prelude

record Chain₂ {ℓ : Level} {A B C : Set ℓ}
  (p : A ≡ B) (q : B ≡ C) (a : A) (c : C) : Set ℓ where
  constructor chain₂
  field
    mid : B
    first : PathP (λ i → p i) a mid
    second : PathP (λ i → q i) mid c

record Chain₃ {ℓ : Level} {A B C D : Set ℓ}
  (p : A ≡ B) (q : B ≡ C) (r : C ≡ D) (a : A) (d : D) : Set ℓ where
  constructor chain₃
  field
    b : B
    c : C
    ab : PathP (λ i → p i) a b
    bc : PathP (λ i → q i) b c
    cd : PathP (λ i → r i) c d
```

## Filling a chain

Given the initial point, `fill₂` and `fill₃` return the endpoint computed by successive transports together with the chain reaching it. When the final type is a proposition, `close₂` and `close₃` can reach any prescribed endpoint. Only the last path needs the proof of propositionality.

```agda
module _ {ℓ : Level} {A B C : Set ℓ} (p : A ≡ B) (q : B ≡ C) (a : A) where
  private
    x = transport p a
    ax = subst-filler (λ T → T) p a

  fill₂ : Σ[ c ∈ C ] Chain₂ p q a c
  fill₂ = transport q x , chain₂ x ax (subst-filler (λ T → T) q x)

  close₂ : isProp C → (c : C) → Chain₂ p q a c
  close₂ h c = chain₂ x ax (toPathP {P = λ i → q i} (h (transport q x) c))

module _ {ℓ : Level} {A B C D : Set ℓ}
  (p : A ≡ B) (q : B ≡ C) (r : C ≡ D) (a : A) where

  private
    open Chain₂
    prefix = fill₂ p q a
    y = fst prefix
    paths = snd prefix

  fill₃ : Σ[ d ∈ D ] Chain₃ p q r a d
  fill₃ = transport r y ,
    chain₃ (mid paths) y (first paths) (second paths) (subst-filler (λ T → T) r y)

  close₃ : isProp D → (d : D) → Chain₃ p q r a d
  close₃ h d =
    chain₃ (mid paths) y (first paths) (second paths)
      (toPathP {P = λ i → r i} (h (transport r y) d))
```

## Uniqueness of two-stage chains

For fixed endpoints, the first path and its endpoint can vary together. Filling between the first paths gives `front`, whose far edge connects the two intermediate points. If the final type is a set, the second paths over each intermediate point form a proposition. This gives the remaining face `back`.

```agda
module _ {ℓ : Level} {A B C : Set ℓ} {p : A ≡ B} {q : B ≡ C} {a : A} {c : C} where
  open Chain₂

  isSet→isPropChain₂ : isSet C → isProp (Chain₂ p q a c)
  isSet→isPropChain₂ h u v i = chain₂ (front i i1) (λ j → front i j) (back i)
    where
    front : (i j : I) → p j
    front i j = fill′ (λ k → p k)
      (λ k → λ { (i = i0) → first u k ; (i = i1) → first v k }) (inS a) j

    back : PathP (λ i → PathP (λ j → q j) (front i i1) c) (second u) (second v)
    back = isProp→PathP (λ i → isSet→isPropPathP (λ j → q j) h (front i i1) c)
             (second u) (second v)
```
