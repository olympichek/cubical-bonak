# Chains of dependent paths

```agda
module Bonak.Coherence.Chain where

open import Bonak.Lib.Prelude
```

A sequence of stages specifies the types through which a chain passes. The index `n` in `Stages n A B` counts the paths between types. A sequence is nonempty, and the type at each junction is shared by the adjacent stages.

```agda
infixr 20 _▹_

data Stages {ℓ : Level} : ℕ → Set ℓ → Set ℓ → Set (lsuc ℓ) where
  last : {A B : Set ℓ} → A ≡ B → Stages 1 A B
  _▹_ : {n : ℕ} {A B C : Set ℓ} → A ≡ B → Stages n B C → Stages (suc n) A C

private variable
  ℓ : Level
  A B : Set ℓ
  n : ℕ
```

For `ps : Stages n A B`, a witness of `Chain ps a b` consists of the intermediate points and the dependent paths connecting them. Each stage before the last contributes one point and the path reaching it. The final point is prescribed, so the last stage contributes just a path. The witness lives in the same universe as the endpoint types.

```agda
Chain : {A B : Set ℓ} → Stages n A B → A → B → Set ℓ
Chain (last p) a b = PathP (λ i → p i) a b
Chain (_▹_ {B = M} p ps) a b =
  Σ[ m ∈ M ] (PathP (λ i → p i) a m × Chain ps m b)
```

## Filling a chain

Given the initial point, `fillChain` returns the endpoint computed by successive transports together with the chain reaching it. When the final type is a proposition, `closeChain` can reach any prescribed endpoint. Only the last path needs the proof of propositionality.

```agda
fillChain : (ps : Stages n A B) (a : A) → Σ[ b ∈ B ] Chain ps a b
fillChain (last p) a = transport p a , subst-filler (λ T → T) p a
fillChain (p ▹ ps) a =
  let m = transport p a
      rest = fillChain ps m
  in fst rest , m , subst-filler (λ T → T) p a , snd rest

closeChain : (ps : Stages n A B) (a : A) → isProp B → (b : B) → Chain ps a b
closeChain (last p) a h b = toPathP {P = λ i → p i} (h (transport p a) b)
closeChain (p ▹ ps) a h b =
  transport p a , subst-filler (λ T → T) p a , closeChain ps (transport p a) h b
```

## Truncation

For fixed endpoints a chain has the truncation level of a path in the final type, independently of the number of stages.

The first point `m` and the path from the transported start to `m` form a singleton. Contracting it moves the remaining chain back to the transported start. Thus inserting a junction preserves the truncation bound on the remaining chain.

```agda
private
  truncatedJunction : (k : ℕ) {M : Set ℓ} (x : M) (F : M → Set ℓ)
    → isNType k (F x) → isNType k (Σ[ m ∈ M ] ((x ≡ m) × F m))
  truncatedJunction k x F = truncatedRetract k
    (λ { (m , p , u) → subst F (sym p) u })
    (λ u → x , refl , u)
    (λ { (m , p , u) i → p i , (λ j → p (i ∧ j)) ,
                          transp (λ j → F (p (i ∨ ~ j))) i u })

truncatedChain : (k : ℕ) (ps : Stages n A B) (a : A) (b : B)
                 → isNType (suc k) B → isNType k (Chain ps a b)
truncatedChain k (last p) a b h = isNTypePathP k (λ i → p i) h a b
truncatedChain k (_▹_ {B = M} p ps) a b h =
  subst (isNType k)
    (λ i → Σ[ m ∈ M ] (PathP≡Path (λ j → p j) a m (~ i) × Chain ps m b))
    (truncatedJunction k (transport p a) (λ m → Chain ps m b)
      (truncatedChain k ps (transport p a) b h))
```
