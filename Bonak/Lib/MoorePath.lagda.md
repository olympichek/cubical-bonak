# Dependent Moore paths

```agda
module Bonak.Lib.MoorePath where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isNType; truncatedRetract; isNTypePathP)
```

A Moore path of length `n` from `x` to `y` in a type `X` consists of `n` composable cubical paths. The constructor `last` gives a path of length one, and `p ▹ ps` adds a segment at the beginning. All lengths are positive integers.

```agda
infixr 20 _▹_

data MoorePath {ℓ : Level} {X : Set ℓ} : ℕ → X → X → Set ℓ where
  last : {x y : X} → x ≡ y → MoorePath 1 x y
  _▹_ : {n : ℕ} {x y z : X} → x ≡ y → MoorePath n y z → MoorePath (suc n) x z

private variable
  ℓ : Level
  A B : Set ℓ
  n : ℕ
```

Given a path of types `ps : MoorePath n A B` in `Set ℓ`, a dependent Moore path `MoorePathP ps a b` runs from `a : A` to `b : B`. Each segment before the last contributes a junction point and a dependent path reaching it. The last segment ends at the prescribed point `b`, so a path of length one reduces to a single `PathP`. The path lives in the same universe as the endpoint types.

```agda
MoorePathP : {A B : Set ℓ} → MoorePath n A B → A → B → Set ℓ
MoorePathP (last p) a b = PathP (λ i → p i) a b
MoorePathP (p ▹ ps) a b =
  Σ[ m ∈ p i1 ] (PathP (λ i → p i) a m × MoorePathP ps m b)
```

## Filling a Moore path

Given the initial point, `fillMoorePathP` returns the endpoint computed by successive transports together with the dependent Moore path reaching it. When the final type is a proposition, `closeMoorePathP` can reach any prescribed endpoint. Only the last segment needs the proof of propositionality.

```agda
fillMoorePathP : (ps : MoorePath n A B) (a : A) → Σ[ b ∈ B ] MoorePathP ps a b
fillMoorePathP (last p) a = transport p a , subst-filler (λ T → T) p a
fillMoorePathP (p ▹ ps) a =
  let m = transport p a
      rest = fillMoorePathP ps m
  in fst rest , m , subst-filler (λ T → T) p a , snd rest

closeMoorePathP : (ps : MoorePath n A B) (a : A) → isProp B → (b : B) → MoorePathP ps a b
closeMoorePathP (last p) a h b = toPathP (h (transport p a) b)
closeMoorePathP (p ▹ ps) a h b =
  transport p a , subst-filler (λ T → T) p a , closeMoorePathP ps (transport p a) h b
```

## Truncation

If the final type has truncation level `suc k`, the type of dependent Moore paths with fixed endpoints has level `k` for every positive length.

The first junction point `m` and the path from the transported start to `m` form a singleton. Contracting this singleton moves the rest of the path back to the transported start. Inserting a junction therefore preserves the truncation bound.

```agda
private
  truncatedJunction : (k : ℕ) {M : Set ℓ} (x : M) (F : M → Set ℓ)
    → isNType k (F x) → isNType k (Σ[ m ∈ M ] ((x ≡ m) × F m))
  truncatedJunction k x F = truncatedRetract k
    (λ { (m , p , u) → subst F (sym p) u })
    (λ u → x , refl , u)
    (λ { (m , p , u) i → p i , (λ j → p (i ∧ j)) ,
                          transp (λ j → F (p (i ∨ ~ j))) i u })

isNTypeMoorePathP : (k : ℕ) (ps : MoorePath n A B) (a : A) (b : B)
                    → isNType (suc k) B → isNType k (MoorePathP ps a b)
isNTypeMoorePathP k (last p) a b h = isNTypePathP k (λ i → p i) h a b
isNTypeMoorePathP k (p ▹ ps) a b h =
  subst (isNType k)
    (λ i → Σ[ m ∈ p i1 ] (PathP≡Path (λ j → p j) a m (~ i) × MoorePathP ps m b))
    (truncatedJunction k (transport p a) (λ m → MoorePathP ps m b)
      (isNTypeMoorePathP k ps (transport p a) b h))
```
