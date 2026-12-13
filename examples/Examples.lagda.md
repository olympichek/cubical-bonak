# Examples of ν-sets

The arity `⊤` gives augmented semi-simplicial sets, and the arity `Bool` gives semi-cubical sets. A semi-simplicial set is an augmented one whose first filler is the unit set. `SemiSimplicial4` is the type of the first four fillers, each over the full frames of its own dimension.

```agda
{-# OPTIONS --rewriting #-}

module examples.Examples where

open import Bonak.Lib.Prelude
open import Bonak.Lib.NatRew
import Bonak.νSet

module Simplicial = Bonak.νSet ⊤
module Cubes = Bonak.νSet Bool

AugmentedSemiSimplicial : Set₁
AugmentedSemiSimplicial = Simplicial.νSets

SemiSimplicial : Set₁
SemiSimplicial = Simplicial.νSet→ 1 (tt* Simplicial.∷ λ m f d → hunit)

SemiCubical : Set₁
SemiCubical = Cubes.νSets

SemiSimplicial4 : Set₁
SemiSimplicial4 = Simplicial.PreAt 4
```

The remaining checks hold by `refl` for every arity `T`. Over fillers `A` and `V`, a first layer is a function from labels to pairs, and restriction to face zero at a label `t` selects the component at `t`.

```agda
module _ (T : Set) where
  open Bonak.νSet T

  module _ (A : HSet₀) (V : (T → Dom A) → HSet₀) where
    private
      D = toPre 2 ((tt* , λ _ → A) , λ d → V (snd d))

    first-layer : Dom (layer 2 0 1 tt D tt) ≡ (T → Σ[ a ∈ (T → Dom A) ] Dom (V a))
    first-layer = refl

    face-zero : (t : T) (a : T → Dom A) (v : Dom (V a))
      → restr-painting 0 0 0 tt (pre D) (fil D) 0 tt t tt (a , v) ≡ a t
    face-zero t a v = refl
```

Over unit fillers, the full frame of dimension 4 reduces to a product of four layers. Each layer is a function from labels to a `tree` of nested products.

```agda
  private
    point : (n : ℕ) → PreAt n
    point zero = tt*
    point (suc n) = point n , λ _ → hunit

    -- One painting per label, followed by the remaining painting.
    tree : ℕ → Set
    tree zero = ⊤
    tree (suc k) = (T → tree k) × tree k

  frame4 : Set
  frame4 = Dom (fullframe (toPre 4 (point 4)))

  frame4-shape : frame4 ≡
    ((((⊤ × (T → tree 3)) × (T → tree 2)) × (T → tree 1)) × (T → tree 0))
  frame4-shape = refl
```
