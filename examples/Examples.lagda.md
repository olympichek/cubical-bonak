# Examples of ν-sets

The arity `⊤` gives augmented semi-simplicial sets, and the arity `Bool` gives semi-cubical sets. A semi-simplicial set is an augmented one whose first filler is the unit set. `SemiSimplicial4` is the type of the first four fillers, each over the full frames of its own dimension.

```agda
module examples.Examples where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp using (_≤_)
import Bonak.νSet

module Simplicial = Bonak.νSet ⊤
module Cubes = Bonak.νSet Bool

AugmentedSemiSimplicial : Set₁
AugmentedSemiSimplicial = Simplicial.νSets

SemiSimplicial : Set₁
SemiSimplicial = Simplicial.νSet→ 1 (tt* , λ _ → hunit)

SemiCubical : Set₁
SemiCubical = Cubes.νSets

SemiSimplicial4 : Set₁
SemiSimplicial4 = Simplicial.PreAt 4
```

The remaining checks hold by `refl` for every arity `T`. The conversion `toPre` of a two-stage prefix exposes the two fillers even for variable `A` and `V`. The first layer is a function from labels to pairs, and restriction to face zero at a label `t` selects the component at `t`.

```agda
module _ (T : Set) where
  open Bonak.νSet T

  module _ (A : HSet₀) (V : (T → Dom A) → HSet₀) where
    private
      E₁ = toFil nil (λ _ → A)
      E₂ = toFil (nil ∷ E₁) (λ d → V (snd d))
      D = toPre 2 ((tt* , λ _ → A) , λ d → V (snd d))

    prefix : D ≡ ((nil ∷ E₁) ∷ E₂)
    prefix = refl

    first-layer : Dom (layer 0 1 D tt) ≡ (T → Σ[ a ∈ (T → Dom A) ] Dom (V a))
    first-layer = refl

    face-zero : (t : T) (a : T → Dom A) (v : Dom (V a))
      → restr-painting 0 0 nil E₁ E₂ 0 tt t tt (a , v) ≡ a t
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

## Computation at variable indices

The following equations hold for any prefix length and any split into layers. In particular, the painting step moves a layer from the painting to the frame while keeping the same prefix and filler.

```agda
  module _ {n : ℕ} (p k : ℕ) (D : Pre n) (E : Fil D) where
    frame-step : frame (p +1) k D ≡ hΣ (frame p (k +1) D) (layer p k D)
    frame-step = refl

    painting-base : (d : Dom (frame p 0 D)) → painting p 0 D E d ≡ E p d
    painting-base d = refl

    painting-step : (d : Dom (frame p (k +1) D))
      → painting p (k +1) D E d
        ≡ hΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))
    painting-step d = refl

    layer-step : (d : Dom (frame p (k +1) (D ∷ E)))
      → layer p k (D ∷ E) d ≡ hΠ T (λ ε → painting p k D E (restr-frame p k D E 0 tt ε d))
    layer-step d = refl

    restr-painting-zero : (F : Fil (D ∷ E)) (ε : T) (d : Dom (frame p (k +1) (D ∷ E)))
      (l : Dom (layer p k (D ∷ E) d))
      (c : Dom (painting (p +1) k (D ∷ E) F (d , l)))
      → restr-painting p k D E F 0 tt ε d (l , c) ≡ l ε
    restr-painting-zero F ε d l c = refl

    coherence-step : (F : Fil (D ∷ E)) (q : ℕ) .(hq : q ≤ k) (r : ℕ) .(hr : r ≤ q)
      (ε ω : T) (dl : Dom (frame (p +1) (k +2) ((D ∷ E) ∷ F)))
      → coh-frame (p +1) k D E F q hq r hr ε ω dl
        ≡ λ i → coh-frame p (k +1) D E F (q +1) hq (r +1) hr ε ω (fst dl) i ,
                coh-layer p k D E F q hq r hr ε ω (fst dl) (snd dl) i
    coherence-step F q hq r hr ε ω dl = refl
```
