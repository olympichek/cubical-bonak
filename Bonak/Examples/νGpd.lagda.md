# Examples of ν-groupoids

The arity `⊤` gives augmented semi-simplicial groupoids, and the arity `Bool` gives semi-cubical groupoids. A semi-simplicial groupoid is an augmented one whose first filler is the unit groupoid. `SemiSimplicial5` is the type of the first five fillers, each over the full frames of its own dimension.

```agda
module Bonak.Examples.νGpd where

open import Bonak.Lib.Prelude
import Bonak.νGpd

module Simplicial = Bonak.νGpd ⊤
module Cubes = Bonak.νGpd Bool

AugmentedSemiSimplicialGpd : Set₁
AugmentedSemiSimplicialGpd = Simplicial.νGpds

SemiSimplicialGpd : Set₁
SemiSimplicialGpd = Simplicial.νGpd→ 1 (tt* , λ _ → gunit)

SemiCubicalGpd : Set₁
SemiCubicalGpd = Cubes.νGpds

SemiSimplicial5 : Set₁
SemiSimplicial5 = Simplicial.PreAt 5
```
