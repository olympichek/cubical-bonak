# Examples of ν-sets

The arity `⊤` gives augmented semi-simplicial sets, and the arity `Bool` gives semi-cubical sets. A semi-simplicial set is an augmented one whose first filler is the unit set. `SemiSimplicial4` is the type of the first four fillers, each over the full frames of its own dimension.

```agda
module Bonak.Examples.νSet where

open import Bonak.Lib.Prelude
open import Bonak.Examples.Regularise using (regularise)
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
