# Groupoid-valued presheaves and ν-groupoids

A ν-groupoid over a set of labels `A` is equivalent to a pseudofunctor from the locally discrete bicategory of the opposite [ν-semi-shape category](/Bonak/Truncations/Presheaf/Shape.lagda.md) to the [bicategory of 1-types](/Bonak/Lib/Bicategory.lagda.md#the-bicategory-of-1-types).

1. [Reading a tower](/Bonak/Truncations/Presheaf/Gpd/Tower.lagda.md) gives a presentation by faces, exchange paths and hexagons. In the other direction the [matching equivalence](/Bonak/Truncations/Presheaf/Gpd/Matching.lagda.md#the-groupoid-matching-equivalence) recovers each filler family from a boundary map.
2. [Interpreting words](/Bonak/Truncations/Presheaf/Gpd/Roundtrip.lagda.md) extends the generators to a diagram of 1-types with unit and composition paths.
3. [Reversing the comparison paths](/Bonak/Truncations/Presheaf/Gpd/Pseudofunctors.lagda.md) identifies these diagrams with pseudofunctors.

```agda
module Bonak.Truncations.Presheaf.νGpd (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet)
open import Bonak.Lib.Equiv using (_≃_; equiv; compose; ua)
open import Bonak.Lib.Category using (_^op)
open import Bonak.Lib.Bicategory using (Pseudofunctor; locallyDiscrete; OneTypes)
open import Bonak.Truncations.νGpd A using (νGpds)
open import Bonak.Truncations.Presheaf.Shape using (νSemiShape)
open import Bonak.Truncations.Presheaf.Gpd.Tower A using (towerIso)
open import Bonak.Truncations.Presheaf.Gpd.Roundtrip A using (wordIso)
open import Bonak.Truncations.Presheaf.Gpd.Pseudofunctors A using (pseudoIso)

module _ (s : isSet A) where
  νGpds≃Pseudofunctor :
    νGpds ≃ Pseudofunctor (locallyDiscrete ((νSemiShape A s) ^op)) (OneTypes lzero)
  νGpds≃Pseudofunctor = equiv (compose towerIso (compose (wordIso s) (pseudoIso s)))

  νGpds≡Pseudofunctor :
    νGpds ≡ Pseudofunctor (locallyDiscrete ((νSemiShape A s) ^op)) (OneTypes lzero)
  νGpds≡Pseudofunctor = ua νGpds≃Pseudofunctor
```
