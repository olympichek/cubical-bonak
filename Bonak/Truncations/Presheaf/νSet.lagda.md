# Presheaves and ν-sets

For a set of labels `A`, the type of small set-valued presheaves on the [ν-semi-shape category](/Bonak/Truncations/Presheaf/Shape.lagda.md) is equal to the coinductive type of [ν-sets](/Bonak/Truncations/νSet.lagda.md#the-tower). The labels must form a set so that the words form hom-sets.

A presheaf is determined by its [face presentation](/Bonak/Truncations/Presheaf/Set/Presentation.lagda.md), and face presentations correspond to [towers](/Bonak/Truncations/Presheaf/Set/Tower.lagda.md). Univalence turns the composite equivalence into a path of types.

```agda
module Bonak.Truncations.Presheaf.νSet (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet)
open import Bonak.Lib.Equiv using (_≃_; equiv; compose; ua)
open import Bonak.Lib.Category using (Presheaf)
open import Bonak.Truncations.νSet A using (νSets)
open import Bonak.Truncations.Presheaf.Shape using (νSemiShape)
open import Bonak.Truncations.Presheaf.Set.Presentation A using (presentationIso)
open import Bonak.Truncations.Presheaf.Set.Tower A using (towerIso)

presheaf≃νSets : (s : isSet A) → Presheaf (νSemiShape A s) lzero ≃ νSets
presheaf≃νSets s = equiv (compose (presentationIso s) towerIso)

presheaf≡νSets : (s : isSet A) → Presheaf (νSemiShape A s) lzero ≡ νSets
presheaf≡νSets s = ua (presheaf≃νSets s)
```
