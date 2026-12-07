------------------------------------------------------------------------
-- examples.Examples — the νSet gate: instantiations and the level-4
-- example. The prefix `SemiSimplicial4` has its fillers at fixed
-- dimensions, so it normalizes to their types over unfolded frames.
------------------------------------------------------------------------

{-# OPTIONS --rewriting #-}

module examples.Examples where

open import Bonak.Prelude
open import Bonak.NatRew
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

-- _ = {! SemiSimplicial4 !}
