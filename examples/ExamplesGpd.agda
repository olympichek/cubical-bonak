------------------------------------------------------------------------
-- examples.ExamplesGpd — the νGpd gate: instantiations and the level-5
-- example. The prefix `SemiSimplicial5` has its fillers at fixed
-- dimensions, so it normalizes to their types over unfolded frames.
------------------------------------------------------------------------

{-# OPTIONS --rewriting #-}

module examples.ExamplesGpd where

open import Bonak.Prelude
open import Bonak.NatRew
import Bonak.νGpd

module Simplicial = Bonak.νGpd ⊤
module Cubes = Bonak.νGpd Bool

AugmentedSemiSimplicialGpd : Set₁
AugmentedSemiSimplicialGpd = Simplicial.νGpds

SemiSimplicialGpd : Set₁
SemiSimplicialGpd = Simplicial.νGpd→ 1 (tt* Simplicial.∷ λ m f d → gunit)

SemiCubicalGpd : Set₁
SemiCubicalGpd = Cubes.νGpds

SemiSimplicial5 : Set₁
SemiSimplicial5 = Simplicial.PreAt 5

-- _ = {! SemiSimplicial5 !}
