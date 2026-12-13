{-# OPTIONS --rewriting #-}

module examples.ExamplesGpd where

open import Bonak.Lib.Prelude
open import Bonak.Lib.NatRew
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

-- Restriction to face zero selects the component at the given label.
module _ (T : Set) where
  open Bonak.νGpd T

  module _ (A : HGpd₀) (V : (T → GDom A) → HGpd₀) where
    private
      D = toPre 2 ((tt* , λ _ → A) , λ d → V (snd d))

    first-layer : GDom (layer 2 0 1 tt D tt) ≡ (T → Σ[ a ∈ (T → GDom A) ] GDom (V a))
    first-layer = refl

    face-zero : (t : T) (a : T → GDom A) (v : GDom (V a))
      → restr-painting 0 0 0 tt (pre D) (fil D) 0 tt t tt (a , v) ≡ a t
    face-zero t a v = refl

  private
    point : (n : ℕ) → PreAt n
    point zero = tt*
    point (suc n) = point n , λ _ → gunit

    -- One painting per label, followed by the remaining painting.
    tree : ℕ → Set
    tree zero = ⊤
    tree (suc k) = (T → tree k) × tree k

  frame5 : Set
  frame5 = GDom (fullframe (toPre 5 (point 5)))

  frame5-shape : frame5 ≡
    (((((⊤ × (T → tree 4)) × (T → tree 3)) × (T → tree 2)) × (T → tree 1)) × (T → tree 0))
  frame5-shape = refl
