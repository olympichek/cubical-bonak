{-# OPTIONS --rewriting #-}

module agents.probes.FrameHexagon where

open import Bonak.Lib.Prelude
open import Bonak.Lib.NatRew
open import Bonak.Lib.LeProp using (EqN)
open import Bonak.Coherence.Chain using (chain₂; module Chain₂)
import Bonak.νGpd

-- Projecting the hexagon of an extended frame recovers the frame
-- and layer coherences even when the fillers are variables.
module _ (T : Set) where
  open Bonak.νGpd T

  module _ (n p k : ℕ) .(e : EqN n (p + k +1)) (D : Pre (p + k +4))
           (ε ω θ : T) (d : GDom (frame (n +3) p (k +4) e D))
           (l : GDom (layer (n +3) p (k +3) e D d)) where
    open Chain₂

    private
      H = coh2-frame n (p +1) k e D 0 tt 0 tt 0 tt ε ω θ (d , l)

    frame-projection : coh2-frame n p (k +1) e D 1 tt 1 tt 1 tt ε ω θ d
      ≡ chain₂ (λ i → fst (mid H i))
               (λ i j → fst (first H i j)) (λ i j → fst (second H i j))
    frame-projection = refl

    layer-projection : coh2-layer n p k e D 0 tt 0 tt 0 tt ε ω θ d l
      ≡ chain₂ (λ i → snd (mid H i))
               (λ i j → snd (first H i j)) (λ i j → snd (second H i j))
    layer-projection = refl
