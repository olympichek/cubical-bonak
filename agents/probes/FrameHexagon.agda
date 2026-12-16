{-# OPTIONS --rewriting #-}

module agents.probes.FrameHexagon where

open import Bonak.Lib.Prelude
open import Bonak.Lib.NatRew
open import Bonak.Lib.LeProp using (EqN)
open import Bonak.Coherence.Hexagon using (hexagon)
import Bonak.νGpd

-- Projecting the hexagon of an extended frame recovers the frame
-- and layer coherences even when the fillers are variables.
module _ (T : Set) where
  open Bonak.νGpd T

  module _ (n p k : ℕ) .(e : EqN n (p + k +1)) (D : Pre (p + k +4))
           (ε ω θ : T) (d : GDom (frame (n +3) p (k +4) e D))
           (l : GDom (layer (n +3) p (k +3) e D d)) where

    private
      H = coh2-frame n (p +1) k e D 0 tt 0 tt 0 tt ε ω θ (d , l)

    frame-projection : coh2-frame n p (k +1) e D 1 tt 1 tt 1 tt ε ω θ d
      ≡ hexagon (λ i → fst (H .fst i))
                (λ i j → fst (H .snd .fst i j)) (λ i j → fst (H .snd .snd i j))
    frame-projection = refl

    layer-projection : coh2-layer n p k e D 0 tt 0 tt 0 tt ε ω θ d l
      ≡ hexagon (λ i → snd (H .fst i))
                (λ i j → snd (H .snd .fst i j)) (λ i j → snd (H .snd .snd i j))
    layer-projection = refl

  -- Expose the three prefix constructors so that the successor
  -- clause of coh2-painting reduces with variable fillers.
  module _ (n p k : ℕ) .(e : EqN n (p + k +1))
           (D : Pre (p + k +1)) (A : Fil (p + k +1) 0 D)
           (B : Fil (p + k +2) 0 (D ∷ A))
           (C : Fil (p + k +3) 0 ((D ∷ A) ∷ B))
           (E : Fil (p + k +4) 0 (((D ∷ A) ∷ B) ∷ C))
           (ε ω θ : T) where
    private
      P : Pre (p + k +4)
      P = ((D ∷ A) ∷ B) ∷ C

    module _ (d : GDom (frame (n +3) p (k +4) e P))
             (l : GDom (layer (n +3) p (k +3) e P d))
             (c : GDom (painting (n +3) (p +1) (k +3) e P E (d , l))) where
      private
        H = coh2-painting n p (k +1) e P E 1 tt 1 tt 1 tt ε ω θ d (l , c)

      painting-layer-projection : coh2-layer n p k e P 0 tt 0 tt 0 tt ε ω θ d l
        ≡ hexagon (λ i → fst (H .fst i))
                  (λ i j → fst (H .snd .fst i j)) (λ i j → fst (H .snd .snd i j))
      painting-layer-projection = refl

      painting-projection : coh2-painting n (p +1) k e P E 0 tt 0 tt 0 tt ε ω θ (d , l) c
        ≡ hexagon (λ i → snd (H .fst i))
                  (λ i j → snd (H .snd .fst i j)) (λ i j → snd (H .snd .snd i j))
      painting-projection = refl
