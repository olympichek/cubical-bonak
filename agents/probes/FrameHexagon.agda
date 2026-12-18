module agents.probes.FrameHexagon where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Hexagon using (hexagon; diagonal; squares)
import Bonak.νGpd

-- Projecting the hexagon of an extended frame recovers the frame
-- and layer coherences even when the fillers are variables.
module _ (T : Set) where
  open Bonak.νGpd T

  module _ {n : ℕ} (p k : ℕ) (D : Pre n) (A : Fil D)
           (B : Fil (D ∷ A)) (C : Fil ((D ∷ A) ∷ B))
           (ε ω θ : T) where
    private
      P = ((D ∷ A) ∷ B) ∷ C

    module _ (d : GDom (frame p (k +4) P))
             (l : GDom (layer p (k +3) P d)) where
      private
        H = coh2-frame (p +1) k D A B C 0 tt 0 tt 0 tt ε ω θ (d , l)

      frame-projection : coh2-frame p (k +1) D A B C 1 tt 1 tt 1 tt ε ω θ d
        ≡ hexagon (λ i j → fst (H .squares .fst i j))
                  (λ i → fst (H .diagonal i))
                  (λ i j → fst (H .squares .snd i j))
      frame-projection = refl

      layer-projection : coh2-layer p k D A B C 0 tt 0 tt 0 tt ε ω θ d l
        ≡ hexagon (λ i j → snd (H .squares .fst i j))
                  (λ i → snd (H .diagonal i))
                  (λ i j → snd (H .squares .snd i j))
      layer-projection = refl

      module _ (E : Fil P) (c : GDom (painting (p +1) (k +3) P E (d , l))) where
        private
          K = coh2-painting p (k +1) D A B C E 1 tt 1 tt 1 tt ε ω θ d (l , c)

        painting-layer-projection : coh2-layer p k D A B C 0 tt 0 tt 0 tt ε ω θ d l
          ≡ hexagon (λ i j → fst (K .squares .fst i j))
                    (λ i → fst (K .diagonal i))
                    (λ i j → fst (K .squares .snd i j))
        painting-layer-projection = refl

        painting-projection :
          coh2-painting (p +1) k D A B C E 0 tt 0 tt 0 tt ε ω θ (d , l) c
          ≡ hexagon (λ i j → snd (K .squares .fst i j))
                    (λ i → snd (K .diagonal i))
                    (λ i j → snd (K .squares .snd i j))
        painting-projection = refl
