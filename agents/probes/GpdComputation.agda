module agents.probes.GpdComputation where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp using (_≤_)
import Bonak.νGpd

module _ (T : Set) where
  open Bonak.νGpd T

  module _ (A : HGpd₀) (V : (T → GDom A) → HGpd₀) where
    private
      E₁ = toFil nil (λ _ → A)
      E₂ = toFil (nil ∷ E₁) (λ d → V (snd d))
      D = toPre 2 ((tt* , λ _ → A) , λ d → V (snd d))

    prefix : D ≡ ((nil ∷ E₁) ∷ E₂)
    prefix = refl

  -- The painting step moves a layer to the frame while keeping the
  -- same prefix and filler at arbitrary indices.
  module _ {n : ℕ} (p k : ℕ) (D : Pre n) (E : Fil D) where
    frame-step : frame (p +1) k D ≡ gΣ (frame p (k +1) D) (layer p k D)
    frame-step = refl

    painting-base : (d : GDom (frame p 0 D)) → painting p 0 D E d ≡ E p d
    painting-base d = refl

    painting-step : (d : GDom (frame p (k +1) D))
      → painting p (k +1) D E d
        ≡ gΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))
    painting-step d = refl

    layer-step : (d : GDom (frame p (k +1) (D ∷ E)))
      → layer p k (D ∷ E) d ≡ gΠ T (λ ε → painting p k D E (restr-frame p k D E 0 tt ε d))
    layer-step d = refl

    restr-painting-zero : (F : Fil (D ∷ E)) (ε : T) (d : GDom (frame p (k +1) (D ∷ E)))
      (l : GDom (layer p k (D ∷ E) d))
      (c : GDom (painting (p +1) k (D ∷ E) F (d , l)))
      → restr-painting p k D E F 0 tt ε d (l , c) ≡ l ε
    restr-painting-zero F ε d l c = refl

    coherence-step : (F : Fil (D ∷ E)) (q : ℕ) .(hq : q ≤ k) (r : ℕ) .(hr : r ≤ q)
      (ε ω : T) (dl : GDom (frame (p +1) (k +2) ((D ∷ E) ∷ F)))
      → coh-frame (p +1) k D E F q hq r hr ε ω dl
        ≡ λ i → coh-frame p (k +1) D E F (q +1) hq (r +1) hr ε ω (fst dl) i ,
                coh-layer p k D E F q hq r hr ε ω (fst dl) (snd dl) i
    coherence-step F q hq r hr ε ω dl = refl
