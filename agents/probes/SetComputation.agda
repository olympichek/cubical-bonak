module agents.probes.SetComputation where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (hunit; hΣ; hΠ; Dom)
open import Bonak.Lib.LeProp using (_≤_)
import Bonak.Truncations.νSet

module _ (T : Set) where
  open Bonak.Truncations.νSet T

  module _ (A : HSet₀) (V : (T → Dom A) → HSet₀) where
    private
      E₁ = toFil nil (λ _ → A)
      E₂ = toFil (nil ∷ E₁) (λ d → V (snd d))
      D = toPre 2 ((tt* , λ _ → A) , λ d → V (snd d))

    prefix : D ≡ ((nil ∷ E₁) ∷ E₂)
    prefix = refl

    first-layer : Dom (layer 0 1 D tt) ≡ (T → Σ[ a ∈ (T → Dom A) ] Dom (V a))
    first-layer = refl

    face-zero : (t : T) (a : T → Dom A) (v : Dom (V a))
      → restr-painting 0 0 (nil ∷ E₁) E₂ 0 tt t tt (a , v) ≡ a t
    face-zero t a v = refl

  -- With unit fillers the full frame reduces to a product of layers.
  private
    point : (n : ℕ) → PreAt n
    point zero = tt*
    point (suc n) = point n , λ _ → hunit

    -- One painting per label, followed by the remaining painting.
    tree : ℕ → Set
    tree zero = ⊤
    tree (suc k) = (T → tree k) × tree k

  frame4 : Set
  frame4 = Dom (fullframe (toPre 4 (point 4)))

  frame4-shape : frame4 ≡
    ((((⊤ × (T → tree 3)) × (T → tree 2)) × (T → tree 1)) × (T → tree 0))
  frame4-shape = refl

  -- The painting step moves a layer to the frame while keeping the
  -- same prefix and filler at arbitrary indices.
  module _ {n : ℕ} (p k : ℕ) (D : Pre n) (E : Fil D) where
    frame-step : frame (p +1) k D ≡ hΣ (frame p (k +1) D) (layer p k D)
    frame-step = refl

    painting-base : (d : Dom (frame p 0 D)) → painting p 0 D E d ≡ E p d
    painting-base d = refl

    painting-step : (d : Dom (frame p (k +1) D))
      → painting p (k +1) D E d
        ≡ hΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))
    painting-step d = refl

    layer-step : (d : Dom (frame p (k +1) (D ∷ E)))
      → layer p k (D ∷ E) d
        ≡ hΠ T (λ ε → painting p k D E (restr-frame p k (D ∷ E) 0 tt ε d))
    layer-step d = refl

  module _ {n : ℕ} (p k : ℕ) (D : Pre (n +1)) where
    restr-painting-zero : (F : Fil D) (ε : T) (d : Dom (frame p (k +1) D))
      (l : Dom (layer p k D d))
      (c : Dom (painting (p +1) k D F (d , l)))
      → restr-painting p k D F 0 tt ε d (l , c) ≡ l ε
    restr-painting-zero F ε d l c = refl

  module _ {n : ℕ} (p k : ℕ) (D : Pre (n +2)) where
    coherence-step : (q : ℕ) .(hq : q ≤ k) (r : ℕ) .(hr : r ≤ q)
      (ε ω : T) (dl : Dom (frame (p +1) (k +2) D))
      → coh-frame (p +1) k D q hq r hr ε ω dl
        ≡ λ i → coh-frame p (k +1) D (q +1) hq (r +1) hr ε ω (fst dl) i ,
                coh-layer p k D q hq r hr ε ω (fst dl) (snd dl) i
    coherence-step q hq r hr ε ω dl = refl
