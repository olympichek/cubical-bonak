# Filling a hexagon of sections

Given six sections and the paths of a [hexagon](/Bonak/Truncations/Coherence/Hexagon.lagda.md), rigidity of the section at one vertex suffices to fill the hexagon. Close the Moore path of vertical slices in the space of sections. Evaluating its diagonal and the two squares gives a filling at each argument, even when the fibres have higher paths.

```agda
module Bonak.Parametricity.Proofs.SectionHexagon where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv using (Path)
open import Bonak.Lib.Relations using (Rigid; pathProp)
open import Bonak.Truncations.Coherence.Hexagon using (Hexagon; hexagon)
open import Bonak.Lib.MoorePath using (last; _▹_; closeMoorePathP)

module SectionHexagon {Γ : Set₁} (X Y : Γ → Set)
  (Q R S : (γ : Γ) → Y γ → X γ)
  {a b c d e f : (γ : Γ) → Y γ}
  (l : a ≡ c) (r : b ≡ d) (z : e ≡ f)
  (k : Path ((γ : Γ) → X γ) (λ γ → Q γ (a γ)) (λ γ → R γ (b γ)))
  (u : Path ((γ : Γ) → X γ) (λ γ → Q γ (c γ)) (λ γ → S γ (e γ)))
  (v : Path ((γ : Γ) → X γ) (λ γ → R γ (d γ)) (λ γ → S γ (f γ))) where

  Point : Γ → Set
  Point γ = Hexagon (Q γ) (R γ) (S γ)
    (λ i → l i γ) (λ i → r i γ) (λ i → z i γ)
    (λ i → k i γ) (λ i → u i γ) (λ i → v i γ)

  fillAt : Rigid {A = (γ : Γ) → X γ} (λ γ → S γ (e γ)) → (γ : Γ) → Point γ
  fillAt h γ = hexagon (λ i j → H .snd .fst i j γ)
                      (λ j → H .fst j γ)
                      (λ i j → H .snd .snd i j γ)
    where
    H : Hexagon {X = (δ : Γ) → X δ} {Y = (δ : Γ) → Y δ}
      (λ y δ → Q δ (y δ)) (λ y δ → R δ (y δ)) (λ y δ → S δ (y δ)) l r z k u v
    H = closeMoorePathP
      ((λ i → Path ((δ : Γ) → X δ) (λ δ → Q δ (l i δ)) (λ δ → R δ (r i δ))) ▹
        last (λ i → u i ≡ v i)) k (pathProp h) (λ j δ → S δ (z j δ))
```
