module agents.probes.TypeComputation where

open import Bonak.Lib.Prelude
open import Bonak.Parametricity.Universe using (TypeUniverse)
open import Bonak.Parametricity.Leibniz using (Leibniz; preimage)
open import Bonak.Parametricity.Proofs.FaceIdentities using (module Computed)
open import Bonak.Parametricity.Examples.νType
open import Bonak.Truncations.Examples.Regularise using (regularise)

-- Check the displayed forms on the tower with computed choices.
module _ (l : Leibniz) where
  open Computed.Tower (preimage l) ⊤ TypeUniverse using (PreAt)

  types1 : SemiSimplicial1′ ≡ PreAt 1
  types1 = refl

  types2 : SemiSimplicial2′ ≡ PreAt 2
  types2 = refl

  types3 : SemiSimplicial3′ ≡ regularise (PreAt 3)
  types3 = refl

  types4 : SemiSimplicial4′ ≡ regularise (PreAt 4)
  types4 = refl

-- The last face uses the edges vw, vx and wx of the first three faces.
private
  domain : {A : Set} → (A → Set) → Set
  domain {A} _ = A

module _ (D : SemiSimplicial5′) (b : domain (snd D)) where
  private
    uvw = b .fst .fst .fst .snd tt
    uvx = b .fst .fst .snd tt
    uwx = b .fst .snd tt
    colour = uvw .fst tt .fst tt .fst tt
    v = uvw .fst tt .snd .fst tt
    w = uvw .snd .fst tt .fst tt
    x = uvx .fst tt .fst tt
    vw = uvw .snd .snd .fst tt
    vx = uvx .snd .fst tt
    wx = uwx .fst tt

  fourth-face : D .fst .snd
    (((tt , λ _ → (λ _ → (λ _ → colour) , v) , (λ _ → w) , vw) ,
      (λ _ → (λ _ → x) , vx)) , (λ _ → wx))
  fourth-face = b .snd tt
