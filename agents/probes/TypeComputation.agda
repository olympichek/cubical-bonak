module agents.probes.TypeComputation where

open import Bonak.Lib.Prelude
open import Bonak.Parametricity.Universe using (module Class; AllTypes)
open import Bonak.Parametricity.Leibniz using (Leibniz; preimage)
open import Bonak.Parametricity.Proofs.FaceIdentities using (module Computed)
open import Bonak.Parametricity.Examples.νType
open import Bonak.Truncations.Examples.Regularise using (regularise)

-- Check the displayed boundaries on the tower with computed choices. The
-- tower stores codes, so each displayed prefix is first converted by `code`.
module _ (l : Leibniz) where
  open Class AllTypes using (Universe; Dom)
  open Computed.Tower AllTypes (preimage l) (⊤ , tt)
    using (PreAt; toPre; fullframe)

  code : {A : Set} → (A → Set) → A → Universe
  code F x = F x , tt

  Next : (n : ℕ) {X : Set₁} → (X → PreAt n) → Set₁
  Next n {X} f = Σ[ D ∈ X ] (Dom (fullframe (toPre n (f D))) → Set)

  code1 : SemiSimplicial1′ → PreAt 1
  code1 (D , C) = D , code C

  code2 : SemiSimplicial2′ → PreAt 2
  code2 (D , V) = code1 D , code V

  types1 : SemiSimplicial1′ ≡ Next 0 {PreAt 0} (λ D → D)
  types1 = refl

  types2 : SemiSimplicial2′ ≡ Next 1 code1
  types2 = refl

  types3 : SemiSimplicial3′ ≡ regularise (Next 2 code2)
  types3 = refl

  code3 : Next 2 code2 → PreAt 3
  code3 (D , E) = code2 D , code E

  types4 : SemiSimplicial4′ ≡ regularise (Next 3 code3)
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
