module agents.probes.RegulariseControls where

open import Bonak.Lib.Prelude
open import Bonak.Truncations.Examples.Regularise

module _ (A : Set) (x : A) (P : A → Set₁) (φ : I) (u : I → A) where
  constantT : regularise (P (transp (λ _ → A) i0 x)) ≡ P x
  constantT = refl

  constantH : regularise (P (hcomp′ {φ = φ} (λ _ _ → x) x)) ≡ P x
  constantH = refl

  varyingH : regularise (P (hcomp′ {φ = φ} (λ i _ → u i) (u i0)))
           ≡ P (hcomp′ {φ = φ} (λ i _ → u i) (u i0))
  varyingH = refl

module _ (A : I → Set) (x : A i0) (P : A i1 → Set₁) where
  varyingT : regularise (P (transp (λ i → A i) i0 x))
           ≡ P (transp (λ i → A i) i0 x)
  varyingT = refl
