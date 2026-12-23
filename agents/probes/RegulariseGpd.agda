module agents.probes.RegulariseGpd where

open import Bonak.Lib.Prelude
open import Bonak.Truncations.Examples.νGpd using (SemiSimplicial5)
open import Bonak.Truncations.Examples.Regularise

SemiSimplicial5′ : Set₁
SemiSimplicial5′ = regularise SemiSimplicial5
