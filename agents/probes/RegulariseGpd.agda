module agents.probes.RegulariseGpd where

open import Bonak.Lib.Prelude
open import Bonak.Examples.νGpd using (SemiSimplicial5)
open import Bonak.Examples.Regularise

SemiSimplicial5′ : Set₁
SemiSimplicial5′ = regularise SemiSimplicial5
