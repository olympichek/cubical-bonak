{-# OPTIONS --two-level #-}
open import Bonak.Parametricity.TwoLTT.Strict
module agents.probes.TwoLevel (ext : StrictExt) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv using (_≃_; to)
open import Bonak.Parametricity.Universe using (module Class; AllTypes; HTypes; HType)
open import Bonak.Parametricity.Leibniz using (Leibniz)
open import Bonak.Parametricity.νType
import Bonak.Parametricity.TwoLTT.Prefixes as Prefixes
import Bonak.Parametricity.TwoLTT.Curried as Curry
import Bonak.Parametricity.TwoLTT.Tower as Tower
open import Bonak.Parametricity.TwoLTT.Cofibrant using (Cofibrant; module Limits)
open import Bonak.Parametricity.TwoLTT.StrictFaces using (Default)

-- The comparison at a variable external length, for each instance and
-- any default identities.
module _ (l : Leibniz) (n : Rank) where
  unrestricted : (T : Set) (d : Default AllTypes ext) →
    νTypes.PreAt T (num n) ≃ Prefixes.Stage AllTypes (T , tt) ext d n
  unrestricted T d = Prefixes.Compare.PreAt≃Stage AllTypes (T , tt) ext d l n

  truncated : (h : ℕ) (T : HType h) (d : Default (HTypes h) ext) →
    νhTypes.PreAt h T (num n) ≃ Prefixes.Stage (HTypes h) T ext d n
  truncated h T d = Prefixes.Compare.PreAt≃Stage (HTypes h) T ext d l n

-- The curried prefixes with colours, vertices and edges. The default
-- identities are a variable, so these prefixes do not use them. From
-- length four on, the strict equations use `ext`, which does not compute.
module _ (d : Default AllTypes ext) where
  open Class AllTypes using (Universe; Dom)
  open Curry AllTypes ext d using (Curried)

  Colours : Set₁
  Colours = Σ (Unit* {lsuc lzero}) (λ _ → Universe)

  Vertices : Set₁
  Vertices = Σ Colours (λ { (_ , C) → Dom C → Universe })

  Edges : Set₁
  Edges = Σ Vertices (λ { ((_ , C) , V) → (c : Dom C) → Dom (V c) → Dom (V c) → Universe })

  length₃ : Curried (s (s (s z))) ≡ Edges
  length₃ = refl

-- The comparison of the whole tower, for each instance.
module _ (c : Cofibrant Rank (lsuc lzero)) (l : Leibniz) where
  open Limits c using (Limit)

  unrestricted∞ : (T : Set) (d : Default AllTypes ext) → νTypes.νTypes T ≃
    Limit (Prefixes.Stage AllTypes (T , tt) ext d)
      (Prefixes.forgetStage AllTypes (T , tt) ext d)
  unrestricted∞ T d = Tower.Compare.νTypes≃Limit AllTypes c ext l (T , tt) d

  truncated∞ : (h : ℕ) (T : HType h) (d : Default (HTypes h) ext) →
    νhTypes.νhTypes h T ≃ Limit (Prefixes.Stage (HTypes h) T ext d)
      (Prefixes.forgetStage (HTypes h) T ext d)
  truncated∞ h T d = Tower.Compare.νTypes≃Limit (HTypes h) c ext l T d
