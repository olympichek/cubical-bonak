# ν-type prefixes in two-level type theory

The [ν-type tower](/Bonak/Parametricity/νType.lagda.md) stores its face identities. In the outer level the faces can commute strictly, so an external sequence of prefixes needs no stored identities. This page defines that sequence and compares it with the prefixes of the tower at every external length. The comparison assumes the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md) and [outer function extensionality](/Bonak/Parametricity/TwoLTT/Strict.lagda.md#outer-function-extensionality). The parameter `default` supplies the identities at the positions that no boundary reaches. The comparison holds for every choice of it, and the Leibniz principle [provides one](/Bonak/Parametricity/TwoLTT/StrictFaces.lagda.md#the-next-stream).

```agda
{-# OPTIONS --two-level #-}
open import Bonak.Parametricity.TwoLTT.Strict
open import Bonak.Parametricity.Universe using (Class)
import Bonak.Parametricity.TwoLTT.StrictFaces as StrictFaces
module Bonak.Parametricity.TwoLTT.Prefixes
  (V : Class) (T : Class.Universe V) (ext : StrictExt)
  (default : StrictFaces.Default V ext) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv using (_≃_; isEquiv; equiv; asIso; idEquiv; invEquiv)
open import Bonak.Parametricity.Leibniz using (Leibniz)
open import Bonak.Parametricity.νType using (module Over)
open StrictFaces V ext
import Bonak.Parametricity.ContractibleCoherence as Faces
open Class V
open Over.Tower V T
```

## The external sequence

An external prefix of length `s n` consists of an external prefix of length `n` and a filler family over its full frames. To form these frames we read the external prefix as a prefix of the tower, where the stored identities are the [strict ones](/Bonak/Parametricity/TwoLTT/StrictFaces.lagda.md#the-next-stream).

```agda
Stage : Rank → Set₁
Stage→PreAt : (n : Rank) → Stage n → PreAt (num n)
strict-store : (n : Rank) (d : Stage n) →
  StrictStore (s n) (store (num n) (Stage→PreAt n d) , current (num n) (Stage→PreAt n d))

boundary : (n : Rank) → Stage n → Set
boundary n d = Dom (fullframe (num n) (Stage→PreAt n d))

Stage z = Unit*
Stage (s n) = Σ[ d ∈ Stage n ] (boundary n d → Universe)

faces : (n : Rank) (d : Stage n) → CohAt (num n) (Stage→PreAt n d)
faces n d = next-choices default n _ _ (strict-store n d)

Stage→PreAt z d = d
Stage→PreAt (s n) (d , E) = Stage→PreAt n d , E , faces n d

strict-store z d = ttˢ ,ˢ ttˢ
strict-store (s n) (d , E) =
  strict-store n d ,ˢ strict-choices default n _ _ (strict-store n d)

forgetStage : (n : Rank) → Stage (s n) → Stage n
forgetStage n = fst
```

## The comparison

By the Leibniz principle the stored identities form a contractible type, so nothing is lost by choosing the strict ones. The comparison is a family of equivalences indexed by the external numbers. It commutes with forgetting the last filler family.

```agda
module Compare (l : Leibniz) where
  open Faces.Compare l V T using (insert)

  Stage→PreAt-isEquiv : (n : Rank) → isEquiv (Stage→PreAt n)
  Stage→PreAt-isEquiv z = snd (idEquiv Unit*)
  Stage→PreAt-isEquiv (s n) =
    snd (equiv (insert (num n) (asIso (Stage→PreAt n , Stage→PreAt-isEquiv n))
      (λ _ → asIso (idEquiv _)) (faces n)))

  Stage≃PreAt : (n : Rank) → Stage n ≃ PreAt (num n)
  Stage≃PreAt n = Stage→PreAt n , Stage→PreAt-isEquiv n

  PreAt≃Stage : (n : Rank) → PreAt (num n) ≃ Stage n
  PreAt≃Stage n = invEquiv (Stage≃PreAt n)

  Stage→PreAt-forget : (n : Rank) (d : Stage (s n)) →
    fst (Stage→PreAt (s n) d) ≡ Stage→PreAt n (forgetStage n d)
  Stage→PreAt-forget n d = refl

  PreAt≃Stage-forget : (n : Rank) (x : PreAt (num (s n))) →
    forgetStage n (fst (PreAt≃Stage (s n)) x) ≡ fst (PreAt≃Stage n) (fst x)
  PreAt≃Stage-forget n x = refl
```
