# Curried prefixes

With one face label, the [external sequence](/Bonak/Parametricity/TwoLTT/Prefixes.lagda.md#the-external-sequence) has a more familiar form. A filler family over the boundary of a simplex becomes a function of the faces in that boundary, taken one at a time. This page defines these curried prefixes and compares them with the ν-type tower.

```agda
{-# OPTIONS --two-level --termination-depth=2 #-}
open import Bonak.Parametricity.TwoLTT.Strict
open import Bonak.Parametricity.Universe using (Class)
import Bonak.Parametricity.TwoLTT.StrictFaces as StrictFaces
module Bonak.Parametricity.TwoLTT.Curried
  (V : Class) (ext : StrictExt) (default : StrictFaces.Default V ext) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma using (Σ-iso)
open import Bonak.Parametricity.Leibniz using (Leibniz)
open import Bonak.Parametricity.νType using (module Over; pre; fil)
open Class V
open Over V
open Over.Tower V `⊤ using (PreAt; toPre; current)
open import Bonak.Parametricity.TwoLTT.Prefixes V `⊤ ext default
  renaming (module Compare to CompareStage)
```

## Binders

`Binders X` presents dependent functions on `X` as functions of several arguments. The type `Args F` is the curried form of the type of functions with values in `F`.

```agda
record Binders (X : Set) : Set₂ where
  field
    Args : (X → Set₁) → Set₁
    argsIso : (F : X → Set₁) → Iso ((x : X) → F x) (Args F)
open Binders

none : Binders ⊤
Args none F = F tt
argsIso none F = iso (λ f → f tt) (λ u _ → u) (λ _ → refl) (λ _ → refl)

one : (X : Set) → Binders X
Args (one X) F = (x : X) → F x
argsIso (one X) F = iso (λ f → f) (λ f → f) (λ _ → refl) (λ _ → refl)
```

A function out of the unit type is determined by its value, so a layer with one label has the binders of its painting. The binders of a dependent sum are those of the first component followed by those of the second.

```agda
constant : {X : Set} → Binders X → Binders (⊤ → X)
Args (constant b) F = Args b (λ x → F (λ _ → x))
argsIso (constant b) F = compose
  (iso (λ f x → f (λ _ → x)) (λ f x → f (x tt)) (λ _ → refl) (λ _ → refl))
  (argsIso b (λ x → F (λ _ → x)))

join : {X : Set} {A : X → Set} → Binders X → ((x : X) → Binders (A x)) → Binders (Σ X A)
Args (join b c) F = Args b (λ x → Args (c x) (λ y → F (x , y)))
argsIso (join {X} {A} b c) F = compose
  (iso (λ f x → to (inner x) (λ y → f (x , y)))
       (λ { g (x , y) → back (inner x) (g x) y })
       (λ { f i (x , y) → left (inner x) (λ y → f (x , y)) i y })
       (λ g i x → right (inner x) (g x) i))
  (argsIso b (λ x → Args (c x) (λ y → F (x , y))))
  where
  inner : (x : X) → Iso ((y : A x) → F (x , y)) (Args (c x) (λ y → F (x , y)))
  inner x = argsIso (c x) (λ y → F (x , y))
```

## The faces of a boundary

The binders of a frame, layer or painting follow its definition. A painting without further layers consists of a single filler.

```agda
frame-binders : {n : ℕ} {S : Store n} (p k : ℕ) (c : Past S p) (D : Pre `⊤ S) →
                Binders (Dom (frame p k c D))
layer-binders : {n : ℕ} {S : Store n} (p k : ℕ) (c : Past S p) (D : Pre `⊤ S)
                (d : Dom (frame p (suc k) c D)) → Binders (Dom (layer p k c D d))
painting-binders : {n : ℕ} {S : Store n} (p k : ℕ) (s₀ : Choices S) (D : Pre `⊤ S)
                   (E : Fil s₀ D) (d : Dom (frame p k (past s₀ p) D)) →
                   Binders (Dom (painting p k s₀ D E d))

frame-binders zero k c D = none
frame-binders (suc p) k (c , a) D =
  join (frame-binders p (suc k) c D) (layer-binders p k c D)

layer-binders {zero} p k c D d = none
layer-binders {suc n} {S , s₀} p k c D d =
  constant (painting-binders p k s₀ (D .pre) (D .fil) (restr-frame p k c D 0 tt tt d))

painting-binders p zero s₀ D E d = one _
painting-binders p (suc k) s₀ D E d =
  join (layer-binders p k (past s₀ p) D d) (λ l → painting-binders (suc p) k s₀ D E (d , l))

binders : (n : Rank) (d : Stage n) → Binders (boundary n d)
binders n d =
  frame-binders (num n) 0 (past (current (num n) e) (num n)) (toPre (num n) e)
  where e = Stage→PreAt n d
```

## The curried sequence

```agda
Curried : Rank → Set₁
curriedIso : (n : Rank) → Iso (Curried n) (Stage n)

Curried z = Unit*
Curried (s n) = Σ[ c ∈ Curried n ] Args (binders n (to (curriedIso n) c)) (λ _ → Universe)

curriedIso z = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
curriedIso (s n) = Σ-iso (curriedIso n) λ c →
  inverseIso (argsIso (binders n (to (curriedIso n) c)) (λ _ → Universe))

forgetCurried : (n : Rank) → Curried (s n) → Curried n
forgetCurried n = fst
```

The comparison composes this isomorphism with the [comparison of the external sequence](/Bonak/Parametricity/TwoLTT/Prefixes.lagda.md#the-comparison), and it also commutes with forgetting the last family.

```agda
module Compare (l : Leibniz) where
  open CompareStage l

  PreAt≃Curried : (n : Rank) → PreAt (num n) ≃ Curried n
  PreAt≃Curried n = compEquiv (PreAt≃Stage n) (equiv (inverseIso (curriedIso n)))

  PreAt≃Curried-forget : (n : Rank) (x : PreAt (num (s n))) →
    forgetCurried n (fst (PreAt≃Curried (s n)) x) ≡ fst (PreAt≃Curried n) (fst x)
  PreAt≃Curried-forget n x = refl
```
