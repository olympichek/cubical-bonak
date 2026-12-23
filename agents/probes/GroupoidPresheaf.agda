{-# OPTIONS --no-require-unique-meta-solutions #-}

module agents.probes.GroupoidPresheaf where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet; isSet⊤; isSetBool)
open import Bonak.Lib.Equiv using (_≃_)
open import Bonak.Lib.Category using (_^op)
open import Bonak.Lib.Bicategory using (Pseudofunctor; locallyDiscrete; OneTypes)
open import Bonak.Truncations.Presheaf.Shape
import Bonak.Truncations.Presheaf.νGpd as Proof
import Bonak.Truncations.νGpd as Tower

module _ (A : Set) (s : isSet A) where
  correspondence : Tower.νGpds A ≃
    Pseudofunctor (locallyDiscrete ((νSemiShape A s) ^op)) (OneTypes lzero)
  correspondence = Proof.νGpds≃Pseudofunctor A s

  open import Bonak.Truncations.Presheaf.Gpd.Presentation A
  open import Bonak.Truncations.Presheaf.Gpd.WordAction A
  open Words A

  first-comparison : (P : Presentation) {n m k : ℕ}
                     (f : Word n m) (g : Word m k) (a : A) (x : X P (suc k))
                   → seq P f (skip a g) x ≡ seq P f g (face P k 0 tt a x)
  first-comparison P f g a x = refl

  first-face : (Y : Tower.νGpds A) (n : ℕ) (a : A) (x : X (read Y) (suc n))
             → face (read Y) n 0 tt a x ≡ x .fst a
  first-face Y n a x = refl

augmented : Tower.νGpds ⊤ ≡
  Pseudofunctor (locallyDiscrete ((νSemiShape ⊤ isSet⊤) ^op)) (OneTypes lzero)
augmented = Proof.νGpds≡Pseudofunctor ⊤ isSet⊤

semicubical : Tower.νGpds Bool ≡
  Pseudofunctor (locallyDiscrete ((νSemiShape Bool isSetBool) ^op)) (OneTypes lzero)
semicubical = Proof.νGpds≡Pseudofunctor Bool isSetBool
