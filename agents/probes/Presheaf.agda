{-# OPTIONS --no-require-unique-meta-solutions #-}

module agents.probes.Presheaf where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet; isSet⊤; isSetBool; Dom)
open import Bonak.Lib.Equiv using (fiber; invEquiv)
open import Bonak.Lib.Category using (Functor; Presheaf)
open import Bonak.Truncations.Presheaf.Shape
import Bonak.Truncations.Presheaf.Set.Presentation as Faces
import Bonak.Truncations.Presheaf.νSet as Proof
import Bonak.Truncations.νSet as Tower

augmented : Tower.νSets ⊤ ≡ Presheaf (νSemiShape ⊤ isSet⊤) lzero
augmented = Proof.νSets≡Presheaf ⊤ isSet⊤

semicubical : Tower.νSets Bool ≡ Presheaf (νSemiShape Bool isSetBool) lzero
semicubical = Proof.νSets≡Presheaf Bool isSetBool

module _ (A : Set) (s : isSet A) where
  open Words A
  open Faces A
  open Tower A
  open Functor

  keep-skip : {n m p : ℕ} (a : A) (f : Word n m) (g : Word m p)
            → _then_ {n} {suc m} {suc p} (skip a f) (keep g) ≡ skip a (f then g)
  keep-skip a f g = refl

  first-face : (P : Presentation) (n : ℕ) (a : A) (x : X P (suc n))
             → act P (δ n 0 tt a) x ≡ act P (identity n) (face P n 0 tt a x)
  first-face P n a x = refl

  first-filler : (F : Presheaf (νSemiShape A s) lzero)
               → Dom (this (invEquiv (Proof.νSets≃Presheaf A s) .fst F) tt)
               ≡ fiber (λ (_ : Dom (F .F-ob 0)) → tt) tt
  first-filler F = refl

module _ (A : Set) where
  open import Bonak.Lib.LeProp
  open import Bonak.Truncations.Presheaf.Set.Matching A using (Base; Boundary; unroll)
  open import Bonak.Truncations.Presheaf.Set.Tower A using (read)
  open Tower A
  open Faces A using (face; X)

  read-zero : (Y : νSets) (n : ℕ) (a : A) (x : X (read Y) (n +1))
            → face (read Y) n 0 tt a x ≡ x .fst a
  read-zero Y n a x = refl

  module _ {n : ℕ} (p k : ℕ) (D : Pre (n +2)) (d : Base p (k +2) D)
           .(h : k ≤ n) (l : Dom (layer p (k +1) D d))
           (b : Boundary (p +1) (k +1) D (d , l)) where
    restored = unroll p (k +1) D d h .fst (l , b) .fst

    unroll-zero : (a : A) → restored 0 tt a ≡ l a
    unroll-zero a = refl

    unroll-next : (q : ℕ) .(j : q ≤ k) (a : A) →
      restored (q +1) j a ≡ (restr-layer p k D q j a d l , b .fst q j a)
    unroll-next q j a = refl
