{-# OPTIONS --rewriting #-}

module agents.probes.AdditionRewriting where

open import Bonak.Lib.Prelude using (ℕ; zero; suc; _≡_; refl)
open import Agda.Builtin.Nat public using (_+_)

-- Changing the split of a dimension p + k requires three reductions.
-- Built-in addition gives suc p + k ≡ suc (p + k). The rules below
-- supply p + zero ≡ p and p + suc k ≡ suc (p + k).
{-# BUILTIN REWRITE _≡_ #-}

+-zero : (p : ℕ) → p + zero ≡ p
+-zero zero      = refl
+-zero (suc p) i = suc (+-zero p i)

+-suc : (p k : ℕ) → p + suc k ≡ suc (p + k)
+-suc zero    k   = refl
+-suc (suc p) k i = suc (+-suc p k i)

-- Agda 2.9.0 warns that confluence checking in cubical mode may be
-- incomplete. The local check passes with that warning. The full
-- check reports three overlaps with built-in addition. For example,
-- suc n + 0 reduces to suc n or suc (n + 0), which join by +-zero.
{-# REWRITE +-zero #-}
{-# REWRITE +-suc #-}
