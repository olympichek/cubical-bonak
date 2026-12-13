# Addition with rewrite rules

A type indexed by a sum $p + k$ can be used at several splittings of the same number. For one term to typecheck at each of them, addition has to satisfy three equations definitionally.

- `p + zero ≡ p`
- `p + suc k ≡ suc (p + k)`
- `suc p + k ≡ suc (p + k)`

The built-in addition recurses on its first argument and gives only the third. This module proves the first two and registers them as rewrite rules. Nothing is postulated: the rules extend definitional equality, which requires the flag `--rewriting`.

Agda’s confluence checker does not support `--cubical` and skips these rules with a warning. When requested with `--local-confluence-check`, it reports the overlap of `+-zero` with the built-in clause `suc n + m = suc (n + m)`, because it does not apply a rule while checking that same rule. The critical pair is joinable: `suc n + 0` reduces to `suc n` either directly or through `suc (n + 0)`.

```agda
{-# OPTIONS --rewriting #-}

module Bonak.Lib.NatRew where

open import Bonak.Lib.Prelude using (ℕ; zero; suc; _≡_; refl)
open import Agda.Builtin.Nat public using (_+_)

{-# BUILTIN REWRITE _≡_ #-}

+-zero : (p : ℕ) → p + zero ≡ p
+-zero zero      = refl
+-zero (suc p) i = suc (+-zero p i)

+-suc : (p k : ℕ) → p + suc k ≡ suc (p + k)
+-suc zero    k   = refl
+-suc (suc p) k i = suc (+-suc p k i)

{-# REWRITE +-zero #-}
{-# REWRITE +-suc #-}
```
