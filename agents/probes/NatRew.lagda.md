# Addition with rewrite rules

A type indexed by a sum $p + k$ can be used at several splittings of the same number. For one term to typecheck at each of them, addition has to satisfy three equations definitionally.

- `p + zero ≡ p`
- `p + suc k ≡ suc (p + k)`
- `suc p + k ≡ suc (p + k)`

The built-in addition recurses on its first argument and gives only the third. This module proves the first two and registers them as rewrite rules. Nothing is postulated: the rules extend definitional equality, which requires the flag `--rewriting`.

Agda 2.9.0 warns that confluence checking in cubical mode may be incomplete. With `--local-confluence-check` these rules pass with that warning. With `--confluence-check` Agda reports three overlaps with built-in addition. For instance, `suc n + 0` can reduce to `suc n` or to `suc (n + 0)`. The latter reduces to the former by `+-zero`.

```agda
{-# OPTIONS --rewriting #-}

module agents.probes.NatRew where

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
