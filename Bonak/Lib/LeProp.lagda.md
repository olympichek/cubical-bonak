# Order and equality on natural numbers

The order `_≤_` is defined by recursion on both numbers, with values `⊤` and `⊥`. Hence `suc n ≤ suc m` reduces to `n ≤ m`, and a bound on two successors is a bound on their predecessors without any lemma.

The tower operations take bounds as irrelevant arguments. If `F` takes its proof argument irrelevantly, then `F h` and `F g` are definitionally equal for proofs `h` and `g` of the same bound. This rule applies at irrelevant argument positions. It does not identify arbitrary variables `h g : n ≤ m` in relevant positions. Using a `Set`-valued order lets Cubical Agda generate transport clauses when a definition combines a bound with an indexed match.

```agda
module Bonak.Lib.LeProp where

open import Bonak.Lib.Prelude using (ℕ; zero; suc; ⊤; tt)

data ⊥ : Set where

exfalso : {ℓ : _} {A : Set ℓ} → ⊥ → A
exfalso ()

infix 4 _≤_
_≤_ : ℕ → ℕ → Set
zero  ≤ m     = ⊤
suc n ≤ zero  = ⊥
suc n ≤ suc m = n ≤ m

{-# INJECTIVE_FOR_INFERENCE _≤_ #-}

leR-refl : {n : ℕ} → n ≤ n
leR-refl {zero}  = tt
leR-refl {suc n} = leR-refl {n}
```

The transitivity and weakening lemmas recurse on the numbers, which they take explicitly.

```agda
le-trans : (n m p : ℕ) → .(n ≤ m) → .(m ≤ p) → n ≤ p
le-trans zero    m       p       _ _ = tt
le-trans (suc n) zero    p       () _
le-trans (suc n) (suc m) zero    _ ()
le-trans (suc n) (suc m) (suc p) h g = le-trans n m p h g

le-up : (n m : ℕ) → .(n ≤ m) → n ≤ suc m
le-up zero    m       _ = tt
le-up (suc n) zero    ()
le-up (suc n) (suc m) h = le-up n m h

le-down : (n m : ℕ) → .(suc n ≤ m) → n ≤ m
le-down zero    m       _ = tt
le-down (suc n) zero    ()
le-down (suc n) (suc m) h = le-down n m h
```

The operators leave the numbers implicit, as in `Hr ↕ ↑ Hq`. Because `_≤_` is a defined function, Agda does not by default infer the numbers from the type of a proof. The pragma `INJECTIVE_FOR_INFERENCE` above lets it do so in a module that sets `--no-require-unique-meta-solutions`. The inferred numbers are not the only solution, since `suc n ≤ suc m` and `n ≤ m` are the same type, but every solution gives a proof of that type, and the proofs are irrelevant.

```agda
infixl 45 _↕_
_↕_ : {n m p : ℕ} → .(n ≤ m) → .(m ≤ p) → n ≤ p
_↕_ {n} {m} {p} h g = le-trans n m p h g

infix 50 ↑_
↑_ : {n m : ℕ} → .(n ≤ m) → n ≤ suc m
↑_ {n} {m} h = le-up n m h

infix 50 ↓_
↓_ : {n m : ℕ} → .(suc n ≤ m) → n ≤ m
↓_ {n} {m} h = le-down n m h
```

## Equality

The equality `EqN` follows the same design: `EqN (suc n) (suc m)` reduces to `EqN n m`. A proof therefore passes unchanged through a recursion that decreases both numbers, and a clause for two different numbers is closed by an absurd pattern.

```agda
EqN : ℕ → ℕ → Set
EqN zero    zero    = ⊤
EqN zero    (suc m) = ⊥
EqN (suc n) zero    = ⊥
EqN (suc n) (suc m) = EqN n m

eqN-refl : (n : ℕ) → EqN n n
eqN-refl zero    = tt
eqN-refl (suc n) = eqN-refl n
```

A family over the numbers equal to `n` is determined by its member at `n`. The function `cast` moves a member at `m` to the member at `n`, and is the identity when `m` and `n` are numerals.

```agda
cast : {ℓ : _} (m n : ℕ) (P : (m' : ℕ) → .(EqN m' n) → Set ℓ)
       .(f : EqN m n) → P m f → P n (eqN-refl n)
cast zero    zero    P f x = x
cast zero    (suc n) P ()
cast (suc m) zero    P ()
cast (suc m) (suc n) P f x = cast m n (λ m' g → P (suc m') g) f x
```
