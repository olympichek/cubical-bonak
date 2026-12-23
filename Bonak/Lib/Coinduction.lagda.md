# Coinduction

A dependent stream records one choice at each stage. A [coinductive system](#comparing-coinductive-systems) describes the possible inputs and continuations directly. A run of the system supplies the inputs.

## Dependent streams of choices

At state `x` the next answer has type `Ask p x`. That answer determines the state in which the rest of the stream lives.

```agda
module Bonak.Lib.Coinduction where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→PathP)
open import Bonak.Lib.Identity public using ()
  renaming (_≡_ to _≡ᵉ_; refl to same; subst to cast; sym to reverse)

module Chain (A : ℕ → Set₁) (start : A zero)
             (Ask : (p : ℕ) → A p → Set₁)
             (step : (p : ℕ) (x : A p) → Ask p x → A (suc p)) where
  record Stream (p : ℕ) (x : A p) : Set₁ where
    coinductive
    field
      choose : Ask p x
      later : Stream (suc p) (step p x choose)
  open Stream public

  Choices = Stream zero start
```

## Tabulating a stream

In a table each state can be inspected at its index. The first state and all transitions come with inductive identity proofs, which reduce to reflexivity on a table obtained by scanning a stream.

```agda
  record Table : Set₁ where
    field
      at : ∀ p → A p
      first : start ≡ᵉ at zero
      value : ∀ p → Ask p (at p)
      link : ∀ p → step p (at p) (value p) ≡ᵉ at (suc p)
  open Table public

  scan : Choices → ∀ p → Σ (A p) (Stream p)
  scan s zero = start , s
  scan s (suc p) =
    let x , v = scan s p in step p x (choose v) , later v

  tabulate : Choices → Table
  at (tabulate s) p = fst (scan s p)
  first (tabulate s) = same
  value (tabulate s) p = choose (snd (scan s p))
  link (tabulate s) p = same
```

## Uniqueness along a chosen sequence

It suffices to prove that the answers are unique at the states of the chosen sequence. Transport along the alignment of the preceding states then compares the next answers.

```agda
  private
    arrive : ∀ {X : Set₁} {x y u v : X} (b : x ≡ y) (l : x ≡ᵉ u) (r : y ≡ᵉ v) →
      Σ[ q ∈ u ≡ v ] PathP (λ i → b i ≡ᵉ q i) l r
    arrive b same same = b , λ _ → same

  module _ (s : Table) (unique : ∀ p → isProp (Ask p (at s p))) (t : Table) where
    private
      points : ∀ p → at s p ≡ at t p
      answers : ∀ p → PathP (λ i → Ask p (points p i)) (value s p) (value t p)
      transition : ∀ p → Σ[ q ∈ at s (suc p) ≡ at t (suc p) ]
        PathP (λ i → step p (points p i) (answers p i) ≡ᵉ q i) (link s p) (link t p)
      points zero = fst (arrive refl (first s) (first t))
      points (suc p) = fst (transition p)
      answers p = isProp→PathP
        (λ i → transport (λ j → isProp (Ask p (points p (i ∧ j)))) (unique p))
        (value s p) (value t p)
      transition p = arrive (λ i → step p (points p i) (answers p i)) (link s p) (link t p)

    align : s ≡ t
    at (align i) p = points p i
    first (align i) = snd (arrive refl (first s) (first t)) i
    value (align i) p = answers p i
    link (align i) p = snd (transition p) i
```

The function `from` reconstructs a stream from a table. Transport is confined to this direction, and both transports compute on a scanned stream.

```agda
  from : (t : Table) (p : ℕ) (x : A p) → x ≡ᵉ at t p → Stream p x
  choose (from t p _ same) = value t p
  later (from t p _ same) = from t (suc p) _ (link t p)

  build : Table → Choices
  build t = from t zero start (first t)

  eta : (s : Choices) (p : ℕ) → from (tabulate s) p _ same ≡ snd (scan s p)
  choose (eta s p i) = choose (snd (scan s p))
  later (eta s p i) = eta s (suc p) i

  reduce : (t : Table) → (∀ u → t ≡ u) → ∀ s → build t ≡ s
  reduce t h s = cong build (h (tabulate s)) ∙ eta s zero
```

## Deterministic recursion

When an answer carries no information, the transitions amount to ordinary recursion on the row index.

```agda
module Rec (A : ℕ → Set₁) (start : A zero) (step : ∀ p → A p → A (suc p)) where
  open Chain A start (λ _ _ → Unit*) (λ p x _ → step p x) public

  run : ∀ p x → Stream p x
  choose (run p x) = tt*
  later (run p x) = run (suc p) (step p x)

  computed : Table
  computed = tabulate (run zero start)

  deterministic : isProp Table
  deterministic t = align t (λ _ _ _ → refl)
```

## Comparing coinductive systems

A system gives the type of the next input and a continuation for each possible input. A run supplies these inputs indefinitely. A match aligns these types by a path and continues for every pair of inputs related over that path.

```agda
record System : Set₂ where
  coinductive
  field
    Input : Set₁
    after : Input → System
open System public

record Run (s : System) : Set₁ where
  coinductive
  field
    item : Input s
    tail : Run (after s item)
open Run public

record Match (s t : System) : Set₂ where
  coinductive
  field
    inputs : Input s ≡ Input t
    extend : {x : Input s} {y : Input t} →
      PathP (λ i → inputs i) x y → Match (after s x) (after t y)
open Match public

private
  across : (A : I → Set₁) (i : I) → A i → (j : I) → A j
  across A i a j =
    transp (λ k → A ((i ∧ ~ k) ∨ (j ∧ k) ∨ (i ∧ j)))
      ((~ i ∧ ~ j) ∨ (i ∧ j)) a

sameSystem : ∀ {s t} → Match s t → s ≡ t
Input (sameSystem m i) = inputs m i
after (sameSystem m i) x =
  sameSystem (extend m (λ j → across (λ k → inputs m k) i x j)) i
```
