# Coinduction

A dependent stream records one choice at each stage. A [coinductive system](#comparing-coinductive-systems) describes the possible inputs and continuations directly. A run of the system supplies the inputs.

## Dependent streams of choices

At state `x` the next answer has type `Ask p x`. That answer determines the state in which the rest of the stream lives.

```agda
module Bonak.Lib.Coinduction where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→PathP)
open import Bonak.Lib.Equiv using (isContr; isContr→isProp)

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

Scanning a stream gives the state at each index together with the remaining stream. The state at `suc p` reduces to a step from the state at `p`.

```agda
  scan : Choices → ∀ p → Σ (A p) (Stream p)
  scan s zero = start , s
  scan s (suc p) =
    let x , v = scan s p in step p x (choose v) , later v
```

## Uniqueness of a stream

An answer for every state gives a stream. If the answers at every state are unique, then so is the stream. The proof takes a path of states, because the states of two streams agree only up to the paths between the preceding answers.

```agda
  fill : (∀ p x → Ask p x) → ∀ p x → Stream p x
  choose (fill f p x) = f p x
  later (fill f p x) = fill f (suc p) (step p x (f p x))

  unique : (∀ p x → isProp (Ask p x)) → ∀ p (x : I → A p)
    (s : Stream p (x i0)) (t : Stream p (x i1)) → PathP (λ i → Stream p (x i)) s t
  choose (unique h p x s t i) =
    isProp→PathP (λ j → h p (x j)) (choose s) (choose t) i
  later (unique h p x s t i) = unique h (suc p)
    (λ j → step p (x j) (isProp→PathP (λ k → h p (x k)) (choose s) (choose t) j))
    (later s) (later t) i

  contract : (∀ p x → isContr (Ask p x)) → isContr Choices
  contract c = fill (λ p x → fst (c p x)) zero start ,
    unique (λ p x → isContr→isProp (c p x)) zero (λ _ → start) _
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
