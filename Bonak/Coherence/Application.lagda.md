# Composition in Π-types

```agda
module Bonak.Coherence.Application where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Pasting
```

Evaluation of functions at a point `t` commutes with the composition of dependent paths up to a square. `ΠappCompose` relates the composite of the evaluated paths with the evaluation of the composite. Both lie over the same path `p ∙ q`, so the other two sides are constant. The proof composes over `compPath-filler`, and its last face is the filler of the composite of functions, evaluated at `t`.

```agda
ΠappCompose : {ℓa ℓt ℓq : Level} {A : Set ℓa} {T : Set ℓt}
  (Q : T → A → Set ℓq) (t : T)
  {x y z : A} {p : x ≡ y} {q : y ≡ z}
  {u : (s : T) → Q s x} {v : (s : T) → Q s y} {w : (s : T) → Q s z}
  (α : PathP (λ i → (s : T) → Q s (p i)) u v)
  (β : PathP (λ i → (s : T) → Q s (q i)) v w)
  → SquareP (λ _ i → Q t ((p ∙ q) i))
      (compPathP {P = Q t} (λ i → α i t) (λ i → β i t))
      (λ i → compPathP {P = λ a → (s : T) → Q s a} α β i t) refl refl
ΠappCompose {T = T} Q t {p = p} {q} {u} α β m i =
  comp′ (λ j → Q t (compPath-filler p q j i))
    (λ j → λ { (i = i0) → u t
             ; (i = i1) → β j t
             ; (m = i1) → compPathP-filler {P = λ a → (s : T) → Q s a} α β j i t })
    (α i t)
```

`ΠappSquare` assembles a square of functions from a square at each point `t`, over a square `B` in the base. Evaluation preserves the two faces that consist of a single path definitionally. On the two composite sides, `ΠappCompose` supplies the comparison.

```agda
ΠappSquare : {ℓa ℓt ℓq : Level} {A : Set ℓa} {T : Set ℓt}
  (Q : T → A → Set ℓq)
  {x₀ y₀ z₀ x₁ y₁ z₁ : A}
  {p₀ : x₀ ≡ y₀} {q₀ : y₀ ≡ z₀} {p₁ : x₁ ≡ y₁} {q₁ : y₁ ≡ z₁}
  {top : x₀ ≡ x₁} {bot : z₀ ≡ z₁}
  (B : Square top bot (p₀ ∙ q₀) (p₁ ∙ q₁))
  {u₀ : (t : T) → Q t x₀} {v₀ : (t : T) → Q t y₀} {w₀ : (t : T) → Q t z₀}
  {u₁ : (t : T) → Q t x₁} {v₁ : (t : T) → Q t y₁} {w₁ : (t : T) → Q t z₁}
  {α₀ : PathP (λ i → (t : T) → Q t (p₀ i)) u₀ v₀}
  {β₀ : PathP (λ i → (t : T) → Q t (q₀ i)) v₀ w₀}
  {α₁ : PathP (λ i → (t : T) → Q t (p₁ i)) u₁ v₁}
  {β₁ : PathP (λ i → (t : T) → Q t (q₁ i)) v₁ w₁}
  {topP : PathP (λ j → (t : T) → Q t (top j)) u₀ u₁}
  {botP : PathP (λ j → (t : T) → Q t (bot j)) w₀ w₁}
  → ((t : T) → SquareP (λ i j → Q t (B i j))
       (λ j → topP j t) (λ j → botP j t)
       (compPathP {P = Q t} (λ i → α₀ i t) (λ i → β₀ i t))
       (compPathP {P = Q t} (λ i → α₁ i t) (λ i → β₁ i t)))
  → SquareP (λ i j → (t : T) → Q t (B i j)) topP botP
      (compPathP {P = λ a → (t : T) → Q t a} α₀ β₀)
      (compPathP {P = λ a → (t : T) → Q t a} α₁ β₁)
ΠappSquare Q B {α₀ = α₀} {β₀} {α₁} {β₁} {topP} {botP} pointwise i j t =
  squareCubeP (λ _ a b → Q t (B a b))
    (λ _ j → topP j t) (λ _ j → botP j t)
    (λ m → ΠappCompose Q t α₀ β₀ m) (λ m → ΠappCompose Q t α₁ β₁ m)
    (pointwise t) i j
```
