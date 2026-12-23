# Path composition and squares

Composition of paths is associative and unital up to a path, and functions preserve it. Each law is proved by path induction on one of the paths, starting from the filler of a composite with a reflexivity path.

```agda
module Bonak.Lib.Path where

open import Bonak.Lib.Prelude

private variable
  ℓ ℓ' : Level
  A B : Set ℓ
  x y z w : A
```

## The filler of a composite

The filler connects a path `p` to the composite `p ∙ q` while its right endpoint moves along `q`.

```agda
compPath-filler : (p : x ≡ y) (q : y ≡ z) → PathP (λ j → x ≡ q j) p (p ∙ q)
compPath-filler {x = x} p q j i =
  hfill (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (inS (p i)) j
```

## Groupoid laws

```agda
rUnit : (p : x ≡ y) → p ≡ p ∙ refl
rUnit p = compPath-filler p refl

lUnit : (p : x ≡ y) → p ≡ refl ∙ p
lUnit = pathInduction (λ _ p → p ≡ refl ∙ p) (rUnit refl)

rCancel : (p : x ≡ y) → p ∙ sym p ≡ refl
rCancel = pathInduction (λ _ p → p ∙ sym p ≡ refl) (sym (rUnit refl))

lCancel : (p : x ≡ y) → sym p ∙ p ≡ refl
lCancel p = rCancel (sym p)

assoc : (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) → p ∙ q ∙ r ≡ (p ∙ q) ∙ r
assoc p q = pathInduction (λ _ r → p ∙ q ∙ r ≡ (p ∙ q) ∙ r)
  (cong (p ∙_) (sym (rUnit q)) ∙ rUnit (p ∙ q))

symDistr : (p : x ≡ y) (q : y ≡ z) → sym (p ∙ q) ≡ sym q ∙ sym p
symDistr p = pathInduction (λ _ q → sym (p ∙ q) ≡ sym q ∙ sym p)
  (cong sym (sym (rUnit p)) ∙ lUnit (sym p))

congFunct : (f : A → B) (p : x ≡ y) (q : y ≡ z)
            → cong f (p ∙ q) ≡ cong f p ∙ cong f q
congFunct f p = pathInduction (λ _ q → cong f (p ∙ q) ≡ cong f p ∙ cong f q)
  (cong (λ r → cong f r) (sym (rUnit p)) ∙ rUnit (cong f p))

homotopyNatural : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} {f g : A → B}
                  (H : ∀ a → f a ≡ g a) {x y : A} (p : x ≡ y)
                  → cong f p ∙ H y ≡ H x ∙ cong g p
homotopyNatural {f = f} {g} H {x} =
  pathInduction (λ y p → cong f p ∙ H y ≡ H x ∙ cong g p)
    (sym (lUnit (H x)) ∙ rUnit (H x))
```

## Squares

A square has two horizontal edges `a₀₋` and `a₁₋`, and two vertical edges `a₋₀` and `a₋₁` joining their endpoints. It is a path from the first horizontal edge to the second over the vertical edges.

```agda
Square : {a₀₀ a₀₁ a₁₀ a₁₁ : A} → a₀₀ ≡ a₀₁ → a₁₀ ≡ a₁₁ → a₀₀ ≡ a₁₀ → a₀₁ ≡ a₁₁ → Set _
Square a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → a₋₀ i ≡ a₋₁ i) a₀₋ a₁₋
```

A square gives a path between the two composites around its boundary, and every such path fills a square. Path induction on both vertical edges reduces each direction to the unit laws.

```agda
module _ {a b : A} {r : a ≡ b} where
  Square→compPath : {c d : A} {p : a ≡ c} {q : b ≡ d} {s : c ≡ d}
                    → Square r s p q → p ∙ s ≡ r ∙ q
  Square→compPath {p = p} {q} {s} = pathInduction
    (λ d q → ∀ {c} (p : a ≡ c) (s : c ≡ d) → Square r s p q → p ∙ s ≡ r ∙ q)
    (pathInduction (λ c p → (s : c ≡ b) → Square r s p refl → p ∙ s ≡ r ∙ refl)
      (λ s h → sym (lUnit s) ∙ sym h ∙ rUnit r))
    q p s

  compPath→Square : {c d : A} {p : a ≡ c} {q : b ≡ d} {s : c ≡ d}
                    → p ∙ s ≡ r ∙ q → Square r s p q
  compPath→Square {p = p} {q} {s} = pathInduction
    (λ d q → ∀ {c} (p : a ≡ c) (s : c ≡ d) → p ∙ s ≡ r ∙ q → Square r s p q)
    (pathInduction (λ c p → (s : c ≡ b) → p ∙ s ≡ r ∙ refl → Square r s p refl)
      (λ s h → sym (lUnit s ∙ h ∙ sym (rUnit r))))
    q p s
```
