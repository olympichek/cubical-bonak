# Examples of ν-sets

The arity `⊤` gives augmented semi-simplicial sets, and the arity `Bool` gives semi-cubical sets. A semi-simplicial set is an augmented one whose first filler is the unit set.

```agda
module Bonak.Truncations.Examples.νSet where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (hunit)
open import Bonak.Truncations.Examples.Regularise using (regularise)
import Bonak.Truncations.νSet

module Simplicial = Bonak.Truncations.νSet ⊤
module Cubes = Bonak.Truncations.νSet Bool

AugmentedSemiSimplicial : Set₁
AugmentedSemiSimplicial = Simplicial.νSets

SemiSimplicial : Set₁
SemiSimplicial = Simplicial.νSet→ 1 (tt* , λ _ → hunit)

SemiCubical : Set₁
SemiCubical = Cubes.νSets
```

## Finite prefixes

The number in each name counts filler families, starting with the augmentation. Each step of [`PreAt`](/Bonak/Truncations/νSet.lagda.md?plain=1#L214) adds a family of sets indexed by boundaries built from the preceding families. Read the outer chain of `Σ`s from the inside out, starting with the empty prefix `Unit*`. At each step, `D` is the prefix built so far.

To reproduce the output in [Agda mode](https://agda.readthedocs.io/en/v2.9.0/tools/emacs-mode.html#global-commands), load this file with `C-c C-l`, press `C-c C-n` and enter the name above the output, including the prime where shown.

### 1. Augmentation

The empty boundary has a single choice, so the first family amounts to a set of augmentations.

```agda
SemiSimplicial1 : Set₁
SemiSimplicial1 = Simplicial.PreAt 1
```

```text
Σ Unit* (λ D → ⊤ → HSet lzero)
```

### 2. Vertices

A vertex lies over an augmentation. The expression `Dom (D .snd tt)` is the underlying type of the set of augmentations. The argument of type `⊤` selects the unique face of a vertex.

```agda
SemiSimplicial2 : Set₁
SemiSimplicial2 = Simplicial.PreAt 2
```

```text
Σ (Σ Unit* (λ D → ⊤ → HSet lzero))
(λ D → Σ ⊤ (λ a → (a₁ : ⊤) → Dom (D .snd tt)) → HSet lzero)
```

### 3. Edges and regularity

An edge joins two vertices over the same augmentation. Agda computes the augmentation of the first vertex to use as the index of the second. This is where a transport first remains in the normal form.

```agda
SemiSimplicial3 : Set₁
SemiSimplicial3 = Simplicial.PreAt 3
```

```text
Σ
(Σ (Σ Unit* (λ D → ⊤ → HSet lzero))
 (λ D → Σ ⊤ (λ a → (a₁ : ⊤) → Dom (D .snd tt)) → HSet lzero))
(λ D →
   Σ
   (Σ ⊤
    (λ a →
       (a₁ : ⊤) →
       Σ ((a₂ : ⊤) → Dom (D .fst .snd tt))
       (λ a₂ → Dom (D .snd (tt , a₂)))))
   (λ a →
      (a₁ : ⊤) →
      Dom
      (D .snd
       (tt ,
        (λ ω →
           transp (λ i → Dom (D .fst .snd tt)) i0 (a .snd ω .fst a₁))))) →
   HSet lzero)
```

The family `λ i → Dom (D .fst .snd tt)` ignores `i`. Transport in this family should return the original augmentation `a .snd ω .fst a₁`. The rule that `transp (λ _ → A) i0 x` reduces to `x` is called **regularity**.

Cubical Agda lacks this general reduction rule. Here the type of augmentations comes from the variable `D`, so reduction stops at `transp`. We can still prove the equality by a path. As `j` runs from `i0` to `i1`, `transp (λ _ → A) j x` goes from the stuck transport to `x`. This is the proof of [`transportRefl`](/Bonak/Lib/Prelude.lagda.md?plain=1#L109).

We can use metaprogramming to make the shared augmentation visible. The [`regularise` macro](/Bonak/Truncations/Examples/Regularise.lagda.md) first asks Agda to normalise the type. It then walks the resulting syntax from the inside out, replacing each transport whose family ignores the interval variable with its input. Agda checks the new type in `Set₁`. The prime marks the result. Proving it equal to the original type is a separate task.

```agda
SemiSimplicial3′ : Set₁
SemiSimplicial3′ = regularise SemiSimplicial3
```

```text
Σ
(Σ (Σ Unit* (λ D → ⊤ → HSet lzero))
 (λ D → Σ ⊤ (λ a → ⊤ → D .snd tt .Dom) → HSet lzero))
(λ D →
   Σ
   (Σ ⊤
    (λ a →
       ⊤ → Σ (⊤ → D .fst .snd tt .Dom) (λ a₂ → D .snd (tt , a₂) .Dom)))
   (λ a → (a₁ : ⊤) → D .snd (tt , (λ ω → a .snd ω .fst a₁)) .Dom) →
   HSet lzero)
```

The second vertex now uses `a .snd ω .fst a₁` directly. Agda also prints some projections in postfix form, so `D .snd tt .Dom` means `Dom (D .snd tt)`.

### 4. Triangles

A triangle fills three edges with matching endpoints. The raw type also contains homogeneous compositions (`hcomp′`). When their sides are constant along the composition direction, the macro replaces each composition with its base. Here is the regularised form.

```agda
SemiSimplicial4 : Set₁
SemiSimplicial4 = Simplicial.PreAt 4

SemiSimplicial4′ : Set₁
SemiSimplicial4′ = regularise SemiSimplicial4
```

```text
Σ
(Σ
 (Σ (Σ Unit* (λ D → ⊤ → HSet lzero))
  (λ D → Σ ⊤ (λ a → ⊤ → D .snd tt .Dom) → HSet lzero))
 (λ D →
    Σ
    (Σ ⊤
     (λ a →
        ⊤ → Σ (⊤ → D .fst .snd tt .Dom) (λ a₂ → D .snd (tt , a₂) .Dom)))
    (λ a → (a₁ : ⊤) → D .snd (tt , (λ ω → a .snd ω .fst a₁)) .Dom) →
    HSet lzero))
(λ D →
   Σ
   (Σ
    (Σ ⊤
     (λ a →
        ⊤ →
        Σ
        (⊤ →
         Σ (⊤ → D .fst .fst .snd tt .Dom)
         (λ a₂ → D .fst .snd (tt , a₂) .Dom))
        (λ a₂ →
           Σ ((a₃ : ⊤) → D .fst .snd (tt , (λ ω → a₂ ω .fst a₃)) .Dom)
           (λ a₃ → D .snd ((tt , a₂) , a₃) .Dom))))
    (λ a →
       (a₁ : ⊤) →
       Σ
       ((a₂ : ⊤) →
        D .fst .snd (tt , (λ ω → a .snd ω .fst a₁ .fst a₂)) .Dom)
       (λ a₂ → D .snd ((tt , (λ ω → a .snd ω .fst a₁)) , a₂) .Dom)))
   (λ a →
      (a₁ : ⊤) →
      D .snd
      ((tt ,
        (λ ω →
           (λ ω₁ → a .fst .snd ω .fst ω₁ .fst a₁) ,
           a .fst .snd ω .snd .fst a₁))
       , (λ ω → a .snd ω .fst a₁))
      .Dom) →
   HSet lzero)
```
