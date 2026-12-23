# Examples of ν-groupoids

The arity `⊤` gives augmented semi-simplicial groupoids, and the arity `Bool` gives semi-cubical groupoids. A semi-simplicial groupoid is an augmented one whose first filler is the unit groupoid.

```agda
module Bonak.Truncations.Examples.νGpd where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (gunit)
open import Bonak.Truncations.Examples.Regularise using (regularise)
import Bonak.Truncations.νGpd

module Simplicial = Bonak.Truncations.νGpd ⊤
module Cubes = Bonak.Truncations.νGpd Bool

AugmentedSemiSimplicialGpd : Set₁
AugmentedSemiSimplicialGpd = Simplicial.νGpds

SemiSimplicialGpd : Set₁
SemiSimplicialGpd = Simplicial.νGpd→ 1 (tt* , λ _ → gunit)

SemiCubicalGpd : Set₁
SemiCubicalGpd = Cubes.νGpds
```

## Finite prefixes

The normal forms of `SemiSimplicial1` through `SemiSimplicial4` are identical to those in the [ν-set examples](/Bonak/Truncations/Examples/νSet.lagda.md#finite-prefixes) up to replacing `HSet` with `HGpd` and `Dom` with `GDom`. The same boundaries index the families of augmentations, vertices, edges and triangles.

```agda
SemiSimplicial1 : Set₁
SemiSimplicial1 = Simplicial.PreAt 1

SemiSimplicial2 : Set₁
SemiSimplicial2 = Simplicial.PreAt 2

SemiSimplicial3 : Set₁
SemiSimplicial3 = Simplicial.PreAt 3

SemiSimplicial4 : Set₁
SemiSimplicial4 = Simplicial.PreAt 4
```

### 5. Tetrahedra

The fifth family assigns a groupoid of fillers to each tetrahedral boundary. Its four triangles must agree on their shared edges. At each vertex, the three incident faces can be taken in six orders. These orders form a hexagon, and the two towers now differ in how they fill it.

```agda
SemiSimplicial5 : Set₁
SemiSimplicial5 = Simplicial.PreAt 5
```

In the ν-set tower, [`isSet→Hexagon`](/Bonak/Truncations/Coherence/Hexagon.lagda.md?plain=1#L48) fills the hexagon using the proof that the frame is a set. For `Simplicial.PreAt 5`, this leaves a term of the form `isSetDom A x x refl refl i j`, where `A` is the variable set of augmentations. Agda cannot reduce this term to `x`. The two expressions then occur as indices of the vertex family, so the type obtained by simplifying constant transports and compositions alone fails to typecheck.

In the ν-groupoid tower, [`coh2-frame`](/Bonak/Truncations/νGpd.lagda.md?plain=1#L113) constructs the hexagon explicitly. Here `SemiSimplicial5` computes fully after regularisation. The [`regularise` macro](/Bonak/Truncations/Examples/Regularise.lagda.md) removes every transport and homogeneous composition from the raw normal form, and Agda checks the resulting type in `Set₁`.

To reproduce the regularised form, load this file in Agda mode with `C-c C-l`, press `C-c C-n` and enter `regularise SemiSimplicial5`. This can take several minutes.

The first argument of the outermost `Σ` is the prefix through triangles. The final `λ D →` introduces the family of tetrahedra over that prefix.

```text
Σ
(Σ
 (Σ
  (Σ (Σ Unit* (λ D → ⊤ → HGpd lzero))
   (λ D → Σ ⊤ (λ a → ⊤ → D .snd tt .GDom) → HGpd lzero))
  (λ D →
     Σ
     (Σ ⊤
      (λ a →
         ⊤ → Σ (⊤ → D .fst .snd tt .GDom) (λ a₂ → D .snd (tt , a₂) .GDom)))
     (λ a → (a₁ : ⊤) → D .snd (tt , (λ ω → a .snd ω .fst a₁)) .GDom) →
     HGpd lzero))
 (λ D →
    Σ
    (Σ
     (Σ ⊤
      (λ a →
         ⊤ →
         Σ
         (⊤ →
          Σ (⊤ → D .fst .fst .snd tt .GDom)
          (λ a₂ → D .fst .snd (tt , a₂) .GDom))
         (λ a₂ →
            Σ ((a₃ : ⊤) → D .fst .snd (tt , (λ ω → a₂ ω .fst a₃)) .GDom)
            (λ a₃ → D .snd ((tt , a₂) , a₃) .GDom))))
     (λ a →
        (a₁ : ⊤) →
        Σ
        ((a₂ : ⊤) →
         D .fst .snd (tt , (λ ω → a .snd ω .fst a₁ .fst a₂)) .GDom)
        (λ a₂ → D .snd ((tt , (λ ω → a .snd ω .fst a₁)) , a₂) .GDom)))
    (λ a →
       (a₁ : ⊤) →
       D .snd
       ((tt ,
         (λ ω →
            (λ ω₁ → a .fst .snd ω .fst ω₁ .fst a₁) ,
            a .fst .snd ω .snd .fst a₁))
        , (λ ω → a .snd ω .fst a₁))
       .GDom) →
    HGpd lzero))
(λ D →
   Σ
   (Σ
    (Σ
     (Σ ⊤
      (λ a →
         ⊤ →
         Σ
         (⊤ →
          Σ
          (⊤ →
           Σ (⊤ → D .fst .fst .fst .snd tt .GDom)
           (λ a₂ → D .fst .fst .snd (tt , a₂) .GDom))
          (λ a₂ →
             Σ ((a₃ : ⊤) → D .fst .fst .snd (tt , (λ ω → a₂ ω .fst a₃)) .GDom)
             (λ a₃ → D .fst .snd ((tt , a₂) , a₃) .GDom)))
         (λ a₂ →
            Σ
            ((a₃ : ⊤) →
             Σ
             ((a₄ : ⊤) →
              D .fst .fst .snd (tt , (λ ω → a₂ ω .fst a₃ .fst a₄)) .GDom)
             (λ a₄ → D .fst .snd ((tt , (λ ω → a₂ ω .fst a₃)) , a₄) .GDom))
            (λ a₃ →
               Σ
               ((a₄ : ⊤) →
                D .fst .snd
                ((tt , (λ ω → (λ ω₁ → a₂ ω .fst ω₁ .fst a₄) , a₂ ω .snd .fst a₄)) ,
                 (λ ω → a₃ ω .fst a₄))
                .GDom)
               (λ a₄ → D .snd (((tt , a₂) , a₃) , a₄) .GDom)))))
     (λ a →
        (a₁ : ⊤) →
        Σ
        ((a₂ : ⊤) →
         Σ
         ((a₃ : ⊤) →
          D .fst .fst .snd (tt , (λ ω → a .snd ω .fst a₁ .fst a₂ .fst a₃))
          .GDom)
         (λ a₃ →
            D .fst .snd ((tt , (λ ω → a .snd ω .fst a₁ .fst a₂)) , a₃) .GDom))
        (λ a₂ →
           Σ
           ((a₃ : ⊤) →
            D .fst .snd
            ((tt ,
              (λ ω →
                 (λ ω₁ → a .snd ω .fst a₁ .fst ω₁ .fst a₃) ,
                 a .snd ω .fst a₁ .snd .fst a₃))
             , (λ ω → a₂ ω .fst a₃))
            .GDom)
           (λ a₃ →
              D .snd (((tt , (λ ω → a .snd ω .fst a₁)) , a₂) , a₃) .GDom))))
    (λ a →
       (a₁ : ⊤) →
       Σ
       ((a₂ : ⊤) →
        D .fst .snd
        ((tt ,
          (λ ω →
             (λ ω₁ → a .fst .snd ω .fst ω₁ .fst a₁ .fst a₂) ,
             a .fst .snd ω .snd .fst a₁ .fst a₂))
         , (λ ω → a .snd ω .fst a₁ .fst a₂))
        .GDom)
       (λ a₂ →
          D .snd
          (((tt ,
             (λ ω →
                (λ ω₁ → a .fst .snd ω .fst ω₁ .fst a₁) ,
                a .fst .snd ω .snd .fst a₁))
            , (λ ω → a .snd ω .fst a₁))
           , a₂)
          .GDom)))
   (λ a →
      (a₁ : ⊤) →
      D .snd
      (((tt ,
         (λ ω →
            (λ ω₁ →
               (λ ω₂ → a .fst .fst .snd ω .fst ω₁ .fst ω₂ .fst a₁) ,
               a .fst .fst .snd ω .fst ω₁ .snd .fst a₁)
            ,
            (λ ω₁ → a .fst .fst .snd ω .snd .fst ω₁ .fst a₁) ,
            a .fst .fst .snd ω .snd .snd .fst a₁))
        ,
        (λ ω →
           (λ ω₁ → a .fst .snd ω .fst ω₁ .fst a₁) ,
           a .fst .snd ω .snd .fst a₁))
       , (λ ω → a .snd ω .fst a₁))
      .GDom) →
   HGpd lzero)
```
