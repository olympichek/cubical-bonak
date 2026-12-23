# Word diagrams and pseudofunctors

A word diagram is the same as a pseudofunctor from the locally discrete bicategory of the opposite [ν-semi-shape category](/Bonak/Truncations/Presheaf/Shape.lagda.md) to the [bicategory of 1-types](/Bonak/Lib/Bicategory.lagda.md#the-bicategory-of-1-types). The functions of a diagram act on words, and the reversed comparison paths give the unit and the compositor. A 2-cell of the source is a path of words, on which the diagram acts by `along`.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

open import Bonak.Lib.Truncation using (isSet)

module Bonak.Truncations.Presheaf.Gpd.Pseudofunctors (A : Set) (s : isSet A) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (GDom; isGroupoidDom; isSetΠ; isProp→PathP)
open import Bonak.Lib.Path using (lUnit; rUnit; lCancel; rCancel; congFunct)
open import Bonak.Lib.Equiv using (Iso; J; Path)
open import Bonak.Lib.Category using (_^op)
open import Bonak.Lib.Bicategory
open import Bonak.Truncations.Presheaf.Shape
open Words A
open import Bonak.Truncations.Presheaf.Gpd.Paths using (_·_; module Orientation)
open Orientation using (to; from; adjust; unitLaw)
open import Bonak.Truncations.Presheaf.Gpd.Diagram A
open Pseudofunctor

Source = locallyDiscrete ((νSemiShape A s) ^op)
Target = OneTypes lzero
module B = Bicategory Source
module T = Bicategory Target

Pseudo = Pseudofunctor Source Target
```

## From diagrams to pseudofunctors

A 1-cell of the source from `m` to `n` is a word from `n` to `m`, and the composite of `g` followed by `f` in the source is the word `f then g`. Naturality of the compositor holds by path induction on the 2-cell. The [orientation lemmas](/Bonak/Truncations/Presheaf/Gpd/Paths.lagda.md#orienting-the-comparisons) turn the three laws of the diagram at each point into the unitor and associator laws.

```agda
module _ (D : Diagram) where
  private
    c : ∀ {n m p} (f : Word n m) (g : Word m p) (x : El D p)
      → res D f (res D g x) ≡ res D (f then g) x
    c f g x = sym (cmp D f g x)

  toPseudo : Pseudo
  toPseudo .F₀ = obj D
  toPseudo .F₁ = res D
  toPseudo .F₂ = along D
  toPseudo .F₂-id f = refl
  toPseudo .F₂-⋆₂ α β i x = congFunct (λ w → res D w x) α β i
  toPseudo .unit n x = sym (idPath D n x)
  toPseudo .unit-invertible n = T.invertible (idPath D n)
    (λ i x → lCancel (idPath D n x) i) (λ i x → rCancel (idPath D n x) i)
  toPseudo .compositor g f = c f g
  toPseudo .compositor-invertible g f = T.invertible (cmp D f g)
    (λ i x → lCancel (cmp D f g x) i) (λ i x → rCancel (cmp D f g x) i)
  toPseudo .compositor-natural₁ {x = l} {f = g} α f =
    J (λ g' α → Path ((x : El D l) → res D f (res D g x) ≡ res D (f then g') x)
                  (λ x → cong (res D f) (along D α x) ∙ c f g' x)
                  (λ x → c f g x ∙ along D (cong (f then_) α) x))
      (λ i x → (sym (lUnit (c f g x)) ∙ rUnit (c f g x)) i) α
  toPseudo .compositor-natural₂ {x = l} g {g = f} β =
    J (λ f' β → Path ((x : El D l) → res D f (res D g x) ≡ res D (f' then g) x)
                  (λ x → along D β (res D g x) ∙ c f' g x)
                  (λ x → c f g x ∙ along D (cong (_then g) β) x))
      (λ i x → (sym (lUnit (c f g x)) ∙ rUnit (c f g x)) i) β
  toPseudo .leftUnitor-law {x = m} f i x =
    from (unitLaw (cong (res D f) (sym (idPath D m x))) (c f (identity m) x)
            (along D (right f) x))
      (rightLaw D f x) i
  toPseudo .rightUnitor-law {y = n} f i x =
    from (unitLaw (sym (idPath D n (res D f x))) (c (identity n) f x)
            (along D (left f) x))
      (leftLaw D f x) i
  toPseudo .associator-law h g f i x =
    from (Orientation.assocLaw (cong (res D f) (c g h x)) (c f (g then h) x)
            (λ j → res D (assoc f g h (~ j)) x)
            (c f g (res D h x)) (c (f then g) h x))
      (assocLaw D f g h x) i
```

## From pseudofunctors to diagrams

A pseudofunctor preserves identity 2-cells, so its action on a path of words agrees with the action of its 1-cells along that path. With this the laws of the pseudofunctor give the laws of the diagram at each point.

```agda
module _ (F : Pseudo) where
  image : ∀ {n m} {f g : Word n m} (e : f ≡ g) (x : _)
        → F .F₂ e x ≡ (λ i → F .F₁ (e i) x)
  image {f = f} =
    J (λ g e → ∀ x → F .F₂ e x ≡ (λ i → F .F₁ (e i) x)) (λ x i → F .F₂-id f i x)

  toDiagram : Diagram
  toDiagram .obj = F .F₀
  toDiagram .res = F .F₁
  toDiagram .idPath n x = sym (F .unit n x)
  toDiagram .cmp f g x = sym (F .compositor g f x)
  toDiagram .leftLaw {n} f x = to
    (adjust (λ i → (F .unit n (F .F₁ f x) ∙ F .compositor f (identity n) x)
                   ∙ image (left f) x i)
       refl
       (unitLaw (F .unit n (F .F₁ f x)) (F .compositor f (identity n) x)
          (λ i → F .F₁ (left f i) x)))
    (λ i → F .rightUnitor-law f i x)
  toDiagram .rightLaw {m = m} f x = to
    (adjust (λ i → (cong (F .F₁ f) (F .unit m x) ∙ F .compositor (identity m) f x)
                   ∙ image (right f) x i)
       refl
       (unitLaw (cong (F .F₁ f) (F .unit m x)) (F .compositor (identity m) f x)
          (λ i → F .F₁ (right f i) x)))
    (λ i → F .leftUnitor-law f i x)
  toDiagram .assocLaw f g h x = to
    (adjust (λ i → (cong (F .F₁ f) (F .compositor h g x) ∙ F .compositor (g then h) f x)
                   ∙ image (sym (assoc f g h)) x i)
       refl
       (Orientation.assocLaw (cong (F .F₁ f) (F .compositor h g x))
          (F .compositor (g then h) f x)
          (λ i → F .F₁ (assoc f g h (~ i)) x)
          (F .compositor g f (F .F₁ h x)) (F .compositor h (f then g) x)))
    (λ i → F .associator-law h g f i x)
```

## The round trips

Starting from a pseudofunctor, the object map, the action on 1-cells, the unit and the compositor are unchanged, and `image` gives the path between the two actions on 2-cells. The remaining fields are equations between 2-cells or proofs of invertibility, hence propositions. Starting from a diagram, all four components are unchanged.

```agda
module _ (F : Pseudo) where
  private
    G = toPseudo (toDiagram F)

    El′ : ℕ → Set
    El′ n = GDom (F .F₀ n)

    two : (i : I) → ∀ {n m} {f g : Word n m} → f ≡ g
        → (x : El′ m) → F .F₁ f x ≡ F .F₁ g x
    two i e x = image F e x (~ i)

    law : (m n : ℕ) {f g : I → El′ m → El′ n}
          {α β : (i : I) (x : El′ m) → f i x ≡ g i x}
          (u : α i0 ≡ β i0) (v : α i1 ≡ β i1) → PathP (λ i → α i ≡ β i) u v
    law m n {f} {g} {α} {β} = isProp→PathP
      (λ i → isSetΠ (λ x → isGroupoidDom (F .F₀ n) (f i x) (g i x)) (α i) (β i))

  roundtrip : G ≡ F
  roundtrip i .F₀ = F .F₀
  roundtrip i .F₁ = F .F₁
  roundtrip i .F₂ = two i
  roundtrip i .F₂-id {x} {y} f =
    law x y {α = λ i → two i refl} {β = λ _ _ → refl} (G .F₂-id f) (F .F₂-id f) i
  roundtrip i .F₂-⋆₂ {x} {y} α β =
    law x y {α = λ i → two i (α ∙ β)} {β = λ i a → two i α a ∙ two i β a}
      (G .F₂-⋆₂ α β) (F .F₂-⋆₂ α β) i
  roundtrip i .unit = F .unit
  roundtrip i .unit-invertible n =
    T.isPropInvertible {x = F .F₀ n} {F .F₀ n}
      (G .unit-invertible n) (F .unit-invertible n) i
  roundtrip i .compositor = F .compositor
  roundtrip i .compositor-invertible {x} {y} {z} f g =
    T.isPropInvertible {x = F .F₀ x} {F .F₀ z}
      (G .compositor-invertible f g) (F .compositor-invertible f g) i
  roundtrip i .compositor-natural₁ {x} {y} {z} {f} {f'} α g =
    law x z {α = λ i a → cong (F .F₁ g) (two i α a) ∙ F .compositor f' g a}
            {β = λ i a → F .compositor f g a ∙ two i (α B.▷ g) a}
      (G .compositor-natural₁ α g) (F .compositor-natural₁ α g) i
  roundtrip i .compositor-natural₂ {x} {y} {z} f {g} {g'} β =
    law x z {α = λ i a → two i β (F .F₁ f a) ∙ F .compositor f g' a}
            {β = λ i a → F .compositor f g a ∙ two i (f B.◁ β) a}
      (G .compositor-natural₂ f β) (F .compositor-natural₂ f β) i
  roundtrip i .leftUnitor-law {x} {y} f =
    law x y {α = λ i a → (cong (F .F₁ f) (F .unit x a) ∙ F .compositor (B.id₁ x) f a)
                         ∙ two i (B.leftUnitor f) a}
            {β = λ _ _ → refl}
      (G .leftUnitor-law f) (F .leftUnitor-law f) i
  roundtrip i .rightUnitor-law {x} {y} f =
    law x y {α = λ i a → (F .unit y (F .F₁ f a) ∙ F .compositor f (B.id₁ y) a)
                         ∙ two i (B.rightUnitor f) a}
            {β = λ _ _ → refl}
      (G .rightUnitor-law f) (F .rightUnitor-law f) i
  roundtrip i .associator-law {w} {x} {y} {z} f g k =
    law w z {α = λ i a → (cong (F .F₁ k) (F .compositor f g a)
                          ∙ F .compositor (f B.⋆₁ g) k a)
                         ∙ two i (B.associator f g k) a}
            {β = λ _ a → (refl ∙ F .compositor g k (F .F₁ f a))
                         ∙ F .compositor f (g B.⋆₁ k) a}
      (G .associator-law f g k) (F .associator-law f g k) i

pseudoIso : Iso Diagram Pseudo
pseudoIso .Iso.to = toPseudo
pseudoIso .Iso.back = toDiagram
pseudoIso .Iso.left D = diagramPath {D = toDiagram (toPseudo D)} {E = D}
  refl refl refl refl
pseudoIso .Iso.right = roundtrip
```
