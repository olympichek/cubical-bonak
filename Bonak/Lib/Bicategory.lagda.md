# Bicategories and pseudofunctors

A bicategory has objects, 1-cells between objects and 2-cells between parallel 1-cells. The 2-cells between two 1-cells form a set. Composition of 1-cells is associative and unital up to the invertible 2-cells `associator`, `leftUnitor` and `rightUnitor`.

```agda
module Bonak.Lib.Bicategory where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using
  (isProp; isSet; isProp→PathP; isProp→isSet; isSetΠ; HGpd; GDom; isGroupoidDom)
open import Bonak.Lib.Path using (lUnit; rUnit; assoc; congFunct; homotopyNatural)
open import Bonak.Lib.Category using (Category)

private variable
  ℓo ℓ₁ ℓ₂ ℓo' ℓ₁' ℓ₂' : Level
```

## Bicategories

Horizontal composition of 2-cells is presented by its two whiskerings. Composing a 1-cell `f` before a 2-cell `β` gives `f ◁ β`, and composing a 1-cell `g` after a 2-cell `α` gives `α ▷ g`. The law `interchange` says that the two ways of composing `α` and `β` horizontally agree.

```agda
record Bicategory (ℓo ℓ₁ ℓ₂ : Level) : Set (lsuc (ℓo ⊔ ℓ₁ ⊔ ℓ₂)) where
  infixl 17 _⋆₁_
  infixl 16 _◁_ _▷_
  infixr 14 _⋆₂_
  field
    Ob : Set ℓo
    Cell : Ob → Ob → Set ℓ₁
    Two : ∀ {x y} → Cell x y → Cell x y → Set ℓ₂
    isSetTwo : ∀ {x y} {f g : Cell x y} → isSet (Two f g)

    id₁ : (x : Ob) → Cell x x
    _⋆₁_ : ∀ {x y z} → Cell x y → Cell y z → Cell x z
    id₂ : ∀ {x y} (f : Cell x y) → Two f f
    _⋆₂_ : ∀ {x y} {f g h : Cell x y} → Two f g → Two g h → Two f h
    _◁_ : ∀ {x y z} (f : Cell x y) {g g' : Cell y z}
        → Two g g' → Two (f ⋆₁ g) (f ⋆₁ g')
    _▷_ : ∀ {x y z} {f f' : Cell x y}
        → Two f f' → (g : Cell y z) → Two (f ⋆₁ g) (f' ⋆₁ g)

    leftUnitor : ∀ {x y} (f : Cell x y) → Two (id₁ x ⋆₁ f) f
    leftUnitor⁻¹ : ∀ {x y} (f : Cell x y) → Two f (id₁ x ⋆₁ f)
    rightUnitor : ∀ {x y} (f : Cell x y) → Two (f ⋆₁ id₁ y) f
    rightUnitor⁻¹ : ∀ {x y} (f : Cell x y) → Two f (f ⋆₁ id₁ y)
    associator : ∀ {w x y z} (f : Cell w x) (g : Cell x y) (h : Cell y z)
               → Two ((f ⋆₁ g) ⋆₁ h) (f ⋆₁ (g ⋆₁ h))
    associator⁻¹ : ∀ {w x y z} (f : Cell w x) (g : Cell x y) (h : Cell y z)
                 → Two (f ⋆₁ (g ⋆₁ h)) ((f ⋆₁ g) ⋆₁ h)
```

The 2-cells between two fixed objects form a category under `_⋆₂_`, and both whiskerings preserve its identities and composites.

```agda
    ⋆₂-idL : ∀ {x y} {f g : Cell x y} (α : Two f g) → id₂ f ⋆₂ α ≡ α
    ⋆₂-idR : ∀ {x y} {f g : Cell x y} (α : Two f g) → α ⋆₂ id₂ g ≡ α
    ⋆₂-assoc : ∀ {x y} {f g h k : Cell x y} (α : Two f g) (β : Two g h) (γ : Two h k)
             → (α ⋆₂ β) ⋆₂ γ ≡ α ⋆₂ (β ⋆₂ γ)

    ◁-id : ∀ {x y z} (f : Cell x y) (g : Cell y z) → f ◁ id₂ g ≡ id₂ (f ⋆₁ g)
    ◁-⋆₂ : ∀ {x y z} (f : Cell x y) {g h k : Cell y z} (α : Two g h) (β : Two h k)
         → f ◁ (α ⋆₂ β) ≡ (f ◁ α) ⋆₂ (f ◁ β)
    ▷-id : ∀ {x y z} (f : Cell x y) (g : Cell y z) → id₂ f ▷ g ≡ id₂ (f ⋆₁ g)
    ▷-⋆₂ : ∀ {x y z} {f h k : Cell x y} (α : Two f h) (β : Two h k) (g : Cell y z)
         → (α ⋆₂ β) ▷ g ≡ (α ▷ g) ⋆₂ (β ▷ g)
    interchange : ∀ {x y z} {f f' : Cell x y} {g g' : Cell y z}
                  (α : Two f f') (β : Two g g')
                → (α ▷ g) ⋆₂ (f' ◁ β) ≡ (f ◁ β) ⋆₂ (α ▷ g')
```

The unitors and the associator are natural in each of their 1-cells and have the stated inverses.

```agda
    leftUnitor-natural : ∀ {x y} {f g : Cell x y} (α : Two f g)
      → (id₁ x ◁ α) ⋆₂ leftUnitor g ≡ leftUnitor f ⋆₂ α
    rightUnitor-natural : ∀ {x y} {f g : Cell x y} (α : Two f g)
      → (α ▷ id₁ y) ⋆₂ rightUnitor g ≡ rightUnitor f ⋆₂ α
    associator-natural₁ : ∀ {w x y z} {f f' : Cell w x} (α : Two f f')
        (g : Cell x y) (h : Cell y z)
      → ((α ▷ g) ▷ h) ⋆₂ associator f' g h ≡ associator f g h ⋆₂ (α ▷ (g ⋆₁ h))
    associator-natural₂ : ∀ {w x y z} (f : Cell w x) {g g' : Cell x y} (β : Two g g')
        (h : Cell y z)
      → ((f ◁ β) ▷ h) ⋆₂ associator f g' h ≡ associator f g h ⋆₂ (f ◁ (β ▷ h))
    associator-natural₃ : ∀ {w x y z} (f : Cell w x) (g : Cell x y)
        {h h' : Cell y z} (γ : Two h h')
      → ((f ⋆₁ g) ◁ γ) ⋆₂ associator f g h' ≡ associator f g h ⋆₂ (f ◁ (g ◁ γ))

    leftUnitor-inv : ∀ {x y} (f : Cell x y)
      → leftUnitor f ⋆₂ leftUnitor⁻¹ f ≡ id₂ (id₁ x ⋆₁ f)
    leftUnitor⁻¹-inv : ∀ {x y} (f : Cell x y)
      → leftUnitor⁻¹ f ⋆₂ leftUnitor f ≡ id₂ f
    rightUnitor-inv : ∀ {x y} (f : Cell x y)
      → rightUnitor f ⋆₂ rightUnitor⁻¹ f ≡ id₂ (f ⋆₁ id₁ y)
    rightUnitor⁻¹-inv : ∀ {x y} (f : Cell x y)
      → rightUnitor⁻¹ f ⋆₂ rightUnitor f ≡ id₂ f
    associator-inv : ∀ {w x y z} (f : Cell w x) (g : Cell x y) (h : Cell y z)
      → associator f g h ⋆₂ associator⁻¹ f g h ≡ id₂ ((f ⋆₁ g) ⋆₁ h)
    associator⁻¹-inv : ∀ {w x y z} (f : Cell w x) (g : Cell x y) (h : Cell y z)
      → associator⁻¹ f g h ⋆₂ associator f g h ≡ id₂ (f ⋆₁ (g ⋆₁ h))
```

The triangle and pentagon laws relate the associator to the unitors and to itself.

```agda
    triangle : ∀ {x y z} (f : Cell x y) (g : Cell y z)
      → associator f (id₁ y) g ⋆₂ (f ◁ leftUnitor g) ≡ rightUnitor f ▷ g
    pentagon : ∀ {v w x y z} (f : Cell v w) (g : Cell w x) (h : Cell x y) (k : Cell y z)
      → associator (f ⋆₁ g) h k ⋆₂ associator f g (h ⋆₁ k)
      ≡ ((associator f g h ▷ k) ⋆₂ associator f (g ⋆₁ h) k) ⋆₂ (f ◁ associator g h k)
```

## Invertible 2-cells

An inverse of a 2-cell is unique, so invertibility is a property.

```agda
  record Invertible {x y : Ob} {f g : Cell x y} (α : Two f g) : Set ℓ₂ where
    constructor invertible
    field
      inv : Two g f
      invR : α ⋆₂ inv ≡ id₂ f
      invL : inv ⋆₂ α ≡ id₂ g
  open Invertible public

  isPropInvertible : ∀ {x y} {f g : Cell x y} {α : Two f g} → isProp (Invertible α)
  isPropInvertible {f = f} {g} {α} u v i = invertible (p i)
    (isProp→PathP (λ j → isSetTwo (α ⋆₂ p j) (id₂ f)) (invR u) (invR v) i)
    (isProp→PathP (λ j → isSetTwo (p j ⋆₂ α) (id₂ g)) (invL u) (invL v) i)
    where
    p : inv u ≡ inv v
    p = sym (⋆₂-idR (inv u)) ∙ cong (inv u ⋆₂_) (sym (invR v))
      ∙ sym (⋆₂-assoc (inv u) α (inv v)) ∙ cong (_⋆₂ inv v) (invL u)
      ∙ ⋆₂-idL (inv v)
```

## Pseudofunctors

A pseudofunctor acts on objects, 1-cells and 2-cells. It preserves identities and composites of 2-cells strictly. For 1-cells it supplies the invertible comparisons `unit` and `compositor`.

```agda
record Pseudofunctor (B : Bicategory ℓo ℓ₁ ℓ₂) (D : Bicategory ℓo' ℓ₁' ℓ₂')
       : Set (ℓo ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓo' ⊔ ℓ₁' ⊔ ℓ₂') where
  private
    module B = Bicategory B
    module D = Bicategory D
  field
    F₀ : B.Ob → D.Ob
    F₁ : ∀ {x y} → B.Cell x y → D.Cell (F₀ x) (F₀ y)
    F₂ : ∀ {x y} {f g : B.Cell x y} → B.Two f g → D.Two (F₁ f) (F₁ g)
    F₂-id : ∀ {x y} (f : B.Cell x y) → F₂ (B.id₂ f) ≡ D.id₂ (F₁ f)
    F₂-⋆₂ : ∀ {x y} {f g h : B.Cell x y} (α : B.Two f g) (β : B.Two g h)
          → F₂ (α B.⋆₂ β) ≡ F₂ α D.⋆₂ F₂ β

    unit : (x : B.Ob) → D.Two (D.id₁ (F₀ x)) (F₁ (B.id₁ x))
    unit-invertible : (x : B.Ob) → D.Invertible (unit x)
    compositor : ∀ {x y z} (f : B.Cell x y) (g : B.Cell y z)
               → D.Two (F₁ f D.⋆₁ F₁ g) (F₁ (f B.⋆₁ g))
    compositor-invertible : ∀ {x y z} (f : B.Cell x y) (g : B.Cell y z)
                          → D.Invertible (compositor f g)
```

The compositor is natural in both 1-cells, and the comparisons are compatible with the unitors and associators of the two bicategories.

```agda
    compositor-natural₁ : ∀ {x y z} {f f' : B.Cell x y} (α : B.Two f f') (g : B.Cell y z)
      → (F₂ α D.▷ F₁ g) D.⋆₂ compositor f' g ≡ compositor f g D.⋆₂ F₂ (α B.▷ g)
    compositor-natural₂ : ∀ {x y z} (f : B.Cell x y) {g g' : B.Cell y z} (β : B.Two g g')
      → (F₁ f D.◁ F₂ β) D.⋆₂ compositor f g' ≡ compositor f g D.⋆₂ F₂ (f B.◁ β)
    leftUnitor-law : ∀ {x y} (f : B.Cell x y)
      → ((unit x D.▷ F₁ f) D.⋆₂ compositor (B.id₁ x) f) D.⋆₂ F₂ (B.leftUnitor f)
      ≡ D.leftUnitor (F₁ f)
    rightUnitor-law : ∀ {x y} (f : B.Cell x y)
      → ((F₁ f D.◁ unit y) D.⋆₂ compositor f (B.id₁ y)) D.⋆₂ F₂ (B.rightUnitor f)
      ≡ D.rightUnitor (F₁ f)
    associator-law : ∀ {w x y z} (f : B.Cell w x) (g : B.Cell x y) (k : B.Cell y z)
      → ((compositor f g D.▷ F₁ k) D.⋆₂ compositor (f B.⋆₁ g) k)
          D.⋆₂ F₂ (B.associator f g k)
      ≡ (D.associator (F₁ f) (F₁ g) (F₁ k) D.⋆₂ (F₁ f D.◁ compositor g k))
          D.⋆₂ compositor f (g B.⋆₁ k)
```

## The locally discrete bicategory of a category

The 1-cells are the arrows of the category and a 2-cell is a path between arrows. Arrows form sets, so any two parallel 2-cells are equal and every law holds.

```agda
locallyDiscrete : ∀ {ℓ ℓ'} → Category ℓ ℓ' → Bicategory ℓ ℓ' ℓ'
locallyDiscrete C = record
  { Ob = ob
  ; Cell = Hom[_,_]
  ; Two = _≡_
  ; isSetTwo = isProp→isSet (isSetHom _ _)
  ; id₁ = λ _ → id
  ; _⋆₁_ = _⋆_
  ; id₂ = λ _ → refl
  ; _⋆₂_ = _∙_
  ; _◁_ = λ f β → cong (f ⋆_) β
  ; _▷_ = λ α g → cong (_⋆ g) α
  ; leftUnitor = ⋆IdL
  ; leftUnitor⁻¹ = λ f → sym (⋆IdL f)
  ; rightUnitor = ⋆IdR
  ; rightUnitor⁻¹ = λ f → sym (⋆IdR f)
  ; associator = ⋆Assoc
  ; associator⁻¹ = λ f g h → sym (⋆Assoc f g h)
  ; ⋆₂-idL = λ _ → isSetHom _ _ _ _
  ; ⋆₂-idR = λ _ → isSetHom _ _ _ _
  ; ⋆₂-assoc = λ _ _ _ → isSetHom _ _ _ _
  ; ◁-id = λ _ _ → isSetHom _ _ _ _
  ; ◁-⋆₂ = λ _ _ _ → isSetHom _ _ _ _
  ; ▷-id = λ _ _ → isSetHom _ _ _ _
  ; ▷-⋆₂ = λ _ _ _ → isSetHom _ _ _ _
  ; interchange = λ _ _ → isSetHom _ _ _ _
  ; leftUnitor-natural = λ _ → isSetHom _ _ _ _
  ; rightUnitor-natural = λ _ → isSetHom _ _ _ _
  ; associator-natural₁ = λ _ _ _ → isSetHom _ _ _ _
  ; associator-natural₂ = λ _ _ _ → isSetHom _ _ _ _
  ; associator-natural₃ = λ _ _ _ → isSetHom _ _ _ _
  ; leftUnitor-inv = λ _ → isSetHom _ _ _ _
  ; leftUnitor⁻¹-inv = λ _ → isSetHom _ _ _ _
  ; rightUnitor-inv = λ _ → isSetHom _ _ _ _
  ; rightUnitor⁻¹-inv = λ _ → isSetHom _ _ _ _
  ; associator-inv = λ _ _ _ → isSetHom _ _ _ _
  ; associator⁻¹-inv = λ _ _ _ → isSetHom _ _ _ _
  ; triangle = λ _ _ → isSetHom _ _ _ _
  ; pentagon = λ _ _ _ _ → isSetHom _ _ _ _
  }
  where open Category C
```

## The bicategory of 1-types

The objects are 1-types, the 1-cells are functions and a 2-cell is a pointwise path between two functions. Composition of functions is strictly associative and unital, so the unitors and the associator are constant at `refl`. Whiskering a 2-cell by a function on the left reindexes it, and whiskering on the right applies the function to each path.

```agda
private
  swap : ∀ {ℓ} {X : Set ℓ} {a b : X} (p : a ≡ b) → p ∙ refl ≡ refl ∙ p
  swap p = sym (rUnit p) ∙ lUnit p

OneTypes : (ℓ : Level) → Bicategory (lsuc ℓ) ℓ ℓ
OneTypes ℓ = record
  { Ob = HGpd ℓ
  ; Cell = λ X Y → GDom X → GDom Y
  ; Two = λ f g → ∀ x → f x ≡ g x
  ; isSetTwo = λ {_} {Y} {f} {g} → isSetΠ (λ x → isGroupoidDom Y (f x) (g x))
  ; id₁ = λ _ x → x
  ; _⋆₁_ = λ f g x → g (f x)
  ; id₂ = λ _ _ → refl
  ; _⋆₂_ = λ α β x → α x ∙ β x
  ; _◁_ = λ f β x → β (f x)
  ; _▷_ = λ α g x → cong g (α x)
  ; leftUnitor = λ _ _ → refl
  ; leftUnitor⁻¹ = λ _ _ → refl
  ; rightUnitor = λ _ _ → refl
  ; rightUnitor⁻¹ = λ _ _ → refl
  ; associator = λ _ _ _ _ → refl
  ; associator⁻¹ = λ _ _ _ _ → refl
  ; ⋆₂-idL = λ α i x → lUnit (α x) (~ i)
  ; ⋆₂-idR = λ α i x → rUnit (α x) (~ i)
  ; ⋆₂-assoc = λ α β γ i x → assoc (α x) (β x) (γ x) (~ i)
  ; ◁-id = λ _ _ → refl
  ; ◁-⋆₂ = λ _ _ _ → refl
  ; ▷-id = λ _ _ → refl
  ; ▷-⋆₂ = λ α β g i x → congFunct g (α x) (β x) i
  ; interchange = λ {g = g} α β i x → homotopyNatural β (α x) i
  ; leftUnitor-natural = λ α i x → swap (α x) i
  ; rightUnitor-natural = λ α i x → swap (α x) i
  ; associator-natural₁ = λ α g h i x → swap (cong h (cong g (α x))) i
  ; associator-natural₂ = λ f β h i x → swap (cong h (β (f x))) i
  ; associator-natural₃ = λ f g γ i x → swap (γ (g (f x))) i
  ; leftUnitor-inv = λ _ i _ → rUnit refl (~ i)
  ; leftUnitor⁻¹-inv = λ _ i _ → rUnit refl (~ i)
  ; rightUnitor-inv = λ _ i _ → rUnit refl (~ i)
  ; rightUnitor⁻¹-inv = λ _ i _ → rUnit refl (~ i)
  ; associator-inv = λ _ _ _ i _ → rUnit refl (~ i)
  ; associator⁻¹-inv = λ _ _ _ i _ → rUnit refl (~ i)
  ; triangle = λ _ _ i _ → rUnit refl (~ i)
  ; pentagon = λ _ _ _ _ i _ → rUnit (refl ∙ refl) i
  }
```
