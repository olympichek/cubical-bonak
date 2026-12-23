# Categories and presheaves

A category has a type of objects and a set of morphisms between any two objects. Composition is written in diagrammatic order, so `f ⋆ g` applies `f` first. Since the morphisms form sets, two functors are equal as soon as their actions on objects and morphisms agree.

```agda
module Bonak.Lib.Category where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet; isSetΠ; isProp→PathP; HSet; Dom; isSetDom)

private variable
  ℓ ℓ' ℓC ℓC' ℓD ℓD' : Level

record Category (ℓ ℓ' : Level) : Set (lsuc (ℓ ⊔ ℓ')) where
  no-eta-equality
  infixr 9 _⋆_
  field
    ob : Set ℓ
    Hom[_,_] : ob → ob → Set ℓ'
    id : ∀ {x} → Hom[ x , x ]
    _⋆_ : ∀ {x y z} → Hom[ x , y ] → Hom[ y , z ] → Hom[ x , z ]
    ⋆IdL : ∀ {x y} (f : Hom[ x , y ]) → id ⋆ f ≡ f
    ⋆IdR : ∀ {x y} (f : Hom[ x , y ]) → f ⋆ id ≡ f
    ⋆Assoc : ∀ {x y z w} (f : Hom[ x , y ]) (g : Hom[ y , z ]) (h : Hom[ z , w ])
           → (f ⋆ g) ⋆ h ≡ f ⋆ (g ⋆ h)
    isSetHom : ∀ {x y} → isSet Hom[ x , y ]
```

The opposite category reverses the morphisms and the order of composition.

```agda
infix 30 _^op
_^op : Category ℓ ℓ' → Category ℓ ℓ'
(C ^op) .Category.ob = Category.ob C
(C ^op) .Category.Hom[_,_] x y = Category.Hom[_,_] C y x
(C ^op) .Category.id = Category.id C
(C ^op) .Category._⋆_ f g = Category._⋆_ C g f
(C ^op) .Category.⋆IdL = Category.⋆IdR C
(C ^op) .Category.⋆IdR = Category.⋆IdL C
(C ^op) .Category.⋆Assoc f g h = sym (Category.⋆Assoc C h g f)
(C ^op) .Category.isSetHom = Category.isSetHom C
```

## Functors

```agda
record Functor (C : Category ℓC ℓC') (D : Category ℓD ℓD')
               : Set (ℓC ⊔ ℓC' ⊔ ℓD ⊔ ℓD') where
  no-eta-equality
  private
    module C = Category C
    module D = Category D
  field
    F-ob : C.ob → D.ob
    F-hom : ∀ {x y} → C.Hom[ x , y ] → D.Hom[ F-ob x , F-ob y ]
    F-id : ∀ {x} → F-hom (C.id {x}) ≡ D.id
    F-seq : ∀ {x y z} (f : C.Hom[ x , y ]) (g : C.Hom[ y , z ])
          → F-hom (f C.⋆ g) ≡ F-hom f D.⋆ F-hom g
```

A path between two functors consists of a path between their actions on objects and, over it, a path between their actions on morphisms. The two functoriality laws are paths in a set of morphisms, so they agree over any such pair.

```agda
module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} where
  private
    module C = Category C
    module D = Category D
  open Functor

  Functor≡ : {F G : Functor C D} (h : (c : C.ob) → F-ob F c ≡ F-ob G c)
           → (∀ {c c'} (f : C.Hom[ c , c' ])
              → PathP (λ i → D.Hom[ h c i , h c' i ]) (F-hom F f) (F-hom G f))
           → F ≡ G
  Functor≡ h k i .F-ob c = h c i
  Functor≡ h k i .F-hom f = k f i
  Functor≡ {F} {G} h k i .F-id =
    isProp→PathP (λ j → D.isSetHom (k C.id j) D.id) (F-id F) (F-id G) i
  Functor≡ {F} {G} h k i .F-seq f g =
    isProp→PathP (λ j → D.isSetHom (k (f C.⋆ g) j) (k f j D.⋆ k g j))
      (F-seq F f g) (F-seq G f g) i
```

## Presheaves

The objects of the category of sets at level `ℓ` are the types of that level with a proof that they are sets. Its morphisms are functions. A presheaf on `C` is a functor from the opposite of `C` to a category of sets.

```agda
SET : (ℓ : Level) → Category (lsuc ℓ) ℓ
SET ℓ .Category.ob = HSet ℓ
SET ℓ .Category.Hom[_,_] X Y = Dom X → Dom Y
SET ℓ .Category.id x = x
SET ℓ .Category._⋆_ f g x = g (f x)
SET ℓ .Category.⋆IdL f = refl
SET ℓ .Category.⋆IdR f = refl
SET ℓ .Category.⋆Assoc f g h = refl
SET ℓ .Category.isSetHom {y = Y} = isSetΠ (λ _ → isSetDom Y)

Presheaf : Category ℓ ℓ' → (ℓS : Level) → Set (ℓ ⊔ ℓ' ⊔ lsuc ℓS)
Presheaf C ℓS = Functor (C ^op) (SET ℓS)
```
