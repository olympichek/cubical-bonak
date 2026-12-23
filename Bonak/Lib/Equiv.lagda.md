# Equivalences and univalence

An isomorphism specifies maps and both inverse laws. To obtain an equivalence we contract the fibres of the forward map. The universe path associated to an equivalence uses Agda’s primitive Glue type.

```agda
module Bonak.Lib.Equiv where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prelude public using () renaming (pathInduction to J)
open import Bonak.Lib.Truncation using (isProp; isProp→PathP)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; prim^unglue)
open import Agda.Builtin.Cubical.Equiv public
  using (_≃_; isEquiv; equiv-proof)
import Agda.Builtin.Cubical.Equiv as Builtin
import Agda.Builtin.Cubical.HCompU as HU
open HU.Helpers public using (fiber; isContr)

private variable
  ℓ ℓ' ℓ'' : Level
  A B X Y Z : Set ℓ

Path : (A : Set ℓ) → A → A → Set ℓ
Path _ = _≡_

isContr→isProp : isContr A → isProp A
isContr→isProp (c , h) x y = sym (h x) ∙ h y

isContrΣ : {B : A → Set ℓ'} → isContr A → (∀ x → isContr (B x)) → isContr (Σ A B)
isContrΣ {B = B} (x , h) c = (x , fst (c x)) ,
  λ { (y , v) i → h y i , isProp→PathP (λ j → isContr→isProp (c (h y j)))
                              (fst (c x)) v i }

isContrSingl : (a : A) → isContr (Σ[ x ∈ A ] (a ≡ x))
isContrSingl a = (a , refl) , λ { (x , p) i → p i , λ j → p (i ∧ j) }

isContrSinglP : (A : I → Set ℓ) (x : A i0) → isContr (Σ (A i1) (PathP A x))
isContrSinglP A x = (transport (λ i → A i) x , λ i → transp (λ j → A (i ∧ j)) (~ i) x) ,
  λ { (y , p) i → transp (λ j → A (i ∨ j)) i (p i) ,
       λ k → transp (λ j → A (k ∧ (i ∨ j))) (i ∨ ~ k) (p (k ∧ i)) }
```

## From inverse laws to contractible fibres

To compare two points of a fibre, pull their paths back to the source by the inverse map. The inverse laws fill a square whose image connects the original paths over the resulting source path.

```agda
record Iso (X : Set ℓ) (Y : Set ℓ') : Set (ℓ ⊔ ℓ') where
  constructor iso
  field
    to : X → Y
    back : Y → X
    left : ∀ x → back (to x) ≡ x
    right : ∀ y → to (back y) ≡ y
open Iso public

compose : Iso X Y → Iso Y Z → Iso X Z
compose f g = iso (λ x → to g (to f x)) (λ z → back f (back g z))
  (λ x → cong (back f) (left g (to f x)) ∙ left f x)
  (λ z → cong (to g) (right f (back g z)) ∙ right g z)

inverseIso : Iso X Y → Iso Y X
inverseIso f = iso (back f) (to f) (right f) (left f)

module _ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (e : Iso A B) where
  private
    f = to e
    g = back e

    module _ (y : B) where
      leg : (x : A) → f x ≡ y → I → I → A
      leg x p i = hfill (λ j → λ { (i = i0) → g y ; (i = i1) → left e x j })
                        (inS (g (p (~ i))))

      module _ (a b : A) (p : f a ≡ y) (q : f b ≡ y) where
        join : I → I → A
        join i = hfill (λ j → λ { (i = i0) → leg a p j i1
                                ; (i = i1) → leg b q j i1 }) (inS (g y))
        boundary : I → I → A
        boundary i j = hcomp′ (λ k → λ
          { (i = i0) → leg a p j (~ k)
          ; (i = i1) → leg b q j (~ k)
          ; (j = i0) → g y
          ; (j = i1) → left e (join i i1) (~ k) }) (join i j)

        fibre : _≡_ {A = Σ A (λ x → f x ≡ y)} (a , p) (b , q)
        fst (fibre i) = join i i1
        snd (fibre i) j = hcomp′ (λ k → λ
          { (i = i0) → right e (p j) k
          ; (i = i1) → right e (q j) k
          ; (j = i0) → right e (f (join i i1)) k
          ; (j = i1) → right e y k }) (f (boundary i (~ j)))

  equiv : A ≃ B
  fst equiv = f
  equiv-proof (snd equiv) y = (g y , right e y) ,
    λ { (x , p) → fibre y (g y) x (right e y) p }

invEq : A ≃ B → B → A
invEq e y = equiv-proof (snd e) y .fst .fst

secEq : (e : A ≃ B) (y : B) → fst e (invEq e y) ≡ y
secEq e y = equiv-proof (snd e) y .fst .snd

retEq : (e : A ≃ B) (x : A) → invEq e (fst e x) ≡ x
retEq e x i = equiv-proof (snd e) (fst e x) .snd (x , refl) i .fst

asIso : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → Iso A B
asIso e = iso (fst e) (invEq e) (retEq e) (secEq e)

compEquiv : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} → A ≃ B → B ≃ C → A ≃ C
compEquiv e f = equiv (compose (asIso e) (asIso f))

invEquiv : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → B ≃ A
invEquiv e = equiv (inverseIso (asIso e))

pathToEquiv : A ≡ B → A ≃ B
pathToEquiv p = Builtin.pathToEquiv (λ i → p i)

substEquiv : {A : Set ℓ} (P : A → Set ℓ') {x y : A} → x ≡ y → P x ≃ P y
substEquiv P p = pathToEquiv (λ i → P (p i))
```

## Constructing equivalences

Two propositions are equivalent as soon as each implies the other. A family of equivalences acts on dependent functions by composition. A map with a right inverse is an equivalence when that inverse is one.

```agda
propBiimpl→Equiv : {A : Set ℓ} {B : Set ℓ'} → isProp A → isProp B
                   → (A → B) → (B → A) → A ≃ B
propBiimpl→Equiv h k f g = equiv (iso f g (λ x → h _ x) (λ y → k _ y))

equivΠCod : {A : Set ℓ} {F : A → Set ℓ'} {G : A → Set ℓ''}
            → ((x : A) → F x ≃ G x) → ((x : A) → F x) ≃ ((x : A) → G x)
equivΠCod k = equiv (iso (λ f x → fst (k x) (f x)) (λ g x → invEq (k x) (g x))
  (λ f i x → retEq (k x) (f x) i) (λ g i x → secEq (k x) (g x) i))

precomposesToId→Equiv : {A : Set ℓ} {B : Set ℓ'} (f : A → B) (g : B → A)
                        → Path (B → B) (λ y → f (g y)) (λ y → y) → isEquiv g → isEquiv f
precomposesToId→Equiv f g h e = snd (equiv (iso f g law (λ y i → h i y)))
  where
  law : ∀ x → g (f x) ≡ x
  law x = cong (λ z → g (f z)) (sym (secEq (g , e) x))
          ∙ cong g (λ i → h i (invEq (g , e) x)) ∙ secEq (g , e) x
```

## Transport along univalence

The unglue map starts at the given function and ends at the identity. Gluing a point gives a dependent path over the universe path. Transport along that path agrees with evaluation of the function.

```agda
private
  idProof : isEquiv (λ (a : A) → a)
  equiv-proof idProof b = (b , refl) ,
    λ { (x , p) j → p (~ j) , λ k → p (~ j ∨ k) }

idEquiv : (A : Set ℓ) → A ≃ A
idEquiv A = (λ a → a) , idProof

ua : {A B : Set ℓ} → A ≃ B → A ≡ B
ua {A = A} {B = B} e i = primGlue B {φ = i ∨ ~ i}
  (λ { (i = i0) → A ; (i = i1) → B })
  (λ { (i = i0) → e ; (i = i1) → (λ x → x) , idProof })

ua-unglue : {A B : Set ℓ} → (e : A ≃ B) (i : I) → ua e i → B
ua-unglue e i x = prim^unglue {φ = i ∨ ~ i} x

ua-gluePt : {A B : Set ℓ} → (e : A ≃ B) (i : I) → A → ua e i
ua-gluePt e i x = prim^glue {φ = i ∨ ~ i}
  (λ { (i = i0) → x ; (i = i1) → fst e x }) (fst e x)

ua-ungluePath : {A B : Set ℓ} → (e : A ≃ B) {x : A} {y : B} →
  PathP (λ i → ua e i) x y → fst e x ≡ y
ua-ungluePath e p i = ua-unglue e i (p i)

uaβ : {A B : Set ℓ} → (e : A ≃ B) (x : A) → transport (ua e) x ≡ fst e x
uaβ e x = transportRefl (fst e x)

via : Iso A B → A ≡ B
via i = ua (equiv i)
```

A function out of the universe path into a fixed type is determined on unglued points. To give a path between functions over `ua e`, it suffices to compare the first function with the second one composed with `e`.

```agda
ua→ : {A B : Set ℓ} {C : Set ℓ'} {e : A ≃ B} {f : A → C} {g : B → C}
      → ((a : A) → f a ≡ g (fst e a)) → PathP (λ i → ua e i → C) f g
ua→ {e = e} {f} {g} h i x =
  hcomp′ (λ j → λ { (i = i0) → h x (~ j) ; (i = i1) → g x }) (g (ua-unglue e i x))
```
