# Equivalences and univalence

An isomorphism specifies maps and both inverse laws. To obtain an equivalence we contract the fibres of the forward map. The universe path associated to an equivalence uses Agda’s primitive Glue type.

```agda
module Bonak.Lib.Equiv where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prelude public using () renaming (pathInduction to J)
open import Bonak.Lib.Truncation using (isProp; isProp→PathP; isProp→isSet)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; prim^unglue)
open import Agda.Builtin.Cubical.Equiv public
  using (_≃_; isEquiv; equiv-proof)
import Agda.Builtin.Cubical.Equiv as Builtin
import Agda.Builtin.Cubical.HCompU as HU
open HU.Helpers public using (fiber; isContr)

private variable
  ℓ ℓ' : Level
  A B X Y Z : Set ℓ

Path : (A : Set ℓ) → A → A → Set ℓ
Path _ = _≡_

isContr→isProp : isContr A → isProp A
isContr→isProp (c , h) x y = sym (h x) ∙ h y

isContrΣ : {B : A → Set ℓ'} → isContr A → (∀ x → isContr (B x)) → isContr (Σ A B)
isContrΣ {B = B} (x , h) c = (x , fst (c x)) ,
  λ { (y , v) i → h y i , isProp→PathP (λ j → isContr→isProp (c (h y j)))
                              (fst (c x)) v i }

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

asIso : {A B : Set ℓ} → A ≃ B → Iso A B
asIso e = iso (fst e) (invEq e) (retEq e) (secEq e)

compEquiv : {A B C : Set ℓ} → A ≃ B → B ≃ C → A ≃ C
compEquiv e f = equiv (compose (asIso e) (asIso f))

pathToEquiv : A ≡ B → A ≃ B
pathToEquiv p = Builtin.pathToEquiv (λ i → p i)
```

## Transport along univalence

The unglue map starts at the given function and ends at the identity. Gluing a point gives a dependent path over the universe path. Transport along that path agrees with evaluation of the function.

```agda
private
  idProof : isEquiv (λ (a : A) → a)
  equiv-proof idProof b = (b , refl) ,
    λ { (x , p) j → p (~ j) , λ k → p (~ j ∨ k) }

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

## Rigidity at a point

A point is rigid when every loop at that point is reflexivity. It follows by path induction that paths from that point to any given endpoint form a proposition. The ambient type can have nontrivial loops at other points.

```agda
Rigid : ∀ {ℓ} {A : Set ℓ} → A → Set ℓ
Rigid x = (p : x ≡ x) → p ≡ refl

pathProp : ∀ {ℓ} {A : Set ℓ} {x y : A} → Rigid x → isProp (x ≡ y)
pathProp {x = x} h p = J (λ y p → (q : x ≡ y) → p ≡ q) (λ q → sym (h q)) p
```

### Rigidity of dependent pairs

Rigidity of the base point lets us replace the first component of a loop by reflexivity. This leaves an ordinary loop in a fibre. Conversely, when the base point and the pair are rigid, so is the point in the fibre.

```agda
rigidΣ : ∀ {ℓ ℓ'} {X : Set ℓ} {Y : X → Set ℓ'} {x : X} {y : Y x} →
         Rigid x → Rigid y → Rigid {A = Σ X Y} (x , y)
rigidΣ {Y = Y} {x} {y} h g p = close _ (λ i → p i .snd) (h (cong fst p))
  where
  close : (q : x ≡ x) (w : PathP (λ i → Y (q i)) y y) → q ≡ refl →
          Path (Path (Σ _ Y) (x , y) (x , y)) (λ i → q i , w i) refl
  close q w r = J (λ u _ → (z : PathP (λ i → Y (u i)) y y) →
                    Path (Path (Σ _ Y) (x , y) (x , y)) (λ i → u i , z i) refl)
                  (λ z i j → x , g z i j) (sym r) w

module _ {X : Set ℓ} {Y : X → Set ℓ'} {x : X} {y : Y x} (h : Rigid x) where
  fibrePath : {y' : Y x} → Path (Σ X Y) (x , y) (x , y') → y ≡ y'
  fibrePath {y'} p = subst (λ q → PathP (λ i → Y (q i)) y y') (h (cong fst p)) (cong snd p)

  fibreRigid : Rigid {A = Σ X Y} (x , y) → Rigid y
  fibreRigid H p = sym (β p) ∙ cong fibrePath (H (λ i → x , p i)) ∙ β refl
    where
    β : (q : y ≡ y) → fibrePath (λ i → x , q i) ≡ q
    β q = cong (λ r → subst (λ t → PathP (λ i → Y (t i)) y y) r q)
          (isProp→isSet (pathProp h) refl refl (h refl) refl) ∙ transportRefl q
```
