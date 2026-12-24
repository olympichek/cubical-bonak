# Rigid points

A point is rigid when every loop at that point is reflexivity. It follows by path induction that paths from that point to any given endpoint form a proposition. The ambient type can have nontrivial loops at other points.

```agda
module Bonak.Lib.Rigidity where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→isSet)
open import Bonak.Lib.Equiv using (J; Path)

private variable
  ℓ ℓ' : Level

Rigid : ∀ {ℓ} {A : Set ℓ} → A → Set ℓ
Rigid x = (p : x ≡ x) → p ≡ refl

pathProp : ∀ {ℓ} {A : Set ℓ} {x y : A} → Rigid x → isProp (x ≡ y)
pathProp {x = x} h p = J (λ y p → (q : x ≡ y) → p ≡ q) (λ q → sym (h q)) p
```

## Rigidity of dependent pairs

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
