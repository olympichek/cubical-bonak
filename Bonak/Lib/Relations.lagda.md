# Relations that present equivalences

A relation presents an equivalence when fixing either argument leaves a contractible type of partners equipped with a witness. Its centre determines a map in each direction. When one of two related sections is rigid, meaning that all its loops are trivial, the witnesses relating them are unique.

```agda
module Bonak.Lib.Relations where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→isSet)
import Bonak.Lib.Equiv as Eq
open Eq using (J; Path; isContr; isContr→isProp; isContrSinglP; isContrΣ; _≃_; iso)

private variable
  ℓ ℓ' : Level
  A B : Set
  R : A → B → Set

Both : (A → B → Set) → Set
Both {A} {B} R =
  ((x : A) → isContr (Σ B (R x))) × ((y : B) → isContr (Σ A (λ x → R x y)))

back : {A B : Set} {R : A → B → Set} → Both R → B → A
back t y = t .snd y .fst .fst

align : (t : Both R) → ∀ {x y} → R x y → x ≡ back t y
align t {x} {y} r i = t .snd y .snd (x , r) (~ i) .fst

equiv : {A B : Set} {R : A → B → Set} → Both R → B ≃ A
equiv {R = R} t = Eq.equiv (iso (back {R = R} t) (λ x → t .fst x .fst .fst)
  (λ y i → t .fst (t .snd y .fst .fst) .snd (y , t .snd y .fst .snd) i .fst)
  (λ x i → t .snd (t .fst x .fst .fst) .snd (x , t .fst x .fst .snd) i .fst))
```

## Dependent pairs

Each base witness determines a relation on the two fibres. Contractibility for the total relation follows by grouping the base witness with its partner first.

```agda
total : {A B : Set} {R : A → B → Set} {X : A → Set} {Y : B → Set}
  (S : ∀ {x y} → R x y → X x → Y y → Set) →
  Σ A X → Σ B Y → Set
total {R = R} S (x , u) (y , v) = Σ[ a ∈ R x y ] S a u v

swap : {A : Set} {B C : A → Set} {D : (x : A) → B x → C x → Set} →
  isContr (Σ[ u ∈ Σ A B ] Σ[ v ∈ C (u .fst) ] D (u .fst) (u .snd) v) →
  isContr (Σ[ v ∈ Σ A C ] Σ[ u ∈ B (v .fst) ] D (v .fst) u (v .snd))
swap (((x , u) , v , t) , h) = ((x , v) , u , t) ,
  λ { ((a , b) , c , d) i → let (w , y) , z , r = h ((a , c) , b , d) i
                              in (w , z) , y , r }

combine : {A B : Set} {R : A → B → Set} {X : A → Set} {Y : B → Set}
  (S : ∀ {x y} → R x y → X x → Y y → Set) →
  Both R → (∀ {x y} (a : R x y) → Both (S a)) → Both (total {R = R} {X = X} {Y = Y} S)
combine {A = A} {B = B} {R = R} {X = X} {Y = Y} S t s = l , r
  where
  l : (z : Σ A X) → isContr (Σ (Σ B Y) (total {R = R} {X = X} {Y = Y} S z))
  l (x , u) = swap {B = R x} {C = Y} {D = λ y a v → S a u v} h
    where
    h = isContrΣ {B = λ w → Σ (Y (fst w)) (S (snd w) u)} (t .fst x)
      (λ w → s (snd w) .fst u)
  r : (z : Σ B Y) → isContr (Σ (Σ A X) (λ w → total {R = R} {X = X} {Y = Y} S w z))
  r (y , v) = swap {B = λ x → R x y} {C = X} {D = λ x a u → S a u v} h
    where
    h = isContrΣ {B = λ w → Σ (X (fst w)) (λ u → S (snd w) u v)} (t .snd y)
      (λ w → s (snd w) .snd v)
```

## Dependent paths

A dependent path relates the two endpoints of a family.

```agda
pathBoth : (P : I → Set) → Both (PathP P)
pathBoth P = isContrSinglP P , λ y →
  let h = isContrSinglP (λ i → P (~ i)) y in
  (h .fst .fst , λ i → h .fst .snd (~ i)) ,
  λ { (x , p) j → let w = h .snd (x , λ i → p (~ i)) j in w .fst , λ i → w .snd (~ i) }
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

## Uniqueness for rigid sections

If one section is rigid then the relation witnesses between it and a fixed partner form a proposition. This also applies after adjoining a contractible family of extra inputs.

Fixing the right section gives a contractible total space. Rigidity of the left section then makes the witness unique.

```agda
unique : ∀ {Γ : Set₁} {X Y : Γ → Set}
  (R : (γ : Γ) → X γ → Y γ → Set) (h : ∀ γ → Both (R γ))
  (x : ∀ γ → X γ) (r : Rigid x) →
  (y : ∀ γ → Y γ) (a b : (γ : Γ) → R γ (x γ) (y γ)) → a ≡ b
unique {Γ} {X} R h x r y a b = fibrePath {Y = λ u → ∀ γ → R γ (u γ) (y γ)} r
  (λ i → (λ γ → m γ i .fst) , λ γ → m γ i .snd)
  where
  m : (γ : Γ) → _≡_ {A = Σ (X γ) (λ t → R γ t (y γ))} (x γ , a γ) (x γ , b γ)
  m γ = isContr→isProp (h γ .snd (y γ)) _ _

extendRigid : {Γ : Set₁} {X : Γ → Set} {Y : Γ → Set} (s : (γ : Γ) → X γ)
  (c : ∀ γ → isContr (Y γ)) → Rigid s →
  Rigid {A = (γ : Γ) → Y γ → X γ} (λ γ _ → s γ)
extendRigid {Γ} {X} {Y} s c h p i j γ y = (q ∙ r) i j γ y
  where
  q : p ≡ (λ k δ _ → p k δ (c δ .fst))
  q a b δ z = p b δ (c δ .snd z (~ a))
  r : _≡_ {A = Path ((δ : Γ) → Y δ → X δ) (λ δ _ → s δ)
    (λ δ _ → s δ)} (λ k δ _ → p k δ (c δ .fst)) refl
  r a b δ z = h (λ k u → p k u (c u .fst)) a b δ
```

Both routes give relations over the same composite. The comparison is made over the entire input section before it is evaluated at a point.

```agda
module _ {Γ : Set₁} {X Y : Γ → Set} (E : Γ → Set)
         (c : ∀ γ → isContr (E γ))
         (R : (γ : Γ) → X γ → Y γ → Set) (h : ∀ γ → Both (R γ))
         (x : ∀ γ → X γ) (r : Rigid x)
         (y : (γ : Γ) → E γ → Y γ) where
  alignAll : (a b : (γ : Γ) (e : E γ) → R γ (x γ) (y γ e)) → a ≡ b
  alignAll a b i γ e =
    unique {Γ = Σ Γ E} {X = λ w → X (fst w)} {Y = λ w → Y (fst w)}
      (λ w → R (fst w)) (λ w → h (fst w)) (λ w → x (fst w))
      (λ p j k w → extendRigid x c r (λ m δ u → p m (δ , u)) j k (fst w) (snd w))
      (λ w → y (fst w) (snd w)) (λ w → a (fst w) (snd w)) (λ w → b (fst w) (snd w))
      i (γ , e)

  compareOver : (x' : ∀ γ → X γ) (y' : (γ : Γ) → E γ → Y γ)
       (p : ∀ γ → x γ ≡ x' γ) (q : ∀ γ e → y γ e ≡ y' γ e)
       (a : (γ : Γ) (e : E γ) → R γ (x γ) (y γ e))
       (b : (γ : Γ) (e : E γ) → R γ (x' γ) (y' γ e))
       (γ : Γ) (e : E γ) → PathP (λ i → R γ (p γ i) (q γ e i)) (a γ e) (b γ e)
  compareOver x' y' p q a b γ e i =
    toPathP {P = λ j → Z (~ j)} {x = b} {y = a}
      (alignAll (transport (λ j → Z (~ j)) b) a) (~ i) γ e
    where
    Z : I → Set₁
    Z i = (δ : Γ) (u : E δ) → R δ (p δ i) (q δ u i)
```
