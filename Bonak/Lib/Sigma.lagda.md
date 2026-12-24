# Equivalences of dependent sums

An equivalence of dependent sums can be assembled from an equivalence of the bases or from a family of equivalences of the fibers. A contractible base or contractible fibers can be removed. The forward maps of these equivalences act componentwise by definition.

```agda
module Bonak.Lib.Sigma where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isProp→PathP; isProp→isSet)
open import Bonak.Lib.Equiv

private variable
  ℓ ℓ' ℓ'' : Level
  A : Set ℓ
```

## Paths over a family of propositions

```agda
Σ≡Prop : {B : A → Set ℓ'} → ((x : A) → isProp (B x)) → {u v : Σ A B}
         → fst u ≡ fst v → u ≡ v
Σ≡Prop h {u} {v} p i = p i , isProp→PathP (λ j → h (p j)) (snd u) (snd v) i
```

## Changing the fibers or the base

To invert the map induced by an equivalence `e` of the bases, we take the centre of the fiber of `e` at the given point and transport the second component back along its path. The contraction of that fiber gives the first inverse law.

```agda
Σ-cong-equiv-snd : {B : A → Set ℓ'} {C : A → Set ℓ''}
                   → ((a : A) → B a ≃ C a) → Σ A B ≃ Σ A C
Σ-cong-equiv-snd e = equiv (iso
  (λ u → fst u , fst (e (fst u)) (snd u))
  (λ v → fst v , invEq (e (fst v)) (snd v))
  (λ u i → fst u , retEq (e (fst u)) (snd u) i)
  (λ v i → fst v , secEq (e (fst v)) (snd v) i))

Σ-cong-equiv-fst : {A' : Set ℓ'} {B : A' → Set ℓ''} (e : A ≃ A')
                   → Σ A (λ a → B (fst e a)) ≃ Σ A' B
Σ-cong-equiv-fst {A = A} {B = B} e = equiv (iso (λ u → fst e (fst u) , snd u) inv law sec)
  where
  ctr = equiv-proof (snd e)

  reindex : ∀ b → B b → fiber (fst e) b → Σ A (λ a → B (fst e a))
  reindex b v (a , p) = a , subst B (sym p) v

  inv : Σ _ B → Σ A (λ a → B (fst e a))
  inv (b , v) = reindex b v (fst (ctr b))

  law : ∀ u → inv (fst e (fst u) , snd u) ≡ u
  law (a , v) = cong (reindex (fst e a) v) (snd (ctr (fst e a)) (a , refl))
                ∙ cong (λ z → a , z) (transportRefl v)

  sec : ∀ u → (fst e (fst (inv u)) , snd (inv u)) ≡ u
  sec (b , v) i = let p = snd (fst (ctr b)) in
    p i , subst-filler B (sym p) v (~ i)
```

To compare two sums over different bases, compare the fibers over each point of the first base and then reindex along the isomorphism of the bases.

```agda
Σ-iso : {A B : Set ℓ} {F : A → Set ℓ'} {G : B → Set ℓ'} (e : Iso A B)
        → (∀ a → Iso (F a) (G (to e a))) → Iso (Σ A F) (Σ B G)
Σ-iso {G = G} e m = compose (iso
  (λ u → fst u , to (m (fst u)) (snd u))
  (λ v → fst v , back (m (fst v)) (snd v))
  (λ u i → fst u , left (m (fst u)) (snd u) i)
  (λ v i → fst v , right (m (fst v)) (snd v) i))
  (asIso (Σ-cong-equiv-fst {B = G} (equiv e)))
```

## Contractible components

Over a contractible base, the total space is equivalent to the fiber at the centre. The inverse pairs an element of that fiber with the centre. A contractible type is a set, so the path from the centre to itself is reflexivity, which gives the second inverse law.

```agda
Σ-contractFst : {B : A → Set ℓ'} (c : isContr A) → Σ A B ≃ B (fst c)
Σ-contractFst {B = B} c = equiv (iso
  (λ u → subst B (sym (snd c (fst u))) (snd u))
  (λ b → fst c , b)
  (λ u i → snd c (fst u) i , transp (λ j → B (snd c (fst u) (i ∨ ~ j))) i (snd u))
  (λ b → cong (λ p → subst B p b)
           (isProp→isSet (isContr→isProp c) _ _ (sym (snd c (fst c))) refl)
         ∙ transportRefl b))

Σ-contractSnd : {B : A → Set ℓ'} → ((a : A) → isContr (B a)) → Σ A B ≃ A
Σ-contractSnd c = equiv (iso fst (λ a → a , fst (c a))
  (λ u i → fst u , snd (c (fst u)) (snd u) i) (λ _ → refl))
```

## Fibers of a projection

The fiber of the first projection at a point is the corresponding fiber of the family. Conversely, the domain of any map is the total space of its fibers.

```agda
fiberEquiv : (B : A → Set ℓ') (x : A) → fiber (fst {B = B}) x ≃ B x
fiberEquiv B x = equiv (iso
  (λ { ((y , u) , p) → subst B p u })
  (λ u → (x , u) , refl)
  (λ { ((y , u) , p) i → (p (~ i) , subst-filler B p u (~ i)) , λ j → p (~ i ∨ j) })
  transportRefl)

totalEquiv : {E : Set ℓ} {B : Set ℓ'} (p : E → B) → E ≃ Σ B (fiber p)
totalEquiv p = equiv (iso (λ x → p x , x , refl) (λ u → fst (snd u)) (λ _ → refl)
  (λ { (b , x , q) i → q i , x , λ j → q (i ∧ j) }))
```
