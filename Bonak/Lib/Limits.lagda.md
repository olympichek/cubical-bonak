# Inverse sequences

A limit consists of a sequence of points and an inductive identity at every bond. The inverse laws for maps of limits are cubical paths.

```agda
module Bonak.Lib.Limits where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Identity using (ap; line)
  renaming (_≡_ to _≡ᵉ_; refl to same; sym to rev; _∙_ to _∙ᵉ_; subst to cast)
open import Bonak.Lib.Equiv public
  using (Iso; iso; to; back; left; right; equiv; compose; inverseIso)
open import Bonak.Lib.Equiv using (ua-gluePt; pathToEquiv; asIso)
open import Bonak.Lib.Sigma using (Σ-cong-equiv-fst)

Limit : (B : ℕ → Set₁) → (∀ n → B (suc n) → B n) → Set₁
Limit B r = Σ ((n : ℕ) → B n) λ u → (n : ℕ) → r n (u (suc n)) ≡ᵉ u n
```

## Fixing a contractible choice

Contractibility normalizes the path chosen at the centre, so the first inverse law holds even when this path does not compute to reflexivity.

```agda
contractΣ : {A : Set₁} {B : A → Set₁} (c : A) (h : ∀ x → c ≡ᵉ x) →
            Iso (B c) (Σ A B)
contractΣ {A = A} {B = B} c h = iso (λ b → c , b)
  (λ x → cast B (rev (h (fst x))) (snd x))
  (λ v → line (left' v)) (λ x → line (right' (h (fst x)) (snd x)))
  where
  right' : {x : A} (p : c ≡ᵉ x) (v : B x) → (c , cast B (rev p) v) ≡ᵉ (x , v)
  right' same v = same

  unit : {x y : A} (p : x ≡ᵉ y) → p ∙ᵉ same ≡ᵉ p
  unit same = same

  cone : {x y : A} (p : x ≡ᵉ y) → h x ∙ᵉ p ≡ᵉ h y
  cone {x} same = unit (h x)

  norm : h c ≡ᵉ same
  norm = rev (cone (rev (h c))) ∙ᵉ inverse (h c)
    where
    inverse : {x y : A} (p : x ≡ᵉ y) → p ∙ᵉ rev p ≡ᵉ same
    inverse same = same

  left' : (v : B c) → cast B (rev (h c)) v ≡ᵉ v
  left' v = ap (λ p → cast B (rev p) v) norm
```

## Shifting the sequence

A compatible sequence can be recovered from its tail. The first bond supplies the path for the missing entry.

```agda
module Shift (B : ℕ → Set₁) (r : ∀ n → B (suc n) → B n) where
  L = Limit B r
  T = Limit (λ n → B (suc n)) (λ n → r (suc n))

  drop : L → T
  drop (x , p) = (λ n → x (suc n)) , λ n → p (suc n)
  add : T → L
  fst (add (x , p)) zero = r 0 (x 0)
  fst (add (x , p)) (suc n) = x n
  snd (add (x , p)) zero = same
  snd (add (x , p)) (suc n) = p n

  first : {x y : B 0} (p : x ≡ᵉ y) → PathP (λ i → x ≡ᵉ line p i) same p
  first same = refl
  law : ∀ x → add (drop x) ≡ x
  fst (law (x , p) i) zero = line (p 0) i
  fst (law (x , p) i) (suc n) = x (suc n)
  snd (law (x , p) i) zero = first (p 0) i
  snd (law (x , p) i) (suc n) = p (suc n)
  shift : Iso T L
  shift = iso add drop (λ _ → refl) law
```

## Comparing dependent pairs

To compare dependent pairs, compare the fibres over each point of the first base and then [reindex along the isomorphism of the bases](/Bonak/Lib/Sigma.lagda.md#changing-the-fibers-or-the-base).

```agda
total : {A B : Set₁} {F : A → Set₁} {G : B → Set₁} (e : Iso A B) →
        (∀ a → Iso (F a) (G (to e a))) → Iso (Σ A F) (Σ B G)
total {G = G} e m = compose (iso
  (λ x → fst x , to (m (fst x)) (snd x))
  (λ y → fst y , back (m (fst y)) (snd y))
  (λ x i → fst x , left (m (fst x)) (snd x) i)
  (λ y i → fst y , right (m (fst y)) (snd y) i))
  (asIso (Σ-cong-equiv-fst {B = G} (equiv e)))
```

## A map of inverse sequences

An isomorphism at each stage induces an isomorphism on sequences of points. Over that map, vary the carrier of each bond along univalence, moving both endpoints with it. The comparison square identifies the remaining endpoint.

```agda
private
  pointwise : ∀ {A B : ℕ → Set₁} → (∀ n → Iso (A n) (B n)) →
    Iso ((n : ℕ) → A n) ((n : ℕ) → B n)
  pointwise e = iso (λ x n → to (e n) (x n)) (λ y n → back (e n) (y n))
    (λ x i n → left (e n) (x n) i) (λ y i n → right (e n) (y n) i)

  bonds : ∀ {X Y : Set₁} (e : Iso X Y) (x y : X) {z : Y} →
    z ≡ to e x → (x ≡ᵉ y) ≡ (z ≡ᵉ to e y)
  bonds e x y p =
    (λ i → ua-gluePt (equiv e) i x ≡ᵉ ua-gluePt (equiv e) i y) ∙
    (λ i → p (~ i) ≡ᵉ to e y)

map : ∀ {A B : ℕ → Set₁} (r : ∀ n → A (suc n) → A n)
      (s : ∀ n → B (suc n) → B n) (e : ∀ n → Iso (A n) (B n))
      (sq : ∀ n x → s n (to (e (suc n)) x) ≡ to (e n) (r n x)) →
      Iso (Limit A r) (Limit B s)
map {A} {B} r s e sq =
  total {F = λ x → ∀ n → r n (x (suc n)) ≡ᵉ x n}
        {G = λ y → ∀ n → s n (y (suc n)) ≡ᵉ y n}
    (pointwise {A} {B} e)
    (λ x → asIso (pathToEquiv (λ i → (n : ℕ) →
      bonds (e n) (r n (x (suc n))) (x n) (sq n (x (suc n))) i)))
```
