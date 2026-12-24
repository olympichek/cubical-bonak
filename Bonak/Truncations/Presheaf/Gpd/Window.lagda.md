# One-step extensions of a groupoid prefix

A new filler family over a prefix of a ν-groupoid amounts to a 1-type of cells with a boundary map. The first section proves this for boundaries in the sense of the [matching equivalence](/Bonak/Truncations/Presheaf/Gpd/Matching.lagda.md). The second defines the levels, face maps and exchanges that such a boundary refers to.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --lossy-unification #-}

module Bonak.Truncations.Presheaf.Gpd.Window (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma using (Σ-cong-equiv-snd; totalEquiv; fiberEquiv)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Coherence.Hexagon using (Hexagon)
open import Bonak.Truncations.νGpd A
open import Bonak.Truncations.Presheaf.Fibers using (end; reindexFamily)
open import Bonak.Truncations.Presheaf.Gpd.Boundary A
open import Bonak.Truncations.Presheaf.Gpd.Matching A
```

## Classifying a new filler family

Over a 1-type, a family of 1-types is equivalent to a 1-type equipped with a map to the base. In one direction take the total space, in the other the fibers. Univalence identifies the projections, including their domains.

```agda
Space : Set → Set₁
Space M = Σ[ X ∈ HGpd₀ ] (GDom X → M)

gPath : (U V : HGpd₀) → GDom U ≡ GDom V → U ≡ V
gPath U V p i = hgpd (p i) (isProp→PathP (λ j → isPropIsGroupoid {A = p j})
  (isGroupoidDom U) (isGroupoidDom V) i)

spacePath : {M : Set} (X Y : Space M) (e : GDom (X .fst) ≃ GDom (Y .fst))
          → (∀ x → X .snd x ≡ Y .snd (e .fst x)) → X ≡ Y
spacePath X Y e h i =
  gPath (X .fst) (Y .fst) (ua e) i , ua→ {e = e} {f = X .snd} {g = Y .snd} h i

classify : (M : HGpd₀) → Iso (GDom M → HGpd₀) (Space (GDom M))
classify M .Iso.to F = gΣ M F , fst
classify M .Iso.back (X , b) d = hgpd (fiber b d)
  (isGroupoidΣ (isGroupoidDom X) λ x → isSet→isGroupoid (isGroupoidDom M (b x) d))
classify M .Iso.left F i d =
  gPath (classify M .Iso.back (gΣ M F , fst) d) (F d)
    (ua (fiberEquiv (λ x → GDom (F x)) d)) i
classify M .Iso.right (X , b) =
  sym (spacePath (X , b) (gΣ M (classify M .Iso.back (X , b)) , fst)
         (totalEquiv b) (λ _ → refl))
```

Each painting splits into a shell and a filler at the final frame. The final index `end p k` counts the layers by moving them from the painting to the partial frame. This keeps both descriptions of the cell over the same prefix at every step.

```agda
private variable
  n : ℕ

finish : (p k : ℕ) (D : Pre n) → Iso (Σ (Base p k D) (Shell p k D)) (Base (end p k) 0 D)
finish p zero D = iso fst (λ d → d , tt) (λ _ → refl) (λ _ → refl)
finish p (suc k) D =
  compose (iso (λ { (d , l , x) → (d , l) , x }) (λ { ((d , l) , x) → d , l , x })
    (λ _ → refl) (λ _ → refl)) (finish (p +1) k D)

pack : (p k : ℕ) (D : Pre n) (E : Fil D) (d : Base p k D)
     → Paint p k D E d ≃
       (Σ[ u ∈ Shell p k D d ] GDom (E (end p k) (finish p k D .Iso.to (d , u))))
pack p zero D E d =
  equiv (iso (λ x → tt , x) snd (λ _ → refl) (λ _ → refl))
pack p (suc k) D E d = compEquiv
  (Σ-cong-equiv-snd (λ l → pack (p +1) k D E (d , l)))
  (equiv (iso (λ { (l , u , x) → (l , u) , x }) (λ { ((l , u) , x) → l , u , x })
    (λ _ → refl) (λ _ → refl)))

pack-law : (p k : ℕ) (D : Pre n) (E : Fil D) (d : Base p k D)
           .(h : k ≤ n) (x : Paint p k D E d)
         → matching p k D d h .fst (pack p k D E d .fst x .fst) ≡ extract p k D E d x
pack-law p zero D E d h x = refl
pack-law {zero} p (suc k) D E d ()
pack-law {suc n} p (suc k) D E d h (l , x) =
  cong (λ z → unroll p k D d h .fst (l , z)) (pack-law (p +1) k D E (d , l) (↑ h) x)
  ∙ unroll-extract p k D E d h (l , x)
```

The [reindexing equivalence](/Bonak/Truncations/Presheaf/Fibers.lagda.md) identifies families on full frames with families on shells. Composing with `classify` and `matching` gives an equivalence with 1-types of cells equipped with a boundary map. The path `comparison` identifies its forward map with direct face extraction.

```agda
module Classifier (n : ℕ) (D : Pre n) where
  B : ℕ → Set
  B p = Base p 0 D
  Family = B n → HGpd₀
  M = painting 0 n D (λ _ _ → gunit) tt
  Target = Space (Boundary 0 n D tt)

  family : Family ≃ (GDom M → HGpd₀)
  family = (λ F u → toFil D F (end 0 n) (finish 0 n D .Iso.to (tt , u))) ,
    reindexFamily gunit n B
      (equiv (compose (iso (tt ,_) snd (λ _ → refl) (λ _ → refl)) (finish 0 n D)))

  encode : Family → Target
  encode F = painting 0 n D (toFil D F) tt , extract 0 n D (toFil D F) tt

  viaShell : Family ≃ Target
  viaShell = compEquiv family
    (compEquiv (equiv (classify M))
      (Σ-cong-equiv-snd (λ X → equivΠCod λ _ → matching 0 n D tt leR-refl)))

  encode≡viaShell : encode ≡ viaShell .fst
  encode≡viaShell i F = spacePath (encode F) (viaShell .fst F) (pack 0 n D (toFil D F) tt)
    (λ x → sym (pack-law 0 n D (toFil D F) tt leR-refl x)) i

  extension : isEquiv encode
  extension = subst isEquiv (sym encode≡viaShell) (viaShell .snd)
```

## The data needed for one extension

A new level of a presentation refers to the previous level in its faces, to two levels in its exchanges, and to three levels in its hexagons. A window stores just those levels, the face maps between them and the exchanges between the composites. Near dimension zero we omit the unavailable data.

```agda
Tuple : ℕ → HGpd₀ → Set
Tuple n X = (q : ℕ) → .(q ≤ n) → A → GDom X

Maps : ℕ → HGpd₀ → HGpd₀ → Set
Maps n X Y = GDom X → Tuple n Y

Cross : (n : ℕ) {Y Z : HGpd₀} → Maps n Y Z → Tuple (n +1) Y → Set
Cross n g f = ∀ q .(h : q ≤ n) r .(j : r ≤ q) a b →
  g (f r (j ↕ ↑ h) b) q h a ≡ g (f (q +1) h a) r (j ↕ h) b

Earlier : (n : ℕ) (X Y : HGpd₀) → Maps n X Y → Set₁
Earlier zero X Y f = Unit*
Earlier (suc n) X Y f =
  Σ[ Z ∈ HGpd₀ ] Σ[ g ∈ Maps n Y Z ] ((x : GDom X) → Cross n {Y} {Z} g (f x))

Previous : ℕ → HGpd₀ → Set₁
Previous zero X = Unit*
Previous (suc n) X = Σ[ Y ∈ HGpd₀ ] Σ[ f ∈ Maps n X Y ] Earlier n X Y f

Window : ℕ → Set₁
Window zero = Unit*
Window (suc n) = Σ HGpd₀ (Previous n)

Third : (n : ℕ) (X Y : HGpd₀) (f : Maps n X Y) → Earlier n X Y f
      → (u : Tuple (n +1) X) → Cross n {X} {Y} f u → Set
Third zero X Y f w u e = ⊤
Third (suc n) X Y f (Z , g , α) u e =
  ∀ q .(h : q ≤ n) r .(j : r ≤ q) s .(t : s ≤ r) a b c →
    Hexagon (λ y → g y q h a) (λ y → g y r (j ↕ h) b) (λ y → g y s (t ↕ j ↕ h) c)
      (e r (j ↕ ↑ h) s t b c)
      (e (q +1) h s (t ↕ ↑ j) a c)
      (e (q +1) h (r +1) j a b)
      (α (u s (t ↕ j ↕ ↑ ↑ h) c) q h r j a b)
      (α (u (r +1) (j ↕ ↑ h) b) q h s (t ↕ j) a c)
      (α (u (q +2) h a) r (j ↕ h) s t b c)

Second : (n : ℕ) (X : HGpd₀) → Previous n X → Tuple n X → Set
Second zero X w u = ⊤
Second (suc n) X (Y , f , w) u = Σ (Cross n {X} {Y} f u) (Third n X Y f w u)

Match : (n : ℕ) → Window n → Set
Match zero w = ⊤
Match (suc n) (X , w) = Σ (Tuple n X) (Second n X w)

Entry : (n : ℕ) → Window n → Set₁
Entry n w = Space (Match n w)
```

An entry is the new level and its map to the matching object. Shifting the window keeps the newest faces and exchanges. The three components of the shift reduce after exposing one, two or three successors respectively.

```agda
shift₂ : (n : ℕ) (X Y : HGpd₀) (w : Previous n Y)
         (u : GDom X → Match (n +1) (Y , w))
       → Earlier n X Y (λ x → u x .fst)
shift₂ zero X Y w u = tt*
shift₂ (suc n) X Y (Z , g , w) u = Z , g , (λ x → u x .snd .fst)

shift₁ : (n : ℕ) (w : Window n) (X : HGpd₀) → (GDom X → Match n w) → Previous n X
shift₁ zero w X u = tt*
shift₁ (suc n) (Y , w) X u = Y , (λ x → u x .fst) , shift₂ n X Y w u

shift : (n : ℕ) (w : Window n) → Entry n w → Window (n +1)
shift n w (X , u) = X , shift₁ n w X u
```
