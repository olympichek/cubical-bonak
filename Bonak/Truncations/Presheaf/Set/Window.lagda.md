# One-step extensions of a prefix

A new filler family over a prefix of a ν-set amounts to a set of cells with a boundary map. The first section proves this for boundaries in the sense of the [matching equivalence](/Bonak/Truncations/Presheaf/Set/Matching.lagda.md). The second describes the same boundary through the last two levels of cells, in a form that a face presentation also provides.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Set.Window (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation
  using (isSetΣ; isProp→isSet; isProp→PathP; isPropIsSet; Dom; isSetDom; hunit; hset; hΣ)
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma using (Σ-cong-equiv-snd; totalEquiv; fiberEquiv)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.νSet A
open import Bonak.Truncations.Presheaf.Fibers using (end; reindexFamily)
open import Bonak.Truncations.Presheaf.Set.Presentation A
  using (Presentation; level; face; commute)
open import Bonak.Truncations.Presheaf.Set.Matching A
```

## Classifying a new filler family

Over a set, a family of sets is equivalent to a set equipped with a map to the base. In one direction take the total space, in the other the fibers. Univalence identifies the projections, including their domains.

```agda
Space : Set → Set₁
Space M = Σ[ X ∈ HSet₀ ] (Dom X → M)

setPath : (U V : HSet₀) → Dom U ≡ Dom V → U ≡ V
setPath U V p i = hset (p i) (isProp→PathP (λ j → isPropIsSet {A = p j})
  (isSetDom U) (isSetDom V) i)

spacePath : {M : Set} (X Y : Space M) (e : Dom (X .fst) ≃ Dom (Y .fst))
          → (∀ x → X .snd x ≡ Y .snd (e .fst x)) → X ≡ Y
spacePath X Y e h i =
  setPath (X .fst) (Y .fst) (ua e) i , ua→ {e = e} {f = X .snd} {g = Y .snd} h i

classify : (M : HSet₀) → Iso (Dom M → HSet₀) (Space (Dom M))
classify M .Iso.to F = hΣ M F , fst
classify M .Iso.back (X , b) d = hset (fiber b d)
  (isSetΣ (isSetDom X) λ x → isProp→isSet (isSetDom M (b x) d))
classify M .Iso.left F i d =
  setPath (classify M .Iso.back (hΣ M F , fst) d) (F d)
    (ua (fiberEquiv (λ x → Dom (F x)) d)) i
classify M .Iso.right (X , b) =
  sym (spacePath (X , b) (hΣ M (classify M .Iso.back (X , b)) , fst)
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
       (Σ[ u ∈ Shell p k D d ] Dom (E (end p k) (finish p k D .Iso.to (d , u))))
pack p zero D E d =
  equiv (iso (λ x → tt , x) snd (λ _ → refl) (λ _ → refl))
pack p (suc k) D E d = compEquiv
  (Σ-cong-equiv-snd (λ l → pack (p +1) k D E (d , l)))
  (equiv (iso (λ { (l , u , x) → (l , u) , x }) (λ { ((l , u) , x) → l , u , x })
    (λ _ → refl) (λ _ → refl)))

pack-law : (p k : ℕ) (D : Pre n) (E : Fil D) (d : Base p k D)
           .(h : k ≤ n) (x : Paint p k D E d)
         → matching p k D d h .fst (pack p k D E d .fst x .fst) ≡ extract p k D E d h x
pack-law p zero D E d h x = refl
pack-law {zero} p (suc k) D E d ()
pack-law {suc n} p (suc k) D E d h (l , x) =
  cong (λ z → unroll p k D d h .fst (l , z)) (pack-law (p +1) k D E (d , l) (↑ h) x)
  ∙ unroll-extract p k D E d h (l , x)
```

The [reindexing equivalence](/Bonak/Truncations/Presheaf/Fibers.lagda.md) identifies families on full frames with families on shells. Composing with `classify` and `matching` gives an equivalence with sets of cells equipped with a boundary map. The path `comparison` identifies its forward map with direct face extraction.

```agda
module Classifier (n : ℕ) (D : Pre n) where
  B : ℕ → Set
  B p = Base p 0 D
  Family = B n → HSet₀
  M = painting 0 n D (λ _ _ → hunit) tt
  Target = Space (Boundary 0 n D tt)

  family : Family ≃ (Dom M → HSet₀)
  family = (λ F u → toFil D F (end 0 n) (finish 0 n D .Iso.to (tt , u))) ,
    reindexFamily hunit n B
      (equiv (compose (iso (tt ,_) snd (λ _ → refl) (λ _ → refl)) (finish 0 n D)))

  encode : Family → Target
  encode F = painting 0 n D (toFil D F) tt , extract 0 n D (toFil D F) tt leR-refl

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

## A two-level window

To extend a presentation we need only the last set of cells and, when available, the preceding set and the face maps between them. The new cells map into the set of compatible tuples in this window. At the augmentation there are no faces, and at the next level there are no exchanges.

```agda
Tuple : ℕ → HSet₀ → Set
Tuple n Y = (q : ℕ) → .(q ≤ n) → A → Dom Y

Previous : ℕ → HSet₀ → Set₁
Previous zero Y = Unit*
Previous (suc n) Y = Σ[ Z ∈ HSet₀ ] (Dom Y → Tuple n Z)

Window : ℕ → Set₁
Window zero = Unit*
Window (suc n) = Σ HSet₀ (Previous n)

Law : (n : ℕ) (Y : HSet₀) → Previous n Y → Tuple n Y → Set
Law zero Y w f = ⊤
Law (suc n) Y (Z , g) f = ∀ q .(h : q ≤ n) r .(j : r ≤ q) a b →
  g (f r (j ↕ ↑ h) b) q h a ≡ g (f (q +1) h a) r (j ↕ h) b

Match : (n : ℕ) → Window n → Set
Match zero w = ⊤
Match (suc n) (Y , w) = Σ (Tuple n Y) (Law n Y w)

Entry : (n : ℕ) → Window n → Set₁
Entry n w = Space (Match n w)

shift : (n : ℕ) (w : Window n) → Entry n w → Window (n +1)
shift n w e .fst = e .fst
shift zero w e .snd = tt*
shift (suc n) w e .snd = w .fst , λ x → e .snd x .fst
```

Both presentations and indexed prefixes advance by the same shift. Keeping the shift in the definition of each successor makes the paths of successive windows fit together by definition.

```agda
module Presented (P : Presentation) where
  window : (n : ℕ) → Window n
  entry : (n : ℕ) → Entry n (window n)
  window zero = tt*
  window (suc n) = shift n (window n) (entry n)
  entry n .fst = level P n
  entry zero .snd x = tt
  entry (suc n) .snd x .fst q h a = face P n q h a x
  entry 1 .snd x .snd = tt
  entry (n +2) .snd x .snd q h r j a b = commute P n q h r j a b x

Filler : (n : ℕ) → PreAt n → Set₁
Filler n D = Dom (fullframe (toPre n D)) → HSet₀

view : (n : ℕ) → PreAt n → Window n
extend : (n : ℕ) (D : PreAt n) → Filler n D → Entry n (view n D)
view zero D = tt*
view (suc n) (D , F) = shift n (view n D) (extend n D F)
extend n D F .fst = painting 0 n (toPre n D) (toFil (toPre n D) F) tt
extend zero D F .snd x = tt
extend (suc n) D F .snd x .fst q h a =
  restr-painting 0 n (toPre (n +1) D) (toFil (toPre (n +1) D) F) q h a tt x
extend 1 D F .snd x .snd = tt
extend (n +2) D F .snd x .snd q h r j a b =
  coh-painting 0 n (toPre (n +2) D) (toFil (toPre (n +2) D) F) q h r j a b tt x
```

At the empty partial frame, each dependent exchange is an ordinary path. The three cases expose the unit boundary, a tuple of faces, or a tuple with exchanges. In each case `extend` reduces to the map of the [extension equivalence](#classifying-a-new-filler-family).

```agda
extension : (n : ℕ) (D : PreAt n) → isEquiv (extend n D)
extension zero D = Classifier.extension 0 (toPre 0 D)
extension 1 D = Classifier.extension 1 (toPre 1 D)
extension (n +2) D = Classifier.extension (n +2) (toPre (n +2) D)
```
