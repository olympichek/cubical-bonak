# Boundaries of groupoid paintings

The boundary of a painting consists of its faces, the exchange paths between them and the hexagons between these paths. The first section defines boundaries over any partial frame. The second splits the faces and exchanges of a boundary into those of the first layer and the rest.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Gpd.Boundary (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Bonak.Lib.MoorePath using (isNTypeMoorePathP)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Coherence.Hexagon
open import Bonak.Truncations.νGpd A
```

## Boundaries over a partial frame

A face of a painting is itself a painting over the corresponding restriction of the frame. The exchange paths lie over the frame exchanges, and their hexagons lie over the frame hexagons. These three families describe the boundary at any split into completed and remaining layers.

```agda
private variable
  n : ℕ

Base : (p k : ℕ) → Pre n → Set
Base p k D = GDom (frame p k D)

Paint : (p k : ℕ) (D : Pre n) (E : Fil D) → Base p k D → Set
Paint p k D E d = GDom (painting p k D E d)

Faces : (p k : ℕ) (D : Pre (n +1)) → Base p (k +1) D → Set
Faces p k D d = (q : ℕ) .(h : q ≤ k) → (a : A)
              → Paint p k (D .pre) (D .fil) (restr-frame p k D q h a d)

Swaps : (p k : ℕ) (D : Pre (n +2)) (d : Base p (k +2) D)
      → Faces p (k +1) D d → Set
Swaps p k D d f = ∀ q .(h : q ≤ k) r .(j : r ≤ q) a b →
  PathP (λ i → Paint p k (D .pre .pre) (D .pre .fil) (coh-frame p k D q h r j a b d i))
    (restr-painting p k (D .pre) (D .fil) q h a _ (f r (j ↕ ↑ h) b))
    (restr-painting p k (D .pre) (D .fil) r (j ↕ h) b _ (f (q +1) h a))

HexAt : (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D)
        (f : Faces p (k +2) D d) → Swaps p (k +1) D d f
      → ∀ q .(h : q ≤ k) r .(j : r ≤ q) s .(t : s ≤ r) → A → A → A → Set
HexAt p k D d f e q h r j s t a b c =
    HexagonP (Paint p k (D .pre .pre .pre) (D .pre .pre .fil))
      (restr-painting p k (D .pre .pre) (D .pre .fil) q h a)
      (restr-painting p k (D .pre .pre) (D .pre .fil) r (j ↕ h) b)
      (restr-painting p k (D .pre .pre) (D .pre .fil) s (t ↕ j ↕ h) c)
      (coh2-frame p k D q h r j s t a b c d)
      (e r (j ↕ ↑ h) s t b c)
      (e (q +1) h s (t ↕ ↑ j) a c)
      (e (q +1) h (r +1) j a b)
      (coh-painting p k (D .pre) (D .fil) q h r j a b _ (f s (t ↕ j ↕ ↑ ↑ h) c))
      (coh-painting p k (D .pre) (D .fil) q h s (t ↕ j) a c _ (f (r +1) (j ↕ ↑ h) b))
      (coh-painting p k (D .pre) (D .fil) r (j ↕ h) s t b c _ (f (q +2) h a))

Hexes : (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D)
        (f : Faces p (k +2) D d) → Swaps p (k +1) D d f → Set
Hexes p k D d f e =
  ∀ q .(h : q ≤ k) r .(j : r ≤ q) s .(t : s ≤ r) a b c →
    HexAt p k D d f e q h r j s t a b c

Boundary : (p k : ℕ) (D : Pre n) → Base p k D → Set
Boundary p zero D d = ⊤
Boundary {suc n} p 1 D d = Faces p 0 D d
Boundary {n +2} p 2 D d = Σ (Faces p 1 D d) (Swaps p 0 D d)
Boundary {n +3} p (k +3) D d =
  Σ[ f ∈ Faces p (k +2) D d ] Σ[ e ∈ Swaps p (k +1) D d f ] Hexes p k D d f e
Boundary {zero} p (suc k) D d = ⊤
Boundary {1} p (k +2) D d = ⊤
Boundary {2} p (k +3) D d = ⊤

extract : (p k : ℕ) (D : Pre n) (E : Fil D) (d : Base p k D)
        → Paint p k D E d → Boundary p k D d
extract p zero D E d x = tt
extract {suc n} p 1 D E d x q h a = restr-painting p 0 D E q h a d x
extract {n +2} p 2 D E d x =
  (λ q h a → restr-painting p 1 D E q h a d x) ,
  (λ q h r j a b → coh-painting p 0 D E q h r j a b d x)
extract {n +3} p (k +3) D E d x =
  (λ q h a → restr-painting p (k +2) D E q h a d x) ,
  (λ q h r j a b → coh-painting p (k +1) D E q h r j a b d x) ,
  (λ q h r j s t a b c → coh2-painting p k D E q h r j s t a b c d x)
extract {zero} p (suc k) D E d x = tt
extract {1} p (k +2) D E d x = tt
extract {2} p (k +3) D E d x = tt
```

For fixed faces and exchanges, the remaining hexagons are propositions. The final type of the dependent Moore path is a dependent path in a family of 1-types, hence a set.

```agda
hexProp : (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D)
          (f : Faces p (k +2) D d) (e : Swaps p (k +1) D d f)
        → isProp (Hexes p k D d f e)
hexProp p k D d f e x y i q h r j s t a b c =
  isNTypeMoorePathP 0 _ _ _
    (isGroupoid→isSetPathP _
      (isGroupoidDom (painting p k (D .pre .pre .pre) (D .pre .pre .fil) _)) _ _)
    (x q h r j s t a b c) (y q h r j s t a b c) i
```

## Separating the first layer

The zeroth faces give a layer `l`. Every remaining face starts with a layer of its own. Each entry of that layer comes with an exchange path from a specified painting of `l`. These pairs of entries and paths form dependent singletons.

```agda
module LayerData {n : ℕ} (p k : ℕ) (D : Pre (n +2)) (d : Base p (k +2) D) where
  Head = GDom (layer p (k +1) D d)

  Layers : Set
  Layers = ∀ q .(h : q ≤ k) a →
    GDom (layer p k (D .pre) (restr-frame p (k +1) D (q +1) h a d))

  Tails : Layers → Set
  Tails L = ∀ q .(h : q ≤ k) a →
    Paint (p +1) k (D .pre) (D .fil)
      (restr-frame p (k +1) D (q +1) h a d , L q h a)

  First : Head → Layers → Set
  First l L = ∀ q .(h : q ≤ k) a b →
    PathP (λ i → Paint p k (D .pre .pre) (D .pre .fil) (coh-frame p k D q h 0 tt a b d i))
      (restr-painting p k (D .pre) (D .fil) q h a _ (l b))
      (L q h a b)

  Entries : Head → Set
  Entries l = Σ Layers (First l)

  point : (l : Head) → Entries l
  point l = (λ q h a → restr-layer p k D q h a d l) ,
    λ q h a b → subst-filler (Paint p k (D .pre .pre) (D .pre .fil))
      (coh-frame p k D q h 0 tt a b d)
      (restr-painting p k (D .pre) (D .fil) q h a _ (l b))

  entriesContr : (l : Head) → isContr (Entries l)
  entriesContr l .fst = point l
  entriesContr l .snd (L , e) i =
    (λ q h a b → step q h a b i .fst) , λ q h a b → step q h a b i .snd
    where
    step : ∀ q .(h : q ≤ k) a b →
      Path (Σ _ (PathP
        (λ j → Paint p k (D .pre .pre) (D .pre .fil) (coh-frame p k D q h 0 tt a b d j))
        (restr-painting p k (D .pre) (D .fil) q h a _ (l b))))
        (point l .fst q h a b , point l .snd q h a b) (L q h a b , e q h a b)
    step q h a b =
      isContrSinglP
        (λ j → Paint p k (D .pre .pre) (D .pre .fil) (coh-frame p k D q h 0 tt a b d j))
        (restr-painting p k (D .pre) (D .fil) q h a _ (l b)) .snd
        (L q h a b , e q h a b)

  Parts = Head × (Σ Layers Tails)

  join : Parts → Faces p (k +1) D d
  join (l , L , C) zero _ a = l a
  join (l , L , C) (suc q) h a = L q h a , C q h a

  parts : Faces p (k +1) D d → Parts
  parts f = f 0 tt , (λ q h a → f (q +1) h a .fst) , (λ q h a → f (q +1) h a .snd)

  joinIso : Iso Parts (Faces p (k +1) D d)
  joinIso .Iso.to = join
  joinIso .Iso.back = parts
  joinIso .Iso.left _ = refl
  joinIso .Iso.right f i q h a = same q h a i
    where
    same : ∀ q .(h : q ≤ k +1) a → join (parts f) q h a ≡ f q h a
    same zero h a = refl
    same (suc q) h a = refl
```

The remaining exchanges only involve positive positions. Splitting the faces and exchanges simultaneously lets us retain their endpoints by definition.

```agda
module Positive {n : ℕ} (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D) where
  open LayerData p (k +1) D d

  Rest : (L : Layers) → Tails L → Set
  Rest L C = ∀ q .(h : q ≤ k) r .(j : r ≤ q) a b →
    PathP (λ i → Paint p (k +1) (D .pre .pre) (D .pre .fil)
                  (coh-frame p (k +1) D (q +1) h (r +1) j a b d i))
      (restr-painting p (k +1) (D .pre) (D .fil) (q +1) h a _
        (L r (j ↕ ↑ h) b , C r (j ↕ ↑ h) b))
      (restr-painting p (k +1) (D .pre) (D .fil) (r +1) (j ↕ h) b _
        (L (q +1) h a , C (q +1) h a))

  Pairs = Σ (Faces p (k +2) D d) (Swaps p (k +1) D d)
  Split = Σ[ l ∈ Head ] Σ[ u ∈ Entries l ] Σ[ C ∈ Tails (u .fst) ] Rest (u .fst) C

  split : Pairs → Split
  split (f , e) = f 0 tt ,
    ((λ q h a → f (q +1) h a .fst) , λ q h a b → e q h 0 tt a b) ,
    (λ q h a → f (q +1) h a .snd) , λ q h r j a b → e (q +1) h (r +1) j a b

  joinSwaps : (t : Parts) → First (t .fst) (t .snd .fst)
            → Rest (t .snd .fst) (t .snd .snd) → Swaps p (k +1) D d (join t)
  joinSwaps t e g q h zero j = e q h
  joinSwaps t e g zero h (suc r) ()
  joinSwaps t e g (suc q) h (suc r) j = g q h r j

  swapIso : (t : Parts)
          → Iso (First (t .fst) (t .snd .fst) × Rest (t .snd .fst) (t .snd .snd))
                (Swaps p (k +1) D d (join t))
  swapIso t .Iso.to (e , g) = joinSwaps t e g
  swapIso t .Iso.back e = (λ q h → e q h 0 tt) , λ q h r j → e (q +1) h (r +1) j
  swapIso t .Iso.left _ = refl
  swapIso t .Iso.right e i q h r j = same q h r j i
    where
    same : ∀ q .(h : q ≤ k +1) r .(j : r ≤ q) →
      joinSwaps t (λ q h → e q h 0 tt) (λ q h r j → e (q +1) h (r +1) j) q h r j
      ≡ e q h r j
    same q h zero j = refl
    same zero h (suc r) ()
    same (suc q) h (suc r) j = refl

  assemble : Split ≃ Pairs
  assemble = compEquiv
    (equiv (iso (λ { (l , (L , e) , C , g) → (l , L , C) , e , g })
                (λ { ((l , L , C) , e , g) → l , (L , e) , C , g })
                (λ _ → refl) (λ _ → refl)))
    (compEquiv (Σ-cong-equiv-snd (λ t → equiv (swapIso t)))
      (Σ-cong-equiv-fst {B = Swaps p (k +1) D d} (equiv joinIso)))

  Pairs≃Split : Pairs ≃ Split
  Pairs≃Split = split , precomposesToId→Equiv split (assemble .fst) refl (assemble .snd)
```
