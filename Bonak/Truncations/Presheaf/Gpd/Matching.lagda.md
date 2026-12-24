# Matching for groupoid paintings

A shell over a partial frame is equivalent to a boundary over that frame. The proof restores one layer at a time. The first two sections show that the hexagons through position zero determine the exchanges of the first layer, and that the remaining data is a boundary over the extended frame. The last section assembles the equivalence.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Gpd.Matching (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation
  using (isProp; isSet; GDom; gunit; isGroupoidDom; isGroupoid→isSetPathP; isProp→PathP)
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma
  using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; Σ-contractFst; Σ-contractSnd)
open import Bonak.Lib.MoorePath using (MoorePathP; _▹_; last)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Coherence.Hexagon
open import Bonak.Truncations.νGpd A
open import Bonak.Truncations.Presheaf.Fibers using (only)
open import Bonak.Truncations.Presheaf.Gpd.Boundary A
```

## Exchanges in the first layer

Consider a hexagon involving face zero. Its right edge is the exchange in the first layer, evaluated at one label. Starting from the left edge, the two squares of the hexagon determine this right edge uniquely. We apply that observation pointwise after the layer entries have been fixed.

```agda
private
  endpoint : {X Y Z : Set} (P : X ≡ Y) (Q : Y ≡ Z) (x : X) {z z′ : Z}
           → MoorePathP (P ▹ last Q) x z → MoorePathP (P ▹ last Q) x z′ → z ≡ z′
  endpoint P Q x (m , a , b) (m′ , a′ , b′) =
    sym (fromPathP b) ∙ cong (transport Q) mid ∙ fromPathP b′
    where
    mid : m ≡ m′
    mid = sym (fromPathP a) ∙ fromPathP a′

module Exchange {n : ℕ} (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D) where
  open LayerData p (k +1) D d
  open Positive p k D d

  Law : Pairs → Set
  Law (f , e) = Hexes p k D d f e

  module At (l : Head) (C : Tails (point l .fst)) where
    L = point l .fst
    Edges = Rest L C

    Paths : Set
    Paths = ∀ q .(h : q ≤ k) r .(j : r ≤ q) a b →
      PathP (λ i → GDom (layer p k (D .pre .pre)
        (coh-frame p (k +1) D (q +1) h (r +1) j a b d i)))
        (restr-layer p k (D .pre) q h a _ (L r (j ↕ ↑ h) b))
        (restr-layer p k (D .pre) r (j ↕ h) b _ (L (q +1) h a))

    isSetPaths : isSet Paths
    isSetPaths x y α β i t q h r j a b =
      isGroupoid→isSetPathP (λ u → GDom (layer p k (D .pre .pre)
        (coh-frame p (k +1) D (q +1) h (r +1) j a b d u)))
        (isGroupoidDom (layer p k (D .pre .pre) _)) _ _
        (x q h r j a b) (y q h r j a b)
        (λ v → α v q h r j a b) (λ v → β v q h r j a b) i t

    center : Paths
    center q h r j a b = coh-layer p k D q h r j a b d l

    project : Edges → Paths
    project g q h r j a b i = g q h r j a b i .fst

    fits : Edges → Set
    fits g = Law (assemble .fst (l , point l , C , g))

    forced : (g : Edges) → fits g → center ≡ project g
    forced g H i q h r j a b t c =
      endpoint _ _ _
        (cohLayerP-filler
           {P = Paint p k (D .pre .pre .pre) (D .pre .pre .fil)}
           {S = restr-frame p k (D .pre .pre) 0 tt c}
           {F = restr-painting p k (D .pre .pre) (D .pre .fil) q h a}
           {G = restr-painting p k (D .pre .pre) (D .pre .fil) r (j ↕ h) b}
           (coh-painting p k (D .pre) (D .fil) q h r j a b _ (l c))
           (coh2-frame p k D q h r j 0 tt a b c d))
        (H q h r j 0 tt a b c) i t
```

The first projection is fixed by the hexagons. Applying [`only`](/Bonak/Truncations/Presheaf/Fibers.lagda.md) to this projection leaves just the lifts over the canonical layer exchange.

```agda
module Aligned {n : ℕ} (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D) where
  open LayerData p (k +1) D d
  open Positive p k D d
  open Exchange p k D d

  module AtHead (l : Head) (C : Tails (point l .fst)) where
    open At l C

    Lifts : Paths → Set
    Lifts β = ∀ q .(h : q ≤ k) r .(j : r ≤ q) a b →
      PathP (λ i → Paint (p +1) k (D .pre .pre) (D .pre .fil)
        (coh-frame p (k +1) D (q +1) h (r +1) j a b d i , β q h r j a b i))
        (restr-painting (p +1) k (D .pre) (D .fil) q h a _ (C r (j ↕ ↑ h) b))
        (restr-painting (p +1) k (D .pre) (D .fil) r (j ↕ h) b _ (C (q +1) h a))

    pair : (β : Paths) → Lifts β → Edges
    pair β γ q h r j a b i = β q h r j a b i , γ q h r j a b i

    pairIso : Iso (Σ Paths Lifts) Edges
    pairIso .Iso.to (β , γ) = pair β γ
    pairIso .Iso.back g = project g , λ q h r j a b i → g q h r j a b i .snd
    pairIso .Iso.left _ = refl
    pairIso .Iso.right _ = refl

    Align : Paths → Set
    Align β = Σ[ γ ∈ Lifts β ] fits (pair β γ)

    aligned : Align center ≃ Σ Edges fits
    aligned = compEquiv (only Align center isSetPaths
                           (λ β z → forced (pair β (z .fst)) (z .snd)))
      (compEquiv (equiv (iso (λ { (β , γ , H) → (β , γ) , H })
                              (λ { ((β , γ) , H) → β , γ , H })
                              (λ _ → refl) (λ _ → refl)))
        (Σ-cong-equiv-fst {B = fits} (equiv pairIso)))
```

## Hexagons after extending the partial frame

When the first layer and its exchanges have their prescribed values, the remaining faces and exchanges are exactly those for the extended frame. Hexagons through position zero are the fillers that defined the layer exchanges. At positive positions the hexagon pairs the layer hexagon with the hexagon over the extended frame.

```agda
module Step {n : ℕ} (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D) where
  open LayerData p (k +1) D d
  open Positive p k D d
  open Exchange p k D d
  open Aligned p k D d

  Remaining : (l : Head) (u : Entries l) → Set
  Remaining l u = Σ[ C ∈ Tails (u .fst) ] Σ[ g ∈ Rest (u .fst) C ]
    Law (assemble .fst (l , u , C , g))

  After : Head → Set
  After l = Σ[ C ∈ Faces (p +1) (k +1) D (d , l) ] AtHead.Align l C (At.center l C)

  restore : (Σ Head After) ≃ Boundary p (k +3) D d
  restore = compEquiv
    (Σ-cong-equiv-snd λ l → compEquiv (Σ-cong-equiv-snd (AtHead.aligned l))
      (invEquiv (Σ-contractFst {B = Remaining l} (entriesContr l))))
    (compEquiv (equiv (iso
      (λ { (l , u , C , g , H) → (l , u , C , g) , H })
      (λ { ((l , u , C , g) , H) → l , u , C , g , H })
      (λ _ → refl) (λ _ → refl)))
      (compEquiv (Σ-cong-equiv-fst {B = Law} assemble)
        (equiv (iso (λ { ((f , e) , H) → f , e , H })
                    (λ { (f , e , H) → (f , e) , H })
                    (λ _ → refl) (λ _ → refl)))))

  Full : (l : Head) (C : Faces (p +1) (k +1) D (d , l))
       → Swaps (p +1) k D (d , l) C → Set
  Full l C γ = At.fits l C (AtHead.pair l C (At.center l C) γ)

  fullProp : ∀ l C γ → isProp (Full l C γ)
  fullProp l C γ = hexProp p k D d (u .fst) (u .snd)
    where u = assemble .fst (l , point l , C , AtHead.pair l C (At.center l C) γ)

  baseHex : (l : Head) (C : Faces (p +1) (k +1) D (d , l))
            (γ : Swaps (p +1) k D (d , l) C)
          → let u = assemble .fst (l , point l , C , AtHead.pair l C (At.center l C) γ)
            in ∀ q .(h : q ≤ k) r .(j : r ≤ q) a b c →
               HexAt p k D d (u .fst) (u .snd) q h r j 0 tt a b c
  baseHex l C γ q h r j a b c =
    cohLayerP-filler
      {P = Paint p k (D .pre .pre .pre) (D .pre .pre .fil)}
      {S = restr-frame p k (D .pre .pre) 0 tt c}
      {F = restr-painting p k (D .pre .pre) (D .pre .fil) q h a}
      {G = restr-painting p k (D .pre .pre) (D .pre .fil) r (j ↕ h) b}
      (coh-painting p k (D .pre) (D .fil) q h r j a b _ (l c))
      (coh2-frame p k D q h r j 0 tt a b c d)

module Higher {n : ℕ} (p k : ℕ) (D : Pre (n +4)) (d : Base p (k +4) D)
              (l : GDom (layer p (k +3) D d))
              (C : Faces (p +1) (k +2) D (d , l))
              (γ : Swaps (p +1) (k +1) D (d , l) C) where
  open Step p (k +1) D d

  above : Hexes (p +1) k D (d , l) C γ → Full l C γ
  above H q h r j zero t a b c = baseHex l C γ q h r j a b c
  above H q h zero j (suc s) ()
  above H zero h (suc r) ()
  above H (suc q) h (suc r) j (suc s) t a b c =
    ΣHexagonP
      {P = λ x → GDom (layer p k (D .pre .pre .pre) x)}
      {Fq = restr-layer p k (D .pre .pre) q h a}
      {Fr = restr-layer p k (D .pre .pre) r (j ↕ h) b}
      {Fs = restr-layer p k (D .pre .pre) s (t ↕ j ↕ h) c}
      {D = Paint (p +1) k (D .pre .pre .pre) (D .pre .pre .fil)}
      {Gq = restr-painting (p +1) k (D .pre .pre) (D .pre .fil) q h a}
      {Gr = restr-painting (p +1) k (D .pre .pre) (D .pre .fil) r (j ↕ h) b}
      {Gs = restr-painting (p +1) k (D .pre .pre) (D .pre .fil) s (t ↕ j ↕ h) c}
      (coh2-layer p k D q h r j s t a b c d l)
      (H q h r j s t a b c)

  below : Full l C γ → Hexes (p +1) k D (d , l) C γ
  below H q h r j s t a b c =
    sndHexagonP
      {P = λ x → GDom (layer p k (D .pre .pre .pre) x)}
      {Fq = restr-layer p k (D .pre .pre) q h a}
      {Fr = restr-layer p k (D .pre .pre) r (j ↕ h) b}
      {Fs = restr-layer p k (D .pre .pre) s (t ↕ j ↕ h) c}
      {D = Paint (p +1) k (D .pre .pre .pre) (D .pre .pre .fil)}
      {Gq = restr-painting (p +1) k (D .pre .pre) (D .pre .fil) q h a}
      {Gr = restr-painting (p +1) k (D .pre .pre) (D .pre .fil) r (j ↕ h) b}
      {Gs = restr-painting (p +1) k (D .pre .pre) (D .pre .fil) s (t ↕ j ↕ h) c}
      (λ x → isGroupoidDom (layer p k (D .pre .pre .pre) x))
      (coh2-layer p k D q h r j s t a b c d l)
      (H (q +1) h (r +1) j (s +1) t a b c)

  higher : Hexes (p +1) k D (d , l) C γ ≃ Full l C γ
  higher = propBiimpl→Equiv (hexProp (p +1) k D (d , l) C γ) (fullProp l C γ) above below

module Three {n : ℕ} (p : ℕ) (D : Pre (n +3)) (d : Base p 3 D)
             (l : GDom (layer p 2 D d)) (C : Faces (p +1) 1 D (d , l)) where
  open Step p 0 D d

  top : (γ : Swaps (p +1) 0 D (d , l) C) → Full l C γ
  top γ q h r j zero t a b c = baseHex l C γ q h r j a b c
  top γ q h zero j (suc s) ()
  top γ zero h (suc r) ()
  top γ (suc q) ()

  three : Swaps (p +1) 0 D (d , l) C ≃ (Σ[ γ ∈ Swaps (p +1) 0 D (d , l) C ] Full l C γ)
  three = invEquiv (Σ-contractSnd λ γ → top γ , fullProp l C γ (top γ))
```

## The groupoid matching equivalence

Extending the frame by a layer removes one remaining position. The equivalence `unroll` restores this layer to a coherent boundary. In dimensions one and two there are no hexagons. With at least three remaining positions we use the uniqueness of the exchanges in the first layer.

```agda
private variable
  n : ℕ

StepType : (p k : ℕ) (D : Pre (n +1)) (d : Base p (k +1) D) → Set
StepType p k D d = Σ[ l ∈ GDom (layer p k D d) ] Boundary (p +1) k D (d , l)

module One (p : ℕ) (D : Pre (n +1)) (d : Base p 1 D) where
  one : Iso (StepType p 0 D d) (Faces p 0 D d)
  one .Iso.to (l , _) zero h a = l a
  one .Iso.to (l , _) (suc q) ()
  one .Iso.back f = f 0 tt , tt
  one .Iso.left _ = refl
  one .Iso.right f i q h a = same q h a i
    where
    same : ∀ q .(h : q ≤ 0) a → one .Iso.to (one .Iso.back f) q h a ≡ f q h a
    same zero h a = refl
    same (suc q) ()

module Two (p : ℕ) (D : Pre (n +2)) (d : Base p 2 D) where
  open LayerData p 0 D d

  rootIso : (x : Parts) → Iso (First (x .fst) (x .snd .fst)) (Swaps p 0 D d (join x))
  rootIso x .Iso.to e q h zero j = e q h
  rootIso x .Iso.to e zero h (suc r) ()
  rootIso x .Iso.to e (suc q) ()
  rootIso x .Iso.back e q h = e q h 0 tt
  rootIso x .Iso.left _ = refl
  rootIso x .Iso.right e i q h r j = same q h r j i
    where
    same : ∀ q .(h : q ≤ 0) r .(j : r ≤ q) →
      rootIso x .Iso.to (rootIso x .Iso.back e) q h r j ≡ e q h r j
    same q h zero j = refl
    same zero h (suc r) ()
    same (suc q) ()

  Expanded = Σ[ l ∈ Head ] Σ[ u ∈ Entries l ] Tails (u .fst)

  restore : Expanded ≃ Boundary p 2 D d
  restore = compEquiv
    (equiv (iso (λ { (l , (L , e) , C) → (l , L , C) , e })
                (λ { ((l , L , C) , e) → l , (L , e) , C })
                (λ _ → refl) (λ _ → refl)))
    (compEquiv (Σ-cong-equiv-snd (λ x → equiv (rootIso x)))
      (Σ-cong-equiv-fst {B = Swaps p 0 D d} (equiv joinIso)))

  split : Boundary p 2 D d → Expanded
  split (f , e) = f 0 tt ,
    ((λ q h a → f (q +1) h a .fst) , λ q h a b → e q h 0 tt a b) ,
    λ q h a → f (q +1) h a .snd

  Boundary≃Expanded : Boundary p 2 D d ≃ Expanded
  Boundary≃Expanded = split , precomposesToId→Equiv split (restore .fst) refl (restore .snd)

  two : StepType p 1 D d ≃ Boundary p 2 D d
  two = compEquiv
    (Σ-cong-equiv-snd λ l → invEquiv
      (Σ-contractFst {B = λ u → Tails (u .fst)} (entriesContr l))) restore

unroll : (p k : ℕ) (D : Pre (n +1)) (d : Base p (k +1) D) → .(k ≤ n)
       → StepType p k D d ≃ Boundary p (k +1) D d
unroll p zero D d h = equiv (One.one p D d)
unroll {zero} p (suc k) D d ()
unroll {suc n} p 1 D d h = Two.two p D d
unroll {1} p (k +2) D d ()
unroll {n +2} p 2 D d h =
  compEquiv (Σ-cong-equiv-snd λ l → Σ-cong-equiv-snd (Three.three p D d l))
    (Step.restore p 0 D d)
unroll {2} p (k +3) D d ()
unroll {n +3} p (k +3) D d h =
  compEquiv (Σ-cong-equiv-snd λ l → Σ-cong-equiv-snd λ C →
    Σ-cong-equiv-snd (Higher.higher p k D d l C)) (Step.restore p (k +1) D d)
```

Splitting the restored boundary computes the faces and paths separately at zero and successor positions. This gives the comparison with the restrictions of any painting, including paintings with nontrivial fillers.

```agda
private
  inject : {X Y : Set} (e : X ≃ Y) {x y : X} → e .fst x ≡ e .fst y → x ≡ y
  inject e {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

  agree : (p k : ℕ) (D : Pre (n +3)) (d : Base p (k +3) D)
          {x y : Boundary p (k +3) D d}
        → Positive.split p k D d (x .fst , x .snd .fst)
        ≡ Positive.split p k D d (y .fst , y .snd .fst) → x ≡ y
  agree p k D d {x} {y} e i =
    t i .fst , t i .snd ,
    isProp→PathP (λ j → hexProp p k D d (t j .fst) (t j .snd))
      (x .snd .snd) (y .snd .snd) i
    where
    t : (x .fst , x .snd .fst) ≡ (y .fst , y .snd .fst)
    t = inject (Positive.Pairs≃Split p k D d) e

unroll-extract : (p k : ℕ) (D : Pre (n +1)) (E : Fil D)
                 (d : Base p (k +1) D) .(h : k ≤ n) (x : Paint p (k +1) D E d)
               → unroll p k D d h .fst
                   (x .fst , extract (p +1) k D E (d , x .fst) (x .snd))
               ≡ extract p (k +1) D E d x
unroll-extract p zero D E d h x = One.one p D d .Iso.right (extract p 1 D E d x)
unroll-extract {zero} p (suc k) D E d ()
unroll-extract {suc n} p 1 D E d h x = inject (Two.Boundary≃Expanded p D d) refl
unroll-extract {1} p (k +2) D E d ()
unroll-extract {n +2} p 2 D E d h x = agree p 0 D d refl
unroll-extract {2} p (k +3) D E d ()
unroll-extract {n +3} p (k +3) D E d h x = agree p (k +1) D d refl

Shell : (p k : ℕ) (D : Pre n) → Base p k D → Set
Shell p k D = Paint p k D (λ _ _ → gunit)

matching : (p k : ℕ) (D : Pre n) (d : Base p k D) → .(k ≤ n)
         → Shell p k D d ≃ Boundary p k D d
matching p zero D d h = idEquiv _
matching {zero} p (suc k) D d ()
matching {suc n} p (suc k) D d h =
  compEquiv (Σ-cong-equiv-snd (λ l → matching (p +1) k D (d , l) (↑ h)))
    (unroll p k D d h)
```
