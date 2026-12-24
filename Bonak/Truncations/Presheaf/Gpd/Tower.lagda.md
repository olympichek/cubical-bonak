# Groupoid presentations and ν-groupoids

The cells, faces, exchange paths and hexagons of a ν-groupoid form a presentation. In the other direction a presentation determines a tower, one filler family at a time. The two constructions are mutually inverse.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --lossy-unification #-}

module Bonak.Truncations.Presheaf.Gpd.Tower (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (GDom; isProp→PathP)
open import Bonak.Lib.Equiv
  using (_≃_; isEquiv; isContr; Iso; iso; equiv; idEquiv; compEquiv; equivΠCod;
         isContr→isProp)
open import Bonak.Lib.Sigma using (Σ-cong-equiv-snd)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.νGpd A
open import Bonak.Truncations.Presheaf.Fibers using (uniqueLift)
open import Bonak.Truncations.Presheaf.Gpd.Presentation A hiding (D; E)
open import Bonak.Truncations.Presheaf.Gpd.Boundary A
open import Bonak.Truncations.Presheaf.Gpd.Window A
```

## Reading finite stages

We read a window either from a presentation or from a prefix of the groupoid tower. In both cases the window at a successor is obtained by shifting in the current entry. These equations hold by definition even at a variable dimension.

```agda
module Presented (P : Presentation) where
  window : (n : ℕ) → Window n
  entry : (n : ℕ) → Entry n (window n)
  window zero = tt*
  window (suc n) = shift n (window n) (entry n)
  faces : (n : ℕ) → X P n → Match n (window n)
  entry n = level P n , faces n
  exchanges : (n : ℕ) (x : X P (n +1))
            → Second n (level P n) (window (n +1) .snd) (λ q h a → face P n q h a x)
  faces zero x = tt
  faces (suc n) x = (λ q h a → face P n q h a x) , exchanges n x
  hexagons : (n : ℕ) (x : X P (n +2))
           → Third n (level P (n +1)) (level P n) (λ y q h a → face P n q h a y)
               (window (n +2) .snd .snd .snd)
               (λ q h a → face P (n +1) q h a x)
               (λ q h r j a b → swap P n q h r j a b x)

  exchanges zero x = tt
  exchanges (suc n) x = (λ q h r j a b → swap P n q h r j a b x) , hexagons n x
  hexagons zero x = tt
  hexagons (suc n) x q h r j s t a b c = hex P n q h r j s t a b c x
```

The indexed construction reads cells as paintings at an empty partial frame. All exchanges and hexagons are obtained from the corresponding dependent coherences at this frame.

```agda
Filler : (n : ℕ) → PreAt n → Set₁
Filler n D = Base n 0 (toPre n D) → HGpd₀

cells : (n : ℕ) → PreAt (n +1) → HGpd₀
cells n D = painting 0 n (toPre n (D .fst)) (toPre (n +1) D .fil) tt

side : (n : ℕ) (D : PreAt (n +2)) → Maps n (cells (n +1) D) (cells n (D .fst))
side n D x q h a =
  restr-painting 0 n (toPre (n +1) (D .fst)) (toPre (n +2) D .fil) q h a tt x

view : (n : ℕ) → PreAt n → Window n
extend : (n : ℕ) (D : PreAt n) → Filler n D → Entry n (view n D)
view zero D = tt*
view (suc n) D = shift n (view n (D .fst)) (extend n (D .fst) (D .snd))

sides : (n : ℕ) (D : PreAt (n +1)) → GDom (cells n D) → Match n (view n (D .fst))
extend n D F = cells n (D , F) , sides n (D , F)

paths : (n : ℕ) (D : PreAt (n +2)) (x : GDom (cells (n +1) D))
      → Second n (cells n (D .fst)) (view (n +1) (D .fst) .snd) (side n D x)
sides zero D x = tt
sides (suc n) D x = side n D x , paths n D x

laws : (n : ℕ) (D : PreAt (n +3)) (x : GDom (cells (n +2) D))
     → Third n (cells (n +1) (D .fst)) (cells n (D .fst .fst)) (side n (D .fst))
         (view (n +2) (D .fst) .snd .snd .snd) (side (n +1) D x)
         (λ q h r j a b →
           coh-painting 0 n (toPre (n +2) (D .fst)) (toPre (n +3) D .fil) q h r j a b tt x)
paths zero D x = tt
paths (suc n) D x = (λ q h r j a b →
  coh-painting 0 n (toPre (n +2) (D .fst)) (toPre (n +3) D .fil) q h r j a b tt x) ,
  laws n D x
laws zero D x = tt
laws (suc n) D x q h r j s t a b c =
  coh2-painting 0 n (toPre (n +3) (D .fst)) (toPre (n +4) D .fil) q h r j s t a b c tt x

matchView : (n : ℕ) (D : PreAt n) → Boundary 0 n (toPre n D) tt ≃ Match n (view n D)
matchView zero D = idEquiv _
matchView 1 D = equiv (iso (_, tt) fst (λ _ → refl) (λ _ → refl))
matchView 2 D = equiv (iso (λ { (f , e) → f , e , tt })
  (λ { (f , e , _) → f , e }) (λ _ → refl) (λ _ → refl))
matchView (n +3) D = idEquiv _

extension : (n : ℕ) (D : PreAt n) → isEquiv (extend n D)
extension n D = subst isEquiv agrees (Filler≃Entry .snd)
  where
  module K = Classifier n (toPre n D)
  Filler≃Entry : Filler n D ≃ Entry n (view n D)
  Filler≃Entry = compEquiv (K.encode , K.extension)
    (Σ-cong-equiv-snd (λ X → equivΠCod λ _ → matchView n D))

  agrees : Filler≃Entry .fst ≡ extend n D
  agrees = check n D
    where
    check : (m : ℕ) (P : PreAt m)
          → (λ (F : Filler m P) → cells m (P , F) , λ x →
              matchView m P .fst (extract 0 m (toPre m P) (toFil (toPre m P) F) tt x))
          ≡ extend m P
    check zero P = refl
    check 1 P = refl
    check 2 P = refl
    check (m +3) P = refl
```

## Reconstructing the groupoid tower

At a given prefix a path of windows specifies the comparison with the presentation. We want both the next filler and an extension of that comparison to the new entry. The pair is a fiber of the one-step equivalence, so the type of choices is contractible.

```agda
private variable
  n : ℕ

module Build (P : Presentation) where
  open Presented P

  State : ℕ → Set₁
  State n = Σ[ D ∈ PreAt n ] (view n D ≡ window n)

  initial : State 0
  initial = tt* , refl

  Choice : State n → Set₁
  Choice {n} (D , w) = Σ[ F ∈ Filler n D ]
    PathP (λ i → Entry n (w i)) (extend n D F) (entry n)
```

The equivalence of extensions yields a contractible fiber. Its contraction is opaque so that computing the next state does not unfold the equivalences for every preceding layer.

```agda
  opaque
    unique : (s : State n) → isContr (Choice s)
    unique {n} (D , w) = uniqueLift (λ i → Entry n (w i)) (extend n D)
      (extension n D) (entry n)

  choose : (s : State n) → Choice s
  choose s = unique s .fst

  advance : (s : State n) → Choice s → State (n +1)
  advance {n} (D , w) (F , e) = (D , F) , λ i → shift n (w i) (e i)

  build : (s : State n) → νGpd→ n (s .fst)
  build s .this = choose s .fst
  build s .next = build (advance s (choose s))

  tower : νGpds
  tower = build initial

  stage : (n : ℕ) → State n
  stage zero = initial
  stage (suc n) = advance (stage n) (choose (stage n))

  reached : (n : ℕ) → observe tower n ≡ (stage n .fst , build (stage n))
  reached zero = refl
  reached (suc n) i = (reached n i .fst , reached n i .snd .this) , reached n i .snd .next
```

The path of entries at stage `n` contains the path of levels, and at the next three stages the paths of faces, exchanges and hexagons. Each path starts over exactly the window produced by the preceding steps.

```agda
  staged : Presentation
  staged .level n = cells n (stage (n +1) .fst)
  staged .face n q h a x = side n (stage (n +2) .fst) x q h a
  staged .swap n q h r j a b x = sides (n +2) (stage (n +3) .fst) x .snd .fst q h r j a b
  staged .hex n q h r j s t a b c x =
    sides (n +3) (stage (suc (n +3)) .fst) x .snd .snd q h r j s t a b c

  align : read tower ≡ staged
  align i .level n = cells n (reached (n +1) i .fst)
  align i .face n q h a x = side n (reached (n +2) i .fst) x q h a
  align i .swap n q h r j a b x =
    sides (n +2) (reached (n +3) i .fst) x .snd .fst q h r j a b
  align i .hex n q h r j s t a b c x =
    sides (n +3) (reached (suc (n +3)) i .fst) x .snd .snd q h r j s t a b c

  identify : staged ≡ P
  identify i .level n = choose (stage n) .snd i .fst
  identify i .face n q h a x = choose (stage (n +1)) .snd i .snd x .fst q h a
  identify i .swap n q h r j a b x =
    choose (stage (n +2)) .snd i .snd x .snd .fst q h r j a b
  identify i .hex n q h r j s t a b c x =
    choose (stage (n +3)) .snd i .snd x .snd .snd q h r j s t a b c

  read-build : read tower ≡ P
  read-build = align ∙ identify
```

## Groupoid towers and presentations

When the presentation was obtained from a tower, each original filler is a valid choice at its prefix. Comparing those choices with the canonical ones gives a path of towers by guarded corecursion.

```agda
module Roundtrip (Y : νGpds) where
  open Build (read Y)
  open Presented (read Y)
  prefix : (n : ℕ) → PreAt n
  prefix n = observe Y n .fst

  original : (n : ℕ) → State n
  alignment : (n : ℕ) → view n (prefix n) ≡ window n
  original n = prefix n , alignment n
  given : (n : ℕ) → Choice (original n)
  bridge : (n : ℕ) (x : GDom (cells n (prefix (n +1))))
         → PathP (λ i → Match n (alignment n i))
             (sides n (prefix (n +1)) x) (faces n x)
  given n = observe Y n .snd .this , λ i → cells n (prefix (n +1)) , λ x → bridge n x i

  alignment zero = refl
  alignment (suc n) i = shift n (alignment n i) (given n .snd i)

  bridge₂ : (n : ℕ) (x : GDom (cells (n +1) (prefix (n +2))))
          → PathP (λ i → Second n (cells n (prefix (n +1)))
                     (original (n +1) .snd i .snd) (side n (prefix (n +2)) x))
              (paths n (prefix (n +2)) x) (exchanges n x)
  bridge zero x = refl
  bridge (suc n) x i = side n (prefix (n +2)) x , bridge₂ n x i

  bridge₃ : (n : ℕ) (x : GDom (cells (n +2) (prefix (n +3))))
          → PathP (λ i → Third n (cells (n +1) (prefix (n +2))) (cells n (prefix (n +1)))
                     (side n (prefix (n +2))) (original (n +2) .snd i .snd .snd .snd)
                     (side (n +1) (prefix (n +3)) x) (paths (n +1) (prefix (n +3)) x .fst))
              (laws n (prefix (n +3)) x) (hexagons n x)
  bridge₂ zero x = refl
  bridge₂ (suc n) x i = paths (n +1) (prefix (n +3)) x .fst , bridge₃ n x i

  bridge₃ zero x = refl
  bridge₃ (suc n) x = refl

  step : (s : State n) (p : s ≡ original n)
       → PathP (λ i → Choice (p i)) (choose s) (given n)
  step s p = isProp→PathP (λ i → isContr→isProp (unique (p i))) _ _

  compare : (s : State n) (p : s ≡ original n)
          → PathP (λ i → νGpd→ n (p i .fst)) (build s) (observe Y n .snd)
  compare s p i .this = step s p i .fst
  compare s p i .next = compare (advance s (choose s))
    (λ j → advance (p j) (step s p j)) i

  build-read : tower ≡ Y
  build-read = compare initial refl

towerIso : Iso νGpds Presentation
towerIso .Iso.to = read
towerIso .Iso.back = Build.tower
towerIso .Iso.left = Roundtrip.build-read
towerIso .Iso.right = Build.read-build
```
