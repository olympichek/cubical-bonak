# Groupoid-valued face presentations

An exchange of two faces is a path in a 1-type. Three faces give two ways to reverse their order by successive exchanges. The hexagon identifies the composites. Since the path types are sets, the hexagon with a given boundary is a proposition.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}
module Bonak.Truncations.Presheaf.Gpd.Presentation (A : Set) where

open import Bonak.Lib.Prelude

open import Bonak.Lib.Truncation
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Coherence.Hexagon using (Hexagon)
open import Bonak.Truncations.νGpd A

record Presentation : Set₁ where
  field
    level : ℕ → HGpd₀
  X : ℕ → Set
  X n = GDom (level n)
  field
    face : (n q : ℕ) → .(q ≤ n) → A → X (n +1) → X n
    swap : (n q : ℕ) .(h : q ≤ n) (r : ℕ) .(j : r ≤ q) (a b : A) (x : X (n +2))
         → face n q h a (face (n +1) r (j ↕ ↑ h) b x)
         ≡ face n r (j ↕ h) b (face (n +1) (q +1) h a x)
    hex : (n q : ℕ) .(h : q ≤ n) (r : ℕ) .(j : r ≤ q) (s : ℕ) .(k : s ≤ r)
          (a b c : A) (x : X (n +3))
        → Hexagon (face n q h a) (face n r (j ↕ h) b) (face n s (k ↕ j ↕ h) c)
            (swap (n +1) r (j ↕ ↑ h) s k b c x)
            (swap (n +1) (q +1) h s (k ↕ ↑ j) a c x)
            (swap (n +1) (q +1) h (r +1) j a b x)
            (swap n q h r j a b (face (n +2) s (k ↕ j ↕ ↑ ↑ h) c x))
            (swap n q h s (k ↕ j) a c (face (n +2) (r +1) (j ↕ ↑ h) b x))
            (swap n r (j ↕ h) s k b c (face (n +2) (q +2) h a x))
open Presentation public
```

At the empty partial frame, a painting represents a whole cell. The base of each dependent coherence is then constant at the unique empty frame. The painting coherence becomes an ordinary path, and the dependent hexagon becomes an ordinary hexagon.

```agda
module _ (Y : νGpds) where
  observe : (n : ℕ) → Σ[ D ∈ PreAt n ] νGpd→ n D
  observe zero = tt* , Y
  observe (suc n) = (observe n .fst , observe n .snd .this) , observe n .snd .next

  D : (n : ℕ) → Pre n
  D n = toPre n (observe n .fst)

  E : (n : ℕ) → Fil (D n)
  E n = D (n +1) .fil

  read : Presentation
  read .level n = painting 0 n (D n) (E n) tt
  read .face n q h a = restr-painting 0 n (D (n +1)) (E (n +1)) q h a tt
  read .swap n q h r j a b =
    coh-painting 0 n (D (n +2)) (E (n +2)) q h r j a b tt
  read .hex n q h r j s k a b c =
    coh2-painting 0 n (D (n +3)) (E (n +3)) q h r j s k a b c tt
```
