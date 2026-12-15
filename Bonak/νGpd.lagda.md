# The tower of groupoids

This module repeats the construction of [`Bonak.νSet`](νSet.lagda.md) with groupoids in place of sets. The storage of fillers, the indices and the dimension argument are as described there. The groupoid tower differs as follows.

- Frames, layers and paintings are groupoids, built with `gunit`, `gΣ` and `gΠ`.
- The layer coherence uses a hexagon of frame coherences, which truncation no longer provides. The hexagon is a member `coh2-frame` of the mutual block, with `coh2-layer` and `coh2-painting`. These 2-coherences are built like the coherences, with hexagons in place of paths.
- The painting 2-coherence at `s = 0` is the filler `cohLayerP-filler` of the layer coherence, as the painting coherence at `r = 0` is the filler of the transport in `restr-layer`.
- The only use of truncation is in `coh2-layer`. There `isGroupoid→Permutahedron` closes the chain of hexagons in the groupoid of frames.
- The block is accepted with `--termination-depth=3` and rejected at depth 2.

```agda
{-# OPTIONS --rewriting --no-require-unique-meta-solutions --termination-depth=3 #-}

module Bonak.νGpd (arity : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Coherence.Chain using (chain₂; module Chain₂)
open Chain₂
open import Bonak.Coherence.Hexagon using (Hexagon; HexagonP; cohLayerP; cohLayerP-filler)
open import Bonak.Coherence.Permutahedron
  using (module LayerCoherence; isGroupoid→Permutahedron)
open import Bonak.Lib.NatRew

HGpd₀ : Set₁
HGpd₀ = HGpd lzero

record Snoc (A : Set₁) (B : A → Set₁) : Set₁ where
  no-eta-equality; pattern
  constructor _∷_
  field
    pre : A
    fil : B pre
open Snoc public
```

## Signatures

The prefix, fillers, frames, layers, paintings, restrictions and coherences have the signatures of `Bonak.νSet`, with `HGpd₀` in place of `HSet₀`.

```agda
Pre : ℕ → Set₁
Fil : (p k : ℕ) (D : Pre (p + k)) → Set₁

Pre zero   = Unit*
Pre (n +1) = Snoc (Pre n) (Fil n 0)

frame : (n p k : ℕ) .(e : EqN n (p + k)) (D : Pre (p + k)) → HGpd₀

Fil p k D = (m : ℕ) .(f : EqN m (p + k)) → GDom (frame m p k f D) → HGpd₀

layer : (n p k : ℕ) .(e : EqN n (p + k +1)) (D : Pre (p + k +1))
        (d : GDom (frame n p (k +1) e D)) → HGpd₀

painting : (n p k : ℕ) .(e : EqN n (p + k)) (D : Pre (p + k))
           (E : Fil (p + k) 0 D)
           (d : GDom (frame n p k e D)) → HGpd₀

restr-frame : (n p k : ℕ) .(e : EqN n (p + k))
              (D : Pre (p + k +1))
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : GDom (frame (n +1) p (k +1) e D))
              → GDom (frame n p k e (pre D))

restr-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
              (D : Pre (p + k +2))
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : GDom (frame (n +1) p (k +2) e D))
              (l : GDom (layer (n +1) p (k +1) e D d))
              → GDom (layer n p k e (pre D)
                        (restr-frame n p (k +1) e D (q +1) Hq ε d))

restr-painting : (n p k : ℕ) .(e : EqN n (p + k))
                 (D : Pre (p + k +1)) (E : Fil (p + k +1) 0 D)
                 (q : ℕ) .(Hq : q ≤ k) (ε : arity)
                 (d : GDom (frame (n +1) p (k +1) e D))
                 (c : GDom (painting (n +1) p (k +1) e D E d))
                 → GDom (painting n p k e (pre D) (fil D)
                           (restr-frame n p k e D q Hq ε d))

coh-frame : (n p k : ℕ) .(e : EqN n (p + k))
            (D : Pre (p + k +2))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame (n +2) p (k +2) e D))
            → restr-frame n p k e (pre D) q Hq ε
                (restr-frame (n +1) p (k +1) e D r (Hr ↕ ↑ Hq) ω d)
              ≡ restr-frame n p k e (pre D) r (Hr ↕ Hq) ω
                  (restr-frame (n +1) p (k +1) e D (q +1) Hq ε d)

coh-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
            (D : Pre (p + k +3))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame (n +2) p (k +3) e D))
            (l : GDom (layer (n +2) p (k +2) e D d))
            → PathP (λ i → GDom (layer n p k e (pre (pre D))
                       (coh-frame n p (k +1) e D (q +1) Hq (r +1) Hr ε ω d i)))
                (restr-layer n p k e (pre D) q Hq ε
                   (restr-frame (n +1) p (k +2) e D (r +1) (Hr ↕ ↑ Hq) ω d)
                   (restr-layer (n +1) p (k +1) e D r (Hr ↕ ↑ Hq) ω d l))
                (restr-layer n p k e (pre D) r (Hr ↕ Hq) ω
                   (restr-frame (n +1) p (k +2) e D (q +2) Hq ε d)
                   (restr-layer (n +1) p (k +1) e D (q +1) Hq ε d l))

coh-painting : (n p k : ℕ) .(e : EqN n (p + k))
               (D : Pre (p + k +2))
               (E : Fil (p + k +2) 0 D)
               (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
               (d : GDom (frame (n +2) p (k +2) e D))
               (c : GDom (painting (n +2) p (k +2) e D E d))
               → PathP (λ i → GDom (painting n p k e (pre (pre D)) (fil (pre D))
                          (coh-frame n p k e D q Hq r Hr ε ω d i)))
                   (restr-painting n p k e (pre D) (fil D) q Hq ε
                      (restr-frame (n +1) p (k +1) e D r (Hr ↕ ↑ Hq) ω d)
                      (restr-painting (n +1) p (k +1) e D E r (Hr ↕ ↑ Hq) ω d c))
                   (restr-painting n p k e (pre D) (fil D) r (Hr ↕ Hq) ω
                      (restr-frame (n +1) p (k +1) e D (q +1) Hq ε d)
                      (restr-painting (n +1) p (k +1) e D E (q +1) Hq ε d c))
```

The three 2-coherences concern three faces with indices `s ≤ r ≤ q ≤ k`. The dimension argument is that of the result, three below the dimension of the point.

The frame 2-coherence is a `Hexagon`. Each pair of faces contributes two edges. One maps their coherence by the restriction along the third face. The other evaluates their coherence at the point restricted along that face. Its instance at `s = 0` is the hexagon that the layer coherence uses.

```agda
coh2-frame : (n p k : ℕ) .(e : EqN n (p + k))
             (D : Pre (p + k +3))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame (n +3) p (k +3) e D))
             → Hexagon
                 (coh-frame n p k e (pre D) q Hq r Hr ε ω
                    (restr-frame (n +2) p (k +2) e D s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d))
                 (cong (restr-frame n p k e (pre (pre D)) q Hq ε)
                       (coh-frame (n +1) p (k +1) e D r (Hr ↕ ↑ Hq) s Hs ω θ d))
                 (cong (restr-frame n p k e (pre (pre D)) r (Hr ↕ Hq) ω)
                       (coh-frame (n +1) p (k +1) e D (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d))
                 (coh-frame n p k e (pre D) q Hq s (Hs ↕ Hr) ε θ
                    (restr-frame (n +2) p (k +2) e D (r +1) (Hr ↕ ↑ Hq) ω d))
                 (coh-frame n p k e (pre D) r (Hr ↕ Hq) s Hs ω θ
                    (restr-frame (n +2) p (k +2) e D (q +2) Hq ε d))
                 (cong (restr-frame n p k e (pre (pre D)) s (Hs ↕ Hr ↕ Hq) θ)
                       (coh-frame (n +1) p (k +1) e D (q +1) Hq (r +1) Hr ε ω d))

coh2-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
             (D : Pre (p + k +4))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame (n +3) p (k +4) e D))
             (l : GDom (layer (n +3) p (k +3) e D d))
             → HexagonP (λ x → GDom (layer n p k e (pre (pre (pre D))) x))
                 (coh2-frame n p (k +1) e D (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
                 (coh-layer n p k e (pre D) q Hq r Hr ε ω
                    (restr-frame (n +2) p (k +3) e D (s +1) (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d)
                    (restr-layer (n +2) p (k +2) e D s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d l))
                 (congP (restr-layer n p k e (pre (pre D)) q Hq ε)
                        (coh-layer (n +1) p (k +1) e D r (Hr ↕ ↑ Hq) s Hs ω θ d l))
                 (congP (restr-layer n p k e (pre (pre D)) r (Hr ↕ Hq) ω)
                        (coh-layer (n +1) p (k +1) e D (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d l))
                 (coh-layer n p k e (pre D) q Hq s (Hs ↕ Hr) ε θ
                    (restr-frame (n +2) p (k +3) e D (r +2) (Hr ↕ ↑ Hq) ω d)
                    (restr-layer (n +2) p (k +2) e D (r +1) (Hr ↕ ↑ Hq) ω d l))
                 (coh-layer n p k e (pre D) r (Hr ↕ Hq) s Hs ω θ
                    (restr-frame (n +2) p (k +3) e D (q +3) Hq ε d)
                    (restr-layer (n +2) p (k +2) e D (q +2) Hq ε d l))
                 (congP (restr-layer n p k e (pre (pre D)) s (Hs ↕ Hr ↕ Hq) θ)
                        (coh-layer (n +1) p (k +1) e D (q +1) Hq (r +1) Hr ε ω d l))

coh2-painting : (n p k : ℕ) .(e : EqN n (p + k))
                (D : Pre (p + k +3))
                (E : Fil (p + k +3) 0 D)
                (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
                (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
                (d : GDom (frame (n +3) p (k +3) e D))
                (c : GDom (painting (n +3) p (k +3) e D E d))
                → HexagonP
                    (λ x → GDom (painting n p k e (pre (pre (pre D)))
                              (fil (pre (pre D))) x))
                    (coh2-frame n p k e D q Hq r Hr s Hs ε ω θ d)
                    (coh-painting n p k e (pre D) (fil D) q Hq r Hr ε ω
                       (restr-frame (n +2) p (k +2) e D s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d)
                       (restr-painting (n +2) p (k +2) e D E s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d c))
                    (congP (restr-painting n p k e (pre (pre D)) (fil (pre D)) q Hq ε)
                           (coh-painting (n +1) p (k +1) e D E r (Hr ↕ ↑ Hq) s Hs ω θ d c))
                    (congP (restr-painting n p k e (pre (pre D)) (fil (pre D))
                             r (Hr ↕ Hq) ω)
                           (coh-painting (n +1) p (k +1) e D E
                             (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d c))
                    (coh-painting n p k e (pre D) (fil D) q Hq s (Hs ↕ Hr) ε θ
                       (restr-frame (n +2) p (k +2) e D (r +1) (Hr ↕ ↑ Hq) ω d)
                       (restr-painting (n +2) p (k +2) e D E (r +1) (Hr ↕ ↑ Hq) ω d c))
                    (coh-painting n p k e (pre D) (fil D) r (Hr ↕ Hq) s Hs ω θ
                       (restr-frame (n +2) p (k +2) e D (q +2) Hq ε d)
                       (restr-painting (n +2) p (k +2) e D E (q +2) Hq ε d c))
                    (congP (restr-painting n p k e (pre (pre D)) (fil (pre D))
                             s (Hs ↕ Hr ↕ Hq) θ)
                           (coh-painting (n +1) p (k +1) e D E
                             (q +1) Hq (r +1) Hr ε ω d c))
```

## Definitions

```agda
frame n zero   k e D = gunit
frame n (p +1) k e D =
  gΣ (frame n p (k +1) e D) (layer n p k e D)

layer zero   p k ()
layer (n +1) p k e (D ∷ E) d =
  gΠ arity (λ ε → painting n p k e D E
                    (restr-frame n p k e (D ∷ E) 0 tt ε d))

painting n p zero   e D E d = E n e d
painting n p (k +1) e D E d =
  gΣ (layer n p k e D d) (λ l → painting n (p +1) k e D E (d , l))

restr-frame n zero   k e D q Hq ε d       = tt
restr-frame n (p +1) k e D q Hq ε (d , l) =
  restr-frame n p (k +1) e D (q +1) Hq ε d ,
  restr-layer n p k e D q Hq ε d l

restr-layer zero   p k ()
restr-layer (n +1) p k e P@((D ∷ E₁) ∷ E₂) q Hq ε d l ω =
  subst (λ x → GDom (painting n p k e D E₁ x))
    (coh-frame n p k e P q Hq 0 tt ε ω d)
    (restr-painting n p k e (D ∷ E₁) E₂ q Hq ε
      (restr-frame (n +1) p (k +1) e P 0 tt ω d) (l ω))

restr-painting n p k      e (D ∷ E₁) E zero   Hq ε d (l , c) = l ε
restr-painting n p zero   e D        E (q +1) ()
restr-painting n p (k +1) e (D ∷ E₁) E (q +1) Hq ε d (l , c) =
  restr-layer n p k e (D ∷ E₁) q Hq ε d l ,
  restr-painting n (p +1) k e (D ∷ E₁) E q Hq ε (d , l) c
```

The clauses of the coherences bind their interval variables with a λ on the right-hand side. As clause patterns, these variables would trigger Agda’s boundary check for clauses, which normalizes the whole right-hand side at every face.

```agda
coh-frame n zero   k e D q Hq r Hr ε ω d       = refl
coh-frame n (p +1) k e D q Hq r Hr ε ω (d , l) = λ i →
  coh-frame n p (k +1) e D (q +1) Hq (r +1) Hr ε ω d i ,
  coh-layer n p k e D q Hq r Hr ε ω d l i
```

The layer coherence takes its hexagon of frame coherences from `coh2-frame` at `s = 0`.

```agda
coh-layer zero   p k ()
coh-layer (n +1) p k e P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃)
          q Hq r Hr ε ω d l = λ i θ →
  cohLayerP
    {P = λ x → GDom (painting n p k e D E₁ x)}
    {rf0 = restr-frame n p k e P₁ 0 tt θ}
    {F = restr-painting n p k e P₁ E₂ q Hq ε}
    {G = restr-painting n p k e P₁ E₂ r (Hr ↕ Hq) ω}
    (coh-painting n p k e P₂ E₃ q Hq r Hr ε ω _ (l θ))
    (coh2-frame n p k e P₃ q Hq r Hr 0 tt ε ω θ d) i
```

The painting coherence is proved as in `Bonak.νSet`.

```agda
coh-painting n p k      e P@((D ∷ E₁) ∷ E₂) E q      Hq zero   Hr ε ω d (l , c) =
  subst-filler (λ x → GDom (painting n p k e D E₁ x))
    (coh-frame n p k e P q Hq 0 tt ε ω d)
    (restr-painting n p k e (D ∷ E₁) E₂ q Hq ε
      (restr-frame (n +1) p (k +1) e P 0 tt ω d) (l ω))
coh-painting n p k      e D                 E zero   Hq (r +1) ()
coh-painting n p zero   e D                 E (q +1) ()
coh-painting n p (k +1) e P@((D ∷ E₁) ∷ E₂) E (q +1) Hq (r +1) Hr ε ω d (l , c) = λ i →
  coh-layer n p k e P q Hq r Hr ε ω d l i ,
  coh-painting n (p +1) k e P E q Hq r Hr ε ω (d , l) c i
```

At a successor layer, `coh2-frame` pairs the middle paths and the two squares componentwise. The dependent version in `coh2-painting` uses the same pairing.

```agda
coh2-frame n zero k e D q Hq r Hr s Hs ε ω θ d =
  chain₂ (λ _ → tt) (λ _ _ → tt) (λ _ _ → tt)
coh2-frame n (p +1) k e D q Hq r Hr s Hs ε ω θ (d , l) =
  let H = coh2-frame n p (k +1) e D (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d
      L = coh2-layer n p k e D q Hq r Hr s Hs ε ω θ d l
  in chain₂ (λ i → mid H i , mid L i)
            (λ i j → first H i j , first L i j)
            (λ i j → second H i j , second L i j)
```

At each label, `coh2-layer` follows the same pattern as `coh-layer`. The module `Layer` fixes the boundary. The two arguments to `coh2LayerP` are the recursive painting 2-coherence and the frame permutahedron supplied by groupoid truncation. The middle path and both squares assemble pointwise over the labels.

```agda
coh2-layer zero   p k ()
coh2-layer (n +1) p k e P₄@(P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃) ∷ E₄)
           q Hq r Hr s Hs ε ω θ d l =
  let
    P = λ x → GDom (painting n p k e D E₁ x)
    w = restr-frame n p k e P₁ 0 tt
    lowerHex = coh2-frame n p k e P₃
    upperHex = coh2-frame (n +1) p (k +1) e P₄
    B = upperHex (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d
    module Layer (θ' : arity) = LayerCoherence (w θ')
      (coh-frame n p k e P₂ q Hq 0 tt ε θ')
      (coh-frame n p k e P₂ r (Hr ↕ Hq) 0 tt ω θ')
      (coh-frame n p k e P₂ s (Hs ↕ Hr ↕ Hq) 0 tt θ θ')
      (lowerHex q Hq r Hr 0 tt ε ω θ' _)
      (upperHex (q +1) Hq (r +1) Hr 0 tt ε ω θ' d)
      (upperHex r (Hr ↕ ↑ Hq) s Hs 0 tt ω θ θ' d)
      (upperHex (q +1) Hq s (Hs ↕ ↑ Hr) 0 tt ε θ θ' d)
      (lowerHex q Hq s (Hs ↕ Hr) 0 tt ε θ θ' _)
      (lowerHex r (Hr ↕ Hq) s Hs 0 tt ω θ θ' _)
      {P = P} B
      (restr-painting n p k e P₁ E₂ q Hq ε)
      (restr-painting n p k e P₁ E₂ r (Hr ↕ Hq) ω)
      (restr-painting n p k e P₁ E₂ s (Hs ↕ Hr ↕ Hq) θ)
      (coh-painting n p k e P₂ E₃ q Hq r Hr ε ω)
      (coh-painting n p k e P₂ E₃ q Hq s (Hs ↕ Hr) ε θ)
      (coh-painting n p k e P₂ E₃ r (Hr ↕ Hq) s Hs ω θ)
    atLabel = λ (t : arity) →
      Layer.coh2LayerP t
        (coh2-painting n p k e P₃ E₄ q Hq r Hr s Hs ε ω θ _ (l t))
        (isGroupoid→Permutahedron (isGroupoidDom (frame n p k e D)))
  in chain₂ (λ i t → mid (atLabel t) i)
            (λ i j t → first (atLabel t) i j)
            (λ i j t → second (atLabel t) i j)

coh2-painting n p k      e P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃) E
              q Hq r Hr zero Hs ε ω θ d (l , c) =
  cohLayerP-filler
    {P = λ x → GDom (painting n p k e D E₁ x)}
    {rf0 = restr-frame n p k e P₁ 0 tt θ}
    {F = restr-painting n p k e P₁ E₂ q Hq ε}
    {G = restr-painting n p k e P₁ E₂ r (Hr ↕ Hq) ω}
    (coh-painting n p k e P₂ E₃ q Hq r Hr ε ω _ (l θ))
    (coh2-frame n p k e P₃ q Hq r Hr 0 tt ε ω θ d)

coh2-painting n p k      e D E q      Hq zero   Hr (s +1) ()
coh2-painting n p k      e D E zero   Hq (r +1) ()
coh2-painting n p zero   e D E (q +1) ()
coh2-painting n p (k +1) e P@(((D ∷ E₁) ∷ E₂) ∷ E₃) E
              (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d (l , c) =
  let L = coh2-layer n p k e P q Hq r Hr s Hs ε ω θ d l
      C = coh2-painting n (p +1) k e P E q Hq r Hr s Hs ε ω θ (d , l) c
  in chain₂ (λ i → mid L i , mid C i)
            (λ i j → first L i j , first C i j)
            (λ i j → second L i j , second C i j)
```

## The tower

The full frame, the prefix `PreAt` and the coinductive tower are defined as in `Bonak.νSet`.

```agda
fullframe : {n : ℕ} (D : Pre n) → HGpd₀
fullframe {n} D = frame n n 0 (eqN-refl n) D

PreAt : ℕ → Set₁
toPre : (n : ℕ) → PreAt n → Pre n

PreAt zero    = Unit*
PreAt (suc n) = Σ (PreAt n) (λ D → GDom (fullframe (toPre n D)) → HGpd₀)

toPre zero    _ = tt*
toPre (suc n) D = toPre n (D .fst) ∷ (λ m f d → D .snd
    (cast m n (λ m' g → GDom (frame m' n 0 g (toPre n (D .fst)))) f d))

record νGpd→ (n : ℕ) (D : Pre n) : Set₁ where
  coinductive
  constructor _∷ν_
  field
    this : Fil n 0 D
    next : νGpd→ (n +1) (D ∷ this)
open νGpd→ public

νGpds : Set₁
νGpds = νGpd→ 0 tt*
```
