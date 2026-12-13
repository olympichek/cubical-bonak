# The tower of groupoids

This module repeats the construction of [`Bonak.νSet`](νSet.lagda.md) with groupoids in place of sets. The storage of fillers, the indices and the dimension argument are as described there. The groupoid tower differs as follows.

- Frames, layers and paintings are groupoids, built with `gunit`, `gΣ` and `gΠ`.
- The layer coherence uses a square of frame coherences, which truncation no longer provides. The square is a member `coh2-frame` of the mutual block, with `coh2-layer` and `coh2-painting`. These 2-coherences are built like the coherences, with squares in place of paths.
- The painting 2-coherence at `s = 0` is the filler `layerSquare` of the layer coherence, as the painting coherence at `r = 0` is the filler of the transport in `restr-layer`.
- Truncation is used once, in `coh2-layer`, where `isGroupoid→Cube` fills a cube in the groupoid of frames.
- The block is accepted with `--termination-depth=3` and rejected at depth 2.

```agda
{-# OPTIONS --rewriting --termination-depth=3 #-}

module Bonak.νGpd (arity : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Coherence.Pasting using (subst-filler; isGroupoid→Cube)
open import Bonak.Coherence.Application using (ΠappSquare)
open import Bonak.Coherence.Pairing using (module Σ≡hex)
open import Bonak.Coherence.Hexagon using (Hexagon; HexagonP; cohLayerP; layerSquare)
open import Bonak.Coherence.Permutahedron using (module LayerCoherence)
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
            → let H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
                  H₂ = le-trans r q k Hr Hq
              in
            restr-frame n p k e (pre D) q Hq ε
              (restr-frame (n +1) p (k +1) e D r H₁ ω d)
            ≡ restr-frame n p k e (pre D) r H₂ ω
                (restr-frame (n +1) p (k +1) e D (q +1) Hq ε d)

coh-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
            (D : Pre (p + k +3))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame (n +2) p (k +3) e D))
            (l : GDom (layer (n +2) p (k +2) e D d))
            → let H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
                  H₂ = le-trans r q k Hr Hq
              in
            PathP (λ i → GDom (layer n p k e (pre (pre D))
                     (coh-frame n p (k +1) e D (q +1) Hq (r +1) Hr ε ω d i)))
              (restr-layer n p k e (pre D) q Hq ε
                 (restr-frame (n +1) p (k +2) e D (r +1) H₁ ω d)
                 (restr-layer (n +1) p (k +1) e D r H₁ ω d l))
              (restr-layer n p k e (pre D) r H₂ ω
                 (restr-frame (n +1) p (k +2) e D (q +2) Hq ε d)
                 (restr-layer (n +1) p (k +1) e D (q +1) Hq ε d l))

coh-painting : (n p k : ℕ) .(e : EqN n (p + k))
               (D : Pre (p + k +2))
               (E : Fil (p + k +2) 0 D)
               (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
               (d : GDom (frame (n +2) p (k +2) e D))
               (c : GDom (painting (n +2) p (k +2) e D E d))
               → let H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
                     H₂ = le-trans r q k Hr Hq
                 in
               PathP (λ i → GDom (painting n p k e (pre (pre D)) (fil (pre D))
                        (coh-frame n p k e D q Hq r Hr ε ω d i)))
                 (restr-painting n p k e (pre D) (fil D) q Hq ε
                    (restr-frame (n +1) p (k +1) e D r H₁ ω d)
                    (restr-painting (n +1) p (k +1) e D E r H₁ ω d c))
                 (restr-painting n p k e (pre D) (fil D) r H₂ ω
                    (restr-frame (n +1) p (k +1) e D (q +1) Hq ε d)
                    (restr-painting (n +1) p (k +1) e D E (q +1) Hq ε d c))
```

The three 2-coherences concern three faces with indices `s ≤ r ≤ q ≤ k`. The dimension argument is that of the result, three below the dimension of the point.

The frame 2-coherence is a `Hexagon`. Each of the three coherences between two of the faces occurs in it twice: once mapped by the restriction along the third face, and once at the point restricted along the third face. Its instance at `s = 0` is the square that the layer coherence uses.

```agda
coh2-frame : (n p k : ℕ) .(e : EqN n (p + k))
             (D : Pre (p + k +3))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame (n +3) p (k +3) e D))
             → let H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
                   H₂ = le-trans r q k Hr Hq
                   HsHr = le-trans s r q Hs Hr
                   HsB = le-trans s r k Hs H₂
                   HsS = le-up s (k +1) (le-up s k HsB)
                   Hs↑ = le-up s q HsHr
               in
             Hexagon
               (restr-frame n p k e (pre (pre D)) q Hq ε)
               (restr-frame n p k e (pre (pre D)) s HsB θ)
               (restr-frame n p k e (pre (pre D)) r H₂ ω)
               (coh-frame (n +1) p (k +1) e D r H₁ s Hs ω θ d)
               (coh-frame (n +1) p (k +1) e D (q +1) Hq (r +1) Hr ε ω d)
               (coh-frame (n +1) p (k +1) e D (q +1) Hq s Hs↑ ε θ d)
               (coh-frame n p k e (pre D) q Hq s HsHr ε θ
                  (restr-frame (n +2) p (k +2) e D (r +1) H₁ ω d))
               (coh-frame n p k e (pre D) q Hq r Hr ε ω
                  (restr-frame (n +2) p (k +2) e D s HsS θ d))
               (coh-frame n p k e (pre D) r H₂ s Hs ω θ
                  (restr-frame (n +2) p (k +2) e D (q +2) Hq ε d))

coh2-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
             (D : Pre (p + k +4))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame (n +3) p (k +4) e D))
             (l : GDom (layer (n +3) p (k +3) e D d))
             → let H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
                   H₂ = le-trans r q k Hr Hq
                   HsHr = le-trans s r q Hs Hr
                   HsB = le-trans s r k Hs H₂
                   HsS = le-up s (k +1) (le-up s k HsB)
                   Hs↑ = le-up s q HsHr
               in
             HexagonP (λ x → GDom (layer n p k e (pre (pre (pre D))) x))
               (restr-layer n p k e (pre (pre D)) q Hq ε)
               (restr-layer n p k e (pre (pre D)) s HsB θ)
               (restr-layer n p k e (pre (pre D)) r H₂ ω)
               (coh2-frame n p (k +1) e D (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
               (coh-layer (n +1) p (k +1) e D r H₁ s Hs ω θ d l)
               (coh-layer (n +1) p (k +1) e D (q +1) Hq (r +1) Hr ε ω d l)
               (coh-layer (n +1) p (k +1) e D (q +1) Hq s Hs↑ ε θ d l)
               (coh-layer n p k e (pre D) q Hq s HsHr ε θ
                  (restr-frame (n +2) p (k +3) e D (r +2) H₁ ω d)
                  (restr-layer (n +2) p (k +2) e D (r +1) H₁ ω d l))
               (coh-layer n p k e (pre D) q Hq r Hr ε ω
                  (restr-frame (n +2) p (k +3) e D (s +1) HsS θ d)
                  (restr-layer (n +2) p (k +2) e D s HsS θ d l))
               (coh-layer n p k e (pre D) r H₂ s Hs ω θ
                  (restr-frame (n +2) p (k +3) e D (q +3) Hq ε d)
                  (restr-layer (n +2) p (k +2) e D (q +2) Hq ε d l))

coh2-painting : (n p k : ℕ) .(e : EqN n (p + k))
                (D : Pre (p + k +3))
                (E : Fil (p + k +3) 0 D)
                (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
                (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
                (d : GDom (frame (n +3) p (k +3) e D))
                (c : GDom (painting (n +3) p (k +3) e D E d))
                → let H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
                      H₂ = le-trans r q k Hr Hq
                      HsHr = le-trans s r q Hs Hr
                      HsB = le-trans s r k Hs H₂
                      HsS = le-up s (k +1) (le-up s k HsB)
                      Hs↑ = le-up s q HsHr
                  in
                HexagonP
                  (λ x → GDom (painting n p k e (pre (pre (pre D)))
                            (fil (pre (pre D))) x))
                  (restr-painting n p k e (pre (pre D)) (fil (pre D)) q Hq ε)
                  (restr-painting n p k e (pre (pre D)) (fil (pre D)) s HsB θ)
                  (restr-painting n p k e (pre (pre D)) (fil (pre D)) r H₂ ω)
                  (coh2-frame n p k e D q Hq r Hr s Hs ε ω θ d)
                  (coh-painting (n +1) p (k +1) e D E r H₁ s Hs ω θ d c)
                  (coh-painting (n +1) p (k +1) e D E (q +1) Hq (r +1) Hr ε ω d c)
                  (coh-painting (n +1) p (k +1) e D E (q +1) Hq s Hs↑ ε θ d c)
                  (coh-painting n p k e (pre D) (fil D) q Hq s HsHr ε θ
                     (restr-frame (n +2) p (k +2) e D (r +1) H₁ ω d)
                     (restr-painting (n +2) p (k +2) e D E (r +1) H₁ ω d c))
                  (coh-painting n p k e (pre D) (fil D) q Hq r Hr ε ω
                     (restr-frame (n +2) p (k +2) e D s HsS θ d)
                     (restr-painting (n +2) p (k +2) e D E s HsS θ d c))
                  (coh-painting n p k e (pre D) (fil D) r H₂ s Hs ω θ
                     (restr-frame (n +2) p (k +2) e D (q +2) Hq ε d)
                     (restr-painting (n +2) p (k +2) e D E (q +2) Hq ε d c))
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

The layer coherence takes its square of frame coherences from `coh2-frame` at `s = 0`.

```agda
coh-layer zero   p k ()
coh-layer (n +1) p k e P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃)
          q Hq r Hr ε ω d l = λ i θ →
  cohLayerP
    {P = λ x → GDom (painting n p k e D E₁ x)}
    {rf0 = restr-frame n p k e P₁ 0 tt θ}
    {F = restr-painting n p k e P₁ E₂ q Hq ε}
    {G = restr-painting n p k e P₁ E₂ r (le-trans r q k Hr Hq) ω}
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

The frame 2-coherence at `p +1` pairs the frame 2-coherence at `p` with the layer 2-coherence over it. The two faces that consist of a single path pair definitionally, and `Σ≡hex.hex` adjusts the two composite sides.

```agda
coh2-frame n zero   k e D q Hq r Hr s Hs ε ω θ d       = λ _ _ → tt
coh2-frame n (p +1) k e D q Hq r Hr s Hs ε ω θ (d , l) = λ i j →
  Σ≡hex.hex
    (coh2-frame n p (k +1) e D (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
    (coh2-layer n p k e D q Hq r Hr s Hs ε ω θ d l) i j
```

The layer 2-coherence is proved at each label `θ'`. There `coh2LayerP` transports the painting 2-coherence across a cube of frames, which `isGroupoid→Cube` fills. `ΠappSquare` then assembles these squares into a square of functions over the frame hexagon `B`.

```agda
coh2-layer zero   p k ()
coh2-layer (n +1) p k e P₄@(P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃) ∷ E₄)
           q Hq r Hr s Hs ε ω θ d l =
  let
    H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
    H₂ = le-trans r q k Hr Hq
    HsHr = le-trans s r q Hs Hr
    HsB = le-trans s r k Hs H₂
    P = λ x → GDom (painting n p k e D E₁ x)
    w = restr-frame n p k e P₁ 0 tt
    lowerHex = coh2-frame n p k e P₃
    upperHex = coh2-frame (n +1) p (k +1) e P₄
    B = upperHex (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d
    module Layer (θ' : arity) = LayerCoherence (w θ')
      (coh-frame n p k e P₂ q Hq 0 tt ε θ')
      (coh-frame n p k e P₂ r H₂ 0 tt ω θ')
      (coh-frame n p k e P₂ s HsB 0 tt θ θ')
      (lowerHex q Hq r Hr 0 tt ε ω θ' _)
      (upperHex (q +1) Hq (r +1) Hr 0 tt ε ω θ' d)
      (upperHex r H₁ s Hs 0 tt ω θ θ' d)
      (upperHex (q +1) Hq s (le-up s q HsHr) 0 tt ε θ θ' d)
      (lowerHex q Hq s HsHr 0 tt ε θ θ' _)
      (lowerHex r H₂ s Hs 0 tt ω θ θ' _)
      {P = P}
      (restr-painting n p k e P₁ E₂ q Hq ε)
      (restr-painting n p k e P₁ E₂ r H₂ ω)
      (restr-painting n p k e P₁ E₂ s HsB θ)
      (coh-painting n p k e P₂ E₃ q Hq r Hr ε ω)
      (coh-painting n p k e P₂ E₃ q Hq s HsHr ε θ)
      (coh-painting n p k e P₂ E₃ r H₂ s Hs ω θ)
      (coh2-painting n p k e P₃ E₄ q Hq r Hr s Hs ε ω θ _ (l θ')) B
    fillCube = isGroupoid→Cube (isGroupoidDom (frame n p k e D))
  in
  ΠappSquare (λ t y → P (w t y)) B λ θ' →
    Layer.coh2LayerP θ' (Layer.fillPermutahedron θ' fillCube)
```

The painting 2-coherence at `s = 0` is the filler `layerSquare` of the layer coherence. For positive `q`, `r` and `s`, `Σ≡hex.Dep.hexP` pairs the layer 2-coherence with the painting 2-coherence at the next layer.

```agda
coh2-painting n p k      e P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃) E
              q Hq r Hr zero Hs ε ω θ d (l , c) =
  layerSquare
    {P = λ x → GDom (painting n p k e D E₁ x)}
    {rf0 = restr-frame n p k e P₁ 0 tt θ}
    {F = restr-painting n p k e P₁ E₂ q Hq ε}
    {G = restr-painting n p k e P₁ E₂ r (le-trans r q k Hr Hq) ω}
    (coh-painting n p k e P₂ E₃ q Hq r Hr ε ω _ (l θ))
    (coh2-frame n p k e P₃ q Hq r Hr 0 tt ε ω θ d)

coh2-painting n p k      e D E q      Hq zero   Hr (s +1) ()
coh2-painting n p k      e D E zero   Hq (r +1) ()
coh2-painting n p zero   e D E (q +1) ()
coh2-painting n p (k +1) e P@(((D ∷ E₁) ∷ E₂) ∷ E₃) E
              (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d (l , c) = λ i j →
  Σ≡hex.Dep.hexP
    {M = λ x → GDom (painting n (p +1) k e D E₁ x)}
    (coh2-layer n p k e P q Hq r Hr s Hs ε ω θ d l)
    (coh2-painting n (p +1) k e P E q Hq r Hr s Hs ε ω θ (d , l) c) i j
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
