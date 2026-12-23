# The tower of groupoids

This module repeats the construction of [`Bonak.Truncations.νSet`](/Bonak/Truncations/νSet.lagda.md) with groupoids in place of sets. The storage of fillers, the indices and the implicit prefix length are as described there. The groupoid tower differs as follows.

- Frames, layers and paintings are groupoids, built with `gunit`, `gΣ` and `gΠ`.
- The layer coherence uses a hexagon of frame coherences, which truncation no longer provides. The hexagon is a member `coh2-frame` of the mutual block, with `coh2-layer` and `coh2-painting`. These 2-coherences are built like the coherences, with hexagons in place of paths.
- The painting 2-coherence at `s = 0` is the filler `cohLayerP-filler` of the layer coherence, as the painting coherence at `r = 0` is the filler of the transport in `restr-layer`.
- The only use of truncation is in `coh2-layer`. There `isGroupoid→Permutahedron` closes the dependent Moore path of hexagons in the groupoid of frames.
- The block is accepted with `--termination-depth=3`.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=3 #-}

module Bonak.Truncations.νGpd (arity : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open import Bonak.Lib.Truncation using (HGpd; gunit; gΣ; gΠ; GDom; isGroupoidDom)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Coherence.Hexagon
  using (Hexagon; HexagonP; hexagon; ΣHexagon; ΣHexagonP; ΠHexagonP;
         cohLayerP; cohLayerP-filler)
open import Bonak.Truncations.Coherence.Permutahedron
  using (module LayerCoherence)

HGpd₀ : Set₁
HGpd₀ = HGpd lzero
```

## Signatures

The prefix, fillers, frames, layers, paintings, restrictions and coherences have the signatures of `Bonak.Truncations.νSet`, with `HGpd₀` in place of `HSet₀`.

```agda
open Snoc public

Pre : ℕ → Set₁
Fil : {n : ℕ} → Pre n → Set₁

Pre zero = Unit*
Pre (suc n) = Snoc (Pre n) (Fil {n})

nil : Pre 0
nil = tt*

_∷_ : {n : ℕ} (D : Pre n) → Fil D → Pre (suc n)
D ∷ E = snoc D E

frame : {n : ℕ} (p k : ℕ) (D : Pre n) → HGpd₀
Fil D = (p : ℕ) → GDom (frame p 0 D) → HGpd₀

painting : {n : ℕ} (p k : ℕ) (D : Pre n) (E : Fil D)
           (d : GDom (frame p k D)) → HGpd₀

layer : {n : ℕ} (p k : ℕ) (D : Pre n)
        (d : GDom (frame p (k +1) D)) → HGpd₀

restr-frame : {n : ℕ} (p k : ℕ) (D : Pre (n +1))
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : GDom (frame p (k +1) D))
              → GDom (frame p k (D .pre))

restr-painting : {n : ℕ} (p k : ℕ) (D : Pre (n +1)) (E : Fil D)
                 (q : ℕ) .(Hq : q ≤ k) (ε : arity)
                 (d : GDom (frame p (k +1) D))
                 (c : GDom (painting p (k +1) D E d))
                 → GDom (painting p k (D .pre) (D .fil)
                           (restr-frame p k D q Hq ε d))

restr-layer : {n : ℕ} (p k : ℕ) (D : Pre (n +1))
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : GDom (frame p (k +2) D))
              (l : GDom (layer p (k +1) D d))
              → GDom (layer p k (D .pre)
                        (restr-frame p (k +1) D (q +1) Hq ε d))

coh-frame : {n : ℕ} (p k : ℕ) (D : Pre (n +2))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame p (k +2) D))
            → restr-frame p k (D .pre) q Hq ε
                (restr-frame p (k +1) D r (Hr ↕ ↑ Hq) ω d)
              ≡ restr-frame p k (D .pre) r (Hr ↕ Hq) ω
                  (restr-frame p (k +1) D (q +1) Hq ε d)

coh-painting : {n : ℕ} (p k : ℕ) (D : Pre (n +2)) (E : Fil D)
               (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
               (d : GDom (frame p (k +2) D))
               (c : GDom (painting p (k +2) D E d))
               → PathP (λ i → GDom (painting p k (D .pre .pre) (D .pre .fil)
                          (coh-frame p k D q Hq r Hr ε ω d i)))
                   (restr-painting p k (D .pre) (D .fil) q Hq ε _
                      (restr-painting p (k +1) D E r (Hr ↕ ↑ Hq) ω d c))
                   (restr-painting p k (D .pre) (D .fil) r (Hr ↕ Hq) ω _
                      (restr-painting p (k +1) D E (q +1) Hq ε d c))

coh-layer : {n : ℕ} (p k : ℕ) (D : Pre (n +2))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame p (k +3) D))
            (l : GDom (layer p (k +2) D d))
            → PathP (λ i → GDom (layer p k (D .pre .pre)
                       (coh-frame p (k +1) D (q +1) Hq (r +1) Hr ε ω d i)))
                (restr-layer p k (D .pre) q Hq ε _
                   (restr-layer p (k +1) D r (Hr ↕ ↑ Hq) ω d l))
                (restr-layer p k (D .pre) r (Hr ↕ Hq) ω _
                   (restr-layer p (k +1) D (q +1) Hq ε d l))
```

The three 2-coherences compare orders of restriction along faces `s ≤ r ≤ q ≤ k`. All six orders start over `D : Pre (n +3)` and end over `D .pre .pre .pre`.

The frame 2-coherence is a `Hexagon`. The restrictions along `q`, `r`, `s` act on the coherences for the pairs `(r, s)`, `(q, s)`, `(q, r)`, respectively. The three connecting paths evaluate the pairwise coherences after restriction along the remaining face. The layer and painting 2-coherences use `HexagonP` with the same argument order.

```agda
coh2-frame : {n : ℕ} (p k : ℕ) (D : Pre (n +3))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame p (k +3) D))
             → Hexagon
                 (restr-frame p k (D .pre .pre) q Hq ε)
                 (restr-frame p k (D .pre .pre) r (Hr ↕ Hq) ω)
                 (restr-frame p k (D .pre .pre) s (Hs ↕ Hr ↕ Hq) θ)
                 (coh-frame p (k +1) D r (Hr ↕ ↑ Hq) s Hs ω θ d)
                 (coh-frame p (k +1) D (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d)
                 (coh-frame p (k +1) D (q +1) Hq (r +1) Hr ε ω d)
                 (coh-frame p k (D .pre) q Hq r Hr ε ω
                   (restr-frame p (k +2) D s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d))
                 (coh-frame p k (D .pre) q Hq s (Hs ↕ Hr) ε θ
                   (restr-frame p (k +2) D (r +1) (Hr ↕ ↑ Hq) ω d))
                 (coh-frame p k (D .pre) r (Hr ↕ Hq) s Hs ω θ
                   (restr-frame p (k +2) D (q +2) Hq ε d))

coh2-painting : {n : ℕ} (p k : ℕ) (D : Pre (n +3)) (E : Fil D)
                (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
                (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
                (d : GDom (frame p (k +3) D))
                (c : GDom (painting p (k +3) D E d))
                → HexagonP
                    (λ x → GDom (painting p k (D .pre .pre .pre) (D .pre .pre .fil) x))
                    (restr-painting p k (D .pre .pre) (D .pre .fil) q Hq ε)
                    (restr-painting p k (D .pre .pre) (D .pre .fil) r (Hr ↕ Hq) ω)
                    (restr-painting p k (D .pre .pre) (D .pre .fil) s (Hs ↕ Hr ↕ Hq) θ)
                    (coh2-frame p k D q Hq r Hr s Hs ε ω θ d)
                    (coh-painting p (k +1) D E
                      r (Hr ↕ ↑ Hq) s Hs ω θ d c)
                    (coh-painting p (k +1) D E
                      (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d c)
                    (coh-painting p (k +1) D E
                      (q +1) Hq (r +1) Hr ε ω d c)
                    (coh-painting p k (D .pre) (D .fil) q Hq r Hr ε ω _
                      (restr-painting p (k +2) D E
                         s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d c))
                    (coh-painting p k (D .pre) (D .fil) q Hq s (Hs ↕ Hr) ε θ _
                      (restr-painting p (k +2) D E
                         (r +1) (Hr ↕ ↑ Hq) ω d c))
                    (coh-painting p k (D .pre) (D .fil) r (Hr ↕ Hq) s Hs ω θ _
                      (restr-painting p (k +2) D E (q +2) Hq ε d c))

coh2-layer : {n : ℕ} (p k : ℕ) (D : Pre (n +3))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame p (k +4) D))
             (l : GDom (layer p (k +3) D d))
             → HexagonP (λ x → GDom (layer p k (D .pre .pre .pre) x))
                 (restr-layer p k (D .pre .pre) q Hq ε)
                 (restr-layer p k (D .pre .pre) r (Hr ↕ Hq) ω)
                 (restr-layer p k (D .pre .pre) s (Hs ↕ Hr ↕ Hq) θ)
                 (coh2-frame p (k +1) D (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
                 (coh-layer p (k +1) D r (Hr ↕ ↑ Hq) s Hs ω θ d l)
                 (coh-layer p (k +1) D (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d l)
                 (coh-layer p (k +1) D (q +1) Hq (r +1) Hr ε ω d l)
                 (coh-layer p k (D .pre) q Hq r Hr ε ω _
                   (restr-layer p (k +2) D s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d l))
                 (coh-layer p k (D .pre) q Hq s (Hs ↕ Hr) ε θ _
                   (restr-layer p (k +2) D (r +1) (Hr ↕ ↑ Hq) ω d l))
                 (coh-layer p k (D .pre) r (Hr ↕ Hq) s Hs ω θ _
                   (restr-layer p (k +2) D (q +2) Hq ε d l))
```

## Definitions

```agda
frame zero k D = gunit
frame (p +1) k D =
  gΣ (frame p (k +1) D) (layer p k D)

painting p zero D E d = E p d
painting p (k +1) D E d =
  gΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))

layer {zero} p k _ d = gunit
layer {suc n} p k D d =
  gΠ arity (λ ε → painting p k (D .pre) (D .fil) (restr-frame p k D 0 tt ε d))

restr-frame zero k D q Hq ε d = tt
restr-frame (p +1) k D q Hq ε (d , l) =
  restr-frame p (k +1) D (q +1) Hq ε d ,
  restr-layer p k D q Hq ε d l

restr-painting p k D _ zero _ ε _ (l , _) = l ε
restr-painting p zero D E (q +1) ()
restr-painting p (k +1) D E (q +1) Hq ε d (l , c) =
  restr-layer p k D q Hq ε d l ,
  restr-painting (p +1) k D E q Hq ε (d , l) c

restr-layer {zero} p k _ q Hq ε d l = tt
restr-layer {suc n} p k D₂ q Hq ε d l ω =
  subst (λ x → GDom (painting p k (D₂ .pre .pre) (D₂ .pre .fil) x))
    (coh-frame p k D₂ q Hq 0 tt ε ω d)
    (restr-painting p k (D₂ .pre) (D₂ .fil) q Hq ε _ (l ω))
```

Binding interval variables on the right-hand side keeps Agda from checking the entire clause separately at every face.

```agda
coh-frame zero k D q Hq r Hr ε ω d = refl
coh-frame (p +1) k D q Hq r Hr ε ω (d , l) = λ i →
  coh-frame p (k +1) D (q +1) Hq (r +1) Hr ε ω d i ,
  coh-layer p k D q Hq r Hr ε ω d l i

coh-painting p k D₂ E q Hq zero Hr ε ω d (l , c) =
  subst-filler (λ x → GDom (painting p k (D₂ .pre .pre) (D₂ .pre .fil) x))
    (coh-frame p k D₂ q Hq 0 tt ε ω d)
    (restr-painting p k (D₂ .pre) (D₂ .fil) q Hq ε _ (l ω))
coh-painting p k D₂ E zero Hq (r +1) ()
coh-painting p zero D₂ E (q +1) ()
coh-painting p (k +1) D₂ E (q +1) Hq (r +1) Hr ε ω d (l , c) = λ i →
  coh-layer p k D₂ q Hq r Hr ε ω d l i ,
  coh-painting (p +1) k D₂ E q Hq r Hr ε ω (d , l) c i
```

The layer coherence takes its hexagon of frame coherences from `coh2-frame` at `s = 0`.

```agda
coh-layer {zero} p k _ q Hq r Hr ε ω d l = λ _ → tt
coh-layer {suc n} p k D₃ q Hq r Hr ε ω d l = funExtP λ θ →
  cohLayerP
    {P = λ x → GDom (painting p k (D₃ .pre .pre .pre) (D₃ .pre .pre .fil) x)}
    {S = restr-frame p k (D₃ .pre .pre) 0 tt θ}
    {F = restr-painting p k (D₃ .pre .pre) (D₃ .pre .fil) q Hq ε}
    {G = restr-painting p k (D₃ .pre .pre) (D₃ .pre .fil) r (Hr ↕ Hq) ω}
    (coh-painting p k (D₃ .pre) (D₃ .fil) q Hq r Hr ε ω _ (l θ))
    (coh2-frame p k D₃ q Hq r Hr 0 tt ε ω θ d)
```

At a successor layer, `coh2-frame` uses `ΣHexagon` to pair the frame hexagon with its layer lift. The successor case of `coh2-painting` uses `ΣHexagonP` to pair two lifts, the layer and the remaining painting.

```agda
coh2-frame zero k D₃ q Hq r Hr s Hs ε ω θ d =
  hexagon (λ _ _ → tt) (λ _ → tt) (λ _ _ → tt)
coh2-frame (p +1) k D₃ q Hq r Hr s Hs ε ω θ (d , l) =
  ΣHexagon
    {Fq = restr-layer p k (D₃ .pre .pre) q Hq ε}
    {Fr = restr-layer p k (D₃ .pre .pre) r (Hr ↕ Hq) ω}
    {Fs = restr-layer p k (D₃ .pre .pre) s (Hs ↕ Hr ↕ Hq) θ}
    (coh2-frame p (k +1) D₃ (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
    (coh2-layer p k D₃ q Hq r Hr s Hs ε ω θ d l)

coh2-painting p k D₃ E q Hq r Hr zero Hs ε ω θ d (l , c) =
  cohLayerP-filler
    {P = λ x → GDom (painting p k (D₃ .pre .pre .pre) (D₃ .pre .pre .fil) x)}
    {S = restr-frame p k (D₃ .pre .pre) 0 tt θ}
    {F = restr-painting p k (D₃ .pre .pre) (D₃ .pre .fil) q Hq ε}
    {G = restr-painting p k (D₃ .pre .pre) (D₃ .pre .fil) r (Hr ↕ Hq) ω}
    (coh-painting p k (D₃ .pre) (D₃ .fil) q Hq r Hr ε ω _ (l θ))
    (coh2-frame p k D₃ q Hq r Hr 0 tt ε ω θ d)

coh2-painting p k D₃ E q Hq zero Hr (s +1) ()
coh2-painting p k D₃ E zero Hq (r +1) ()
coh2-painting p zero D₃ E (q +1) ()
coh2-painting p (k +1) D₃ E (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d (l , c) =
  ΣHexagonP
    {P = λ x → GDom (layer p k (D₃ .pre .pre .pre) x)}
    {Fq = restr-layer p k (D₃ .pre .pre) q Hq ε}
    {Fr = restr-layer p k (D₃ .pre .pre) r (Hr ↕ Hq) ω}
    {Fs = restr-layer p k (D₃ .pre .pre) s (Hs ↕ Hr ↕ Hq) θ}
    {D = λ y → GDom (painting (p +1) k (D₃ .pre .pre .pre) (D₃ .pre .pre .fil) y)}
    {Gq = restr-painting (p +1) k (D₃ .pre .pre) (D₃ .pre .fil) q Hq ε}
    {Gr = restr-painting (p +1) k (D₃ .pre .pre) (D₃ .pre .fil) r (Hr ↕ Hq) ω}
    {Gs = restr-painting (p +1) k (D₃ .pre .pre) (D₃ .pre .fil) s (Hs ↕ Hr ↕ Hq) θ}
    (coh2-layer p k D₃ q Hq r Hr s Hs ε ω θ d l)
    (coh2-painting (p +1) k D₃ E q Hq r Hr s Hs ε ω θ (d , l) c)
```

At each label, `coh2-layer` follows the same pattern as `coh-layer`. Each `.pre` drops one filler from the prefix. The module `Layer` fixes the boundary of the frame permutahedron. Its six lateral hexagons follow the same order as the edges in `Hexagon`. The first three arguments from `upperHex` supply the sides along `l`, `r`, `z`. The three from `lowerHex` supply the sides along `k`, `u`, `v`. The recursive painting 2-coherence and the frame permutahedron give the pointwise lift `coh2LayerP`. The three pointwise restrictions `at-q`, `at-r`, `at-s` assemble into the layer restrictions by definition. Thus `ΠHexagonP` gives the hexagon of layers.

```agda
coh2-layer {zero} p k _ q Hq r Hr s Hs ε ω θ d l =
  hexagon (λ _ _ → tt) (λ _ → tt) (λ _ _ → tt)
coh2-layer {suc n} p k D₄ q Hq r Hr s Hs ε ω θ d l =
  let
    lowerHex = coh2-frame p k (D₄ .pre)
    upperHex = coh2-frame p (k +1) D₄
    module Layer (θ' : arity) = LayerCoherence
      (restr-frame p k (D₄ .pre .pre .pre) 0 tt θ')
      (coh-frame p k (D₄ .pre .pre) q Hq 0 tt ε θ')
      (coh-frame p k (D₄ .pre .pre) r (Hr ↕ Hq) 0 tt ω θ')
      (coh-frame p k (D₄ .pre .pre) s (Hs ↕ Hr ↕ Hq) 0 tt θ θ')
      (upperHex r (Hr ↕ ↑ Hq) s Hs 0 tt ω θ θ' d)
      (upperHex (q +1) Hq s (Hs ↕ ↑ Hr) 0 tt ε θ θ' d)
      (upperHex (q +1) Hq (r +1) Hr 0 tt ε ω θ' d)
      (lowerHex q Hq r Hr 0 tt ε ω θ' _)
      (lowerHex q Hq s (Hs ↕ Hr) 0 tt ε θ θ' _)
      (lowerHex r (Hr ↕ Hq) s Hs 0 tt ω θ θ' _)
      {P = λ x → GDom (painting p k (D₄ .pre .pre .pre .pre) (D₄ .pre .pre .pre .fil) x)}
      (upperHex (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
      (restr-painting p k (D₄ .pre .pre .pre) (D₄ .pre .pre .fil) q Hq ε)
      (restr-painting p k (D₄ .pre .pre .pre) (D₄ .pre .pre .fil) r (Hr ↕ Hq) ω)
      (restr-painting p k (D₄ .pre .pre .pre) (D₄ .pre .pre .fil) s (Hs ↕ Hr ↕ Hq) θ)
      (coh-painting p k (D₄ .pre .pre) (D₄ .pre .fil) q Hq r Hr ε ω)
      (coh-painting p k (D₄ .pre .pre) (D₄ .pre .fil) q Hq s (Hs ↕ Hr) ε θ)
      (coh-painting p k (D₄ .pre .pre) (D₄ .pre .fil) r (Hr ↕ Hq) s Hs ω θ)
  in ΠHexagonP
    {P = λ x t → GDom
       (painting p k (D₄ .pre .pre .pre .pre) (D₄ .pre .pre .pre .fil)
         (restr-frame p k (D₄ .pre .pre .pre) 0 tt t x))}
    {Q = restr-frame p (k +1) (D₄ .pre .pre) (q +1) Hq ε}
    {R = restr-frame p (k +1) (D₄ .pre .pre) (r +1) (Hr ↕ Hq) ω}
    {S = restr-frame p (k +1) (D₄ .pre .pre) (s +1) (Hs ↕ Hr ↕ Hq) θ}
    {Fq = λ y t → Layer.at-q t y}
    {Fr = λ y t → Layer.at-r t y}
    {Fs = λ y t → Layer.at-s t y}
    λ t → Layer.coh2LayerP t
      (coh2-painting p k (D₄ .pre) (D₄ .fil) q Hq r Hr s Hs ε ω θ _ (l t))
      (Layer.isGroupoid→Permutahedron t
        (isGroupoidDom (frame p k (D₄ .pre .pre .pre .pre))))
```

## The tower

The full frame, extension by the terminal family, finite prefixes and coinductive tower are defined as in `Bonak.Truncations.νSet`.

```agda
fullframe : {n : ℕ} (D : Pre n) → HGpd₀
fullframe {n} D = frame n 0 D

toFil : {n : ℕ} (D : Pre n) → (GDom (fullframe D) → HGpd₀) → Fil D
toFil {n} D = extendAt gunit n (λ p → GDom (frame p 0 D))

PreAt : ℕ → Set₁
toPre : (n : ℕ) → PreAt n → Pre n

PreAt zero    = Unit*
PreAt (suc n) = Σ (PreAt n) (λ D → GDom (fullframe (toPre n D)) → HGpd₀)

toPre zero    _ = nil
toPre (suc n) D = let P = toPre n (D .fst) in P ∷ toFil P (D .snd)

record νGpd→ (n : ℕ) (D : PreAt n) : Set₁ where
  coinductive
  constructor _∷ν_
  field
    this : GDom (fullframe (toPre n D)) → HGpd₀
    next : νGpd→ (n +1) (D , this)
open νGpd→ public

νGpds : Set₁
νGpds = νGpd→ 0 tt*
```
