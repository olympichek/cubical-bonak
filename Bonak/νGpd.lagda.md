# The tower of groupoids

This module repeats the construction of [`Bonak.νSet`](/Bonak/νSet.lagda.md) with groupoids in place of sets. The storage of fillers, the indices and the implicit prefix length are as described there. The groupoid tower differs as follows.

- Frames, layers and paintings are groupoids, built with `gunit`, `gΣ` and `gΠ`.
- The layer coherence uses a hexagon of frame coherences, which truncation no longer provides. The hexagon is a member `coh2-frame` of the mutual block, with `coh2-layer` and `coh2-painting`. These 2-coherences are built like the coherences, with hexagons in place of paths.
- The painting 2-coherence at `s = 0` is the filler `cohLayerP-filler` of the layer coherence, as the painting coherence at `r = 0` is the filler of the transport in `restr-layer`.
- The only use of truncation is in `coh2-layer`. There `isGroupoid→Permutahedron` closes the dependent Moore path of hexagons in the groupoid of frames.
- The block is accepted with `--termination-depth=3`.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=3 #-}

module Bonak.νGpd (arity : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Coherence.Hexagon
  using (Hexagon; HexagonP; hexagon; ΣHexagon; ΣHexagonP; ΠHexagonP;
         cohLayerP; cohLayerP-filler)
open import Bonak.Coherence.Permutahedron
  using (module LayerCoherence)

HGpd₀ : Set₁
HGpd₀ = HGpd lzero
```

## Signatures

The prefix, fillers, frames, layers, paintings, restrictions and coherences have the signatures of `Bonak.νSet`, with `HGpd₀` in place of `HSet₀`.

```agda
data Pre : ℕ → Set₁
Fil : {n : ℕ} → Pre n → Set₁

data Pre where
  nil : Pre 0
  _∷_ : {n : ℕ} (D : Pre n) → Fil D → Pre (suc n)

frame : {n : ℕ} (p k : ℕ) (D : Pre n) → HGpd₀
Fil D = (p : ℕ) → GDom (frame p 0 D) → HGpd₀

layer : {n : ℕ} (p k : ℕ) (D : Pre n)
        (d : GDom (frame p (k +1) D)) → HGpd₀

painting : {n : ℕ} (p k : ℕ) (D : Pre n) (E : Fil D)
           (d : GDom (frame p k D)) → HGpd₀

restr-frame : {n : ℕ} (p k : ℕ)
              (D : Pre n) (E₁ : Fil D)
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : GDom (frame p (k +1) (D ∷ E₁)))
              → GDom (frame p k D)

restr-layer : {n : ℕ} (p k : ℕ)
              (D : Pre n) (E₁ : Fil D)
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : GDom (frame p (k +2) (D ∷ E₁)))
              (l : GDom (layer p (k +1) (D ∷ E₁) d))
              → GDom (layer p k D
                        (restr-frame p (k +1) D E₁ (q +1) Hq ε d))

restr-painting : {n : ℕ} (p k : ℕ)
                 (D : Pre n) (E₁ : Fil D) (E : Fil (D ∷ E₁))
                 (q : ℕ) .(Hq : q ≤ k) (ε : arity)
                 (d : GDom (frame p (k +1) (D ∷ E₁)))
                 (c : GDom (painting p (k +1) (D ∷ E₁) E d))
                 → GDom (painting p k D E₁
                           (restr-frame p k D E₁ q Hq ε d))

coh-frame : {n : ℕ} (p k : ℕ)
            (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame p (k +2) ((D ∷ E₁) ∷ E₂)))
            → restr-frame p k D E₁ q Hq ε
                (restr-frame p (k +1) (D ∷ E₁) E₂ r (Hr ↕ ↑ Hq) ω d)
              ≡ restr-frame p k D E₁ r (Hr ↕ Hq) ω
                  (restr-frame p (k +1) (D ∷ E₁) E₂ (q +1) Hq ε d)

coh-layer : {n : ℕ} (p k : ℕ)
            (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : GDom (frame p (k +3) ((D ∷ E₁) ∷ E₂)))
            (l : GDom (layer p (k +2) ((D ∷ E₁) ∷ E₂) d))
            → PathP (λ i → GDom (layer p k D
                       (coh-frame p (k +1) D E₁ E₂ (q +1) Hq (r +1) Hr ε ω d i)))
                (restr-layer p k D E₁ q Hq ε _
                   (restr-layer p (k +1) (D ∷ E₁) E₂ r (Hr ↕ ↑ Hq) ω d l))
                (restr-layer p k D E₁ r (Hr ↕ Hq) ω _
                   (restr-layer p (k +1) (D ∷ E₁) E₂ (q +1) Hq ε d l))

coh-painting : {n : ℕ} (p k : ℕ)
               (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁))
               (E : Fil ((D ∷ E₁) ∷ E₂))
               (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
               (d : GDom (frame p (k +2) ((D ∷ E₁) ∷ E₂)))
               (c : GDom (painting p (k +2) ((D ∷ E₁) ∷ E₂) E d))
               → PathP (λ i → GDom (painting p k D E₁
                          (coh-frame p k D E₁ E₂ q Hq r Hr ε ω d i)))
                   (restr-painting p k D E₁ E₂ q Hq ε _
                      (restr-painting p (k +1) (D ∷ E₁) E₂ E r (Hr ↕ ↑ Hq) ω d c))
                   (restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω _
                      (restr-painting p (k +1) (D ∷ E₁) E₂ E (q +1) Hq ε d c))
```

The three 2-coherences concern three faces with indices `s ≤ r ≤ q ≤ k`. The source prefix extends `D` by three fillers.

The frame 2-coherence is a `Hexagon`. The restrictions along `q`, `r`, `s` act on the coherences for the pairs `(r, s)`, `(q, s)`, `(q, r)`, respectively. The three connecting paths evaluate the pairwise coherences after restriction along the remaining face. The layer and painting 2-coherences use `HexagonP` with the same argument order.

```agda
coh2-frame : {n : ℕ} (p k : ℕ)
             (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁)) (E₃ : Fil ((D ∷ E₁) ∷ E₂))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame p (k +3) (((D ∷ E₁) ∷ E₂) ∷ E₃)))
             → Hexagon
                 (restr-frame p k D E₁ q Hq ε)
                 (restr-frame p k D E₁ r (Hr ↕ Hq) ω)
                 (restr-frame p k D E₁ s (Hs ↕ Hr ↕ Hq) θ)
                 (coh-frame p (k +1) (D ∷ E₁) E₂ E₃ r (Hr ↕ ↑ Hq) s Hs ω θ d)
                 (coh-frame p (k +1) (D ∷ E₁) E₂ E₃ (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d)
                 (coh-frame p (k +1) (D ∷ E₁) E₂ E₃ (q +1) Hq (r +1) Hr ε ω d)
                 (coh-frame p k D E₁ E₂ q Hq r Hr ε ω
                   (restr-frame p (k +2) ((D ∷ E₁) ∷ E₂) E₃ s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d))
                 (coh-frame p k D E₁ E₂ q Hq s (Hs ↕ Hr) ε θ
                   (restr-frame p (k +2) ((D ∷ E₁) ∷ E₂) E₃ (r +1) (Hr ↕ ↑ Hq) ω d))
                 (coh-frame p k D E₁ E₂ r (Hr ↕ Hq) s Hs ω θ
                   (restr-frame p (k +2) ((D ∷ E₁) ∷ E₂) E₃ (q +2) Hq ε d))

coh2-layer : {n : ℕ} (p k : ℕ)
             (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁)) (E₃ : Fil ((D ∷ E₁) ∷ E₂))
             (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
             (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
             (d : GDom (frame p (k +4) (((D ∷ E₁) ∷ E₂) ∷ E₃)))
             (l : GDom (layer p (k +3) (((D ∷ E₁) ∷ E₂) ∷ E₃) d))
             → HexagonP (λ x → GDom (layer p k D x))
                 (restr-layer p k D E₁ q Hq ε)
                 (restr-layer p k D E₁ r (Hr ↕ Hq) ω)
                 (restr-layer p k D E₁ s (Hs ↕ Hr ↕ Hq) θ)
                 (coh2-frame p (k +1) D E₁ E₂ E₃ (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
                 (coh-layer p (k +1) (D ∷ E₁) E₂ E₃ r (Hr ↕ ↑ Hq) s Hs ω θ d l)
                 (coh-layer p (k +1) (D ∷ E₁) E₂ E₃ (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d l)
                 (coh-layer p (k +1) (D ∷ E₁) E₂ E₃ (q +1) Hq (r +1) Hr ε ω d l)
                 (coh-layer p k D E₁ E₂ q Hq r Hr ε ω _
                   (restr-layer p (k +2) ((D ∷ E₁) ∷ E₂) E₃ s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d l))
                 (coh-layer p k D E₁ E₂ q Hq s (Hs ↕ Hr) ε θ _
                   (restr-layer p (k +2) ((D ∷ E₁) ∷ E₂) E₃ (r +1) (Hr ↕ ↑ Hq) ω d l))
                 (coh-layer p k D E₁ E₂ r (Hr ↕ Hq) s Hs ω θ _
                   (restr-layer p (k +2) ((D ∷ E₁) ∷ E₂) E₃ (q +2) Hq ε d l))

coh2-painting : {n : ℕ} (p k : ℕ)
                (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁)) (E₃ : Fil ((D ∷ E₁) ∷ E₂))
                (E : Fil (((D ∷ E₁) ∷ E₂) ∷ E₃))
                (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
                (s : ℕ) .(Hs : s ≤ r) (ε ω θ : arity)
                (d : GDom (frame p (k +3) (((D ∷ E₁) ∷ E₂) ∷ E₃)))
                (c : GDom (painting p (k +3) (((D ∷ E₁) ∷ E₂) ∷ E₃) E d))
                → HexagonP (λ x → GDom (painting p k D E₁ x))
                    (restr-painting p k D E₁ E₂ q Hq ε)
                    (restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω)
                    (restr-painting p k D E₁ E₂ s (Hs ↕ Hr ↕ Hq) θ)
                    (coh2-frame p k D E₁ E₂ E₃ q Hq r Hr s Hs ε ω θ d)
                    (coh-painting p (k +1) (D ∷ E₁) E₂ E₃ E
                      r (Hr ↕ ↑ Hq) s Hs ω θ d c)
                    (coh-painting p (k +1) (D ∷ E₁) E₂ E₃ E
                      (q +1) Hq s (Hs ↕ ↑ Hr) ε θ d c)
                    (coh-painting p (k +1) (D ∷ E₁) E₂ E₃ E
                      (q +1) Hq (r +1) Hr ε ω d c)
                    (coh-painting p k D E₁ E₂ E₃ q Hq r Hr ε ω _
                      (restr-painting p (k +2) ((D ∷ E₁) ∷ E₂) E₃ E
                         s (Hs ↕ Hr ↕ ↑ ↑ Hq) θ d c))
                    (coh-painting p k D E₁ E₂ E₃ q Hq s (Hs ↕ Hr) ε θ _
                      (restr-painting p (k +2) ((D ∷ E₁) ∷ E₂) E₃ E
                         (r +1) (Hr ↕ ↑ Hq) ω d c))
                    (coh-painting p k D E₁ E₂ E₃ r (Hr ↕ Hq) s Hs ω θ _
                      (restr-painting p (k +2) ((D ∷ E₁) ∷ E₂) E₃ E (q +2) Hq ε d c))
```

## Definitions

```agda
frame zero k D = gunit
frame (p +1) k D =
  gΣ (frame p (k +1) D) (layer p k D)

layer p k nil d = gunit
layer p k (D ∷ E) d =
  gΠ arity (λ ε → painting p k D E (restr-frame p k D E 0 tt ε d))

painting p zero D E d = E p d
painting p (k +1) D E d =
  gΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))

restr-frame zero k D E₁ q Hq ε d = tt
restr-frame (p +1) k D E₁ q Hq ε (d , l) =
  restr-frame p (k +1) D E₁ (q +1) Hq ε d ,
  restr-layer p k D E₁ q Hq ε d l

restr-layer p k nil E₁ q Hq ε d l = tt
restr-layer p k (D ∷ E₁) E₂ q Hq ε d l ω =
  subst (λ x → GDom (painting p k D E₁ x))
    (coh-frame p k D E₁ E₂ q Hq 0 tt ε ω d)
    (restr-painting p k D E₁ E₂ q Hq ε _ (l ω))

restr-painting p k D E₁ _ zero _ ε _ (l , _) = l ε
restr-painting p zero D E₁ E (q +1) ()
restr-painting p (k +1) D E₁ E (q +1) Hq ε d (l , c) =
  restr-layer p k D E₁ q Hq ε d l ,
  restr-painting (p +1) k D E₁ E q Hq ε (d , l) c
```

Binding interval variables on the right-hand side keeps Agda from checking the entire clause separately at every face.

```agda
coh-frame zero k D E₁ E₂ q Hq r Hr ε ω d = refl
coh-frame (p +1) k D E₁ E₂ q Hq r Hr ε ω (d , l) = λ i →
  coh-frame p (k +1) D E₁ E₂ (q +1) Hq (r +1) Hr ε ω d i ,
  coh-layer p k D E₁ E₂ q Hq r Hr ε ω d l i
```

The layer coherence takes its hexagon of frame coherences from `coh2-frame` at `s = 0`.

```agda
coh-layer p k nil E₁ E₂ q Hq r Hr ε ω d l = λ _ → tt
coh-layer p k (D ∷ E₁) E₂ E₃ q Hq r Hr ε ω d l = funExtP λ θ →
  cohLayerP
    {P = λ x → GDom (painting p k D E₁ x)}
    {S = restr-frame p k D E₁ 0 tt θ}
    {F = restr-painting p k D E₁ E₂ q Hq ε}
    {G = restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω}
    (coh-painting p k D E₁ E₂ E₃ q Hq r Hr ε ω _ (l θ))
    (coh2-frame p k D E₁ E₂ E₃ q Hq r Hr 0 tt ε ω θ d)

coh-painting p k D E₁ E₂ E q Hq zero Hr ε ω d (l , c) =
  subst-filler (λ x → GDom (painting p k D E₁ x))
    (coh-frame p k D E₁ E₂ q Hq 0 tt ε ω d)
    (restr-painting p k D E₁ E₂ q Hq ε _ (l ω))
coh-painting p k D E₁ E₂ E zero Hq (r +1) ()
coh-painting p zero D E₁ E₂ E (q +1) ()
coh-painting p (k +1) D E₁ E₂ E (q +1) Hq (r +1) Hr ε ω d (l , c) = λ i →
  coh-layer p k D E₁ E₂ q Hq r Hr ε ω d l i ,
  coh-painting (p +1) k D E₁ E₂ E q Hq r Hr ε ω (d , l) c i
```

At a successor layer, `coh2-frame` uses `ΣHexagon` to pair the frame hexagon with its layer lift. The successor case of `coh2-painting` uses `ΣHexagonP` to pair two lifts, the layer and the remaining painting.

```agda
coh2-frame zero k D E₁ E₂ E₃ q Hq r Hr s Hs ε ω θ d =
  hexagon (λ _ _ → tt) (λ _ → tt) (λ _ _ → tt)
coh2-frame (p +1) k D E₁ E₂ E₃ q Hq r Hr s Hs ε ω θ (d , l) =
  ΣHexagon
    {Fq = restr-layer p k D E₁ q Hq ε}
    {Fr = restr-layer p k D E₁ r (Hr ↕ Hq) ω}
    {Fs = restr-layer p k D E₁ s (Hs ↕ Hr ↕ Hq) θ}
    (coh2-frame p (k +1) D E₁ E₂ E₃ (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
    (coh2-layer p k D E₁ E₂ E₃ q Hq r Hr s Hs ε ω θ d l)
```

At each label, `coh2-layer` follows the same pattern as `coh-layer`. The module `Layer` fixes the boundary of the frame permutahedron. Its six lateral hexagons follow the same order as the edges in `Hexagon`. The first three arguments from `upperHex` supply the sides along `l`, `r`, `z`. The three from `lowerHex` supply the sides along `k`, `u`, `v`. The recursive painting 2-coherence and the frame permutahedron give the pointwise lift `coh2LayerP`. The three pointwise restrictions `at-q`, `at-r`, `at-s` assemble into the layer restrictions by definition. Thus `ΠHexagonP` gives the hexagon of layers.

```agda
coh2-layer p k nil E₁ E₂ E₃ q Hq r Hr s Hs ε ω θ d l =
  hexagon (λ _ _ → tt) (λ _ → tt) (λ _ _ → tt)
coh2-layer p k (D ∷ E₁) E₂ E₃ E₄ q Hq r Hr s Hs ε ω θ d l =
  let
    lowerHex = coh2-frame p k D E₁ E₂ E₃
    upperHex = coh2-frame p (k +1) (D ∷ E₁) E₂ E₃ E₄
    module Layer (θ' : arity) = LayerCoherence (restr-frame p k D E₁ 0 tt θ')
      (coh-frame p k D E₁ E₂ q Hq 0 tt ε θ')
      (coh-frame p k D E₁ E₂ r (Hr ↕ Hq) 0 tt ω θ')
      (coh-frame p k D E₁ E₂ s (Hs ↕ Hr ↕ Hq) 0 tt θ θ')
      (upperHex r (Hr ↕ ↑ Hq) s Hs 0 tt ω θ θ' d)
      (upperHex (q +1) Hq s (Hs ↕ ↑ Hr) 0 tt ε θ θ' d)
      (upperHex (q +1) Hq (r +1) Hr 0 tt ε ω θ' d)
      (lowerHex q Hq r Hr 0 tt ε ω θ' _)
      (lowerHex q Hq s (Hs ↕ Hr) 0 tt ε θ θ' _)
      (lowerHex r (Hr ↕ Hq) s Hs 0 tt ω θ θ' _)
      {P = λ x → GDom (painting p k D E₁ x)}
      (upperHex (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d)
      (restr-painting p k D E₁ E₂ q Hq ε)
      (restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω)
      (restr-painting p k D E₁ E₂ s (Hs ↕ Hr ↕ Hq) θ)
      (coh-painting p k D E₁ E₂ E₃ q Hq r Hr ε ω)
      (coh-painting p k D E₁ E₂ E₃ q Hq s (Hs ↕ Hr) ε θ)
      (coh-painting p k D E₁ E₂ E₃ r (Hr ↕ Hq) s Hs ω θ)
  in ΠHexagonP
    {P = λ x t → GDom (painting p k D E₁ (restr-frame p k D E₁ 0 tt t x))}
    {Q = restr-frame p (k +1) (D ∷ E₁) E₂ (q +1) Hq ε}
    {R = restr-frame p (k +1) (D ∷ E₁) E₂ (r +1) (Hr ↕ Hq) ω}
    {S = restr-frame p (k +1) (D ∷ E₁) E₂ (s +1) (Hs ↕ Hr ↕ Hq) θ}
    {Fq = λ y t → Layer.at-q t y}
    {Fr = λ y t → Layer.at-r t y}
    {Fs = λ y t → Layer.at-s t y}
    λ t → Layer.coh2LayerP t
      (coh2-painting p k D E₁ E₂ E₃ E₄ q Hq r Hr s Hs ε ω θ _ (l t))
      (Layer.isGroupoid→Permutahedron t (isGroupoidDom (frame p k D)))

coh2-painting p k D E₁ E₂ E₃ E q Hq r Hr zero Hs ε ω θ d (l , c) =
  cohLayerP-filler
    {P = λ x → GDom (painting p k D E₁ x)}
    {S = restr-frame p k D E₁ 0 tt θ}
    {F = restr-painting p k D E₁ E₂ q Hq ε}
    {G = restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω}
    (coh-painting p k D E₁ E₂ E₃ q Hq r Hr ε ω _ (l θ))
    (coh2-frame p k D E₁ E₂ E₃ q Hq r Hr 0 tt ε ω θ d)

coh2-painting p k D E₁ E₂ E₃ E q Hq zero Hr (s +1) ()
coh2-painting p k D E₁ E₂ E₃ E zero Hq (r +1) ()
coh2-painting p zero D E₁ E₂ E₃ E (q +1) ()
coh2-painting p (k +1) D E₁ E₂ E₃ E
              (q +1) Hq (r +1) Hr (s +1) Hs ε ω θ d (l , c) =
  ΣHexagonP
    {P = λ x → GDom (layer p k D x)}
    {Fq = restr-layer p k D E₁ q Hq ε}
    {Fr = restr-layer p k D E₁ r (Hr ↕ Hq) ω}
    {Fs = restr-layer p k D E₁ s (Hs ↕ Hr ↕ Hq) θ}
    {D = λ y → GDom (painting (p +1) k D E₁ y)}
    {Gq = restr-painting (p +1) k D E₁ E₂ q Hq ε}
    {Gr = restr-painting (p +1) k D E₁ E₂ r (Hr ↕ Hq) ω}
    {Gs = restr-painting (p +1) k D E₁ E₂ s (Hs ↕ Hr ↕ Hq) θ}
    (coh2-layer p k D E₁ E₂ E₃ q Hq r Hr s Hs ε ω θ d l)
    (coh2-painting (p +1) k D E₁ E₂ E₃ E q Hq r Hr s Hs ε ω θ (d , l) c)
```

## The tower

The full frame, extension by the terminal family, finite prefixes and coinductive tower are defined as in `Bonak.νSet`.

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
