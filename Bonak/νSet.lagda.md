# The tower of sets

A ν-set over a type `arity` of face labels is an infinite sequence of families of sets, the fillers. Each filler is indexed by the frames of its dimension, which collect the faces of a cell. The arity `⊤` gives augmented semi-simplicial sets and `Bool` gives semi-cubical sets.

## Design

A prefix stores only filler families. The types of frames, layers and paintings, their restrictions and the coherences of those restrictions are functions of the prefix. They are defined together with the prefix in one mutual block.

A frame at `p` and `k` collects the first `p` layers of a frame of dimension $p + k$. A painting supplies the remaining `k` layers and the final filler. Extending the frame by one layer changes the split from `p`, `k +1` to `p +1`, `k` and keeps the prefix fixed.

The internal operations take a prefix `D : Pre n` for any length `n`. Agda infers `n` from `D` independently of `p` and `k`, so both splits use the same prefix without any arithmetic conversions. The tower starts each full frame at `p = n` and `k = 0`. Taking a face removes one filler and lowers the dimension by one, preserving the agreement between length and dimension.

Bounds on face indices are relative, as in `q ≤ k` and `r ≤ q`. Since `suc q ≤ suc k` reduces to `q ≤ k`, a proof of a bound passes to the next level unchanged.

The coherences of layers and paintings are dependent paths over the frame coherence. For frames and paintings, a path in a Σ-type is a pair of paths, and the proof pairs the coherences of the components. A dependent path between functions is a function into dependent paths, so the layer coherence is proved at each label. There `restr-layer` transports a painting along a frame coherence, and `cohLayerP` relates the two transported paintings. It uses a hexagon of frame coherences, which `isSet→Hexagon` provides because frames form a set.

### Termination

Frames recurse on `p`, paintings on `k`, and layers remove the last filler of a nonempty prefix. The implicit length index exposes this decrease to the termination checker. A restriction takes the prefix of its result and one more filler, and a coherence takes two more fillers. Their types refer to frames over longer prefixes, so the checker must account for bounded increases in length. The block checks at `--termination-depth=2`.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=2 #-}

module Bonak.νSet (arity : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Coherence.Hexagon using (cohLayerP; isSet→Hexagon)

HSet₀ : Set₁
HSet₀ = HSet lzero
```

## Signatures

The constructor `D ∷ E` extends `D` by a filler `E : Fil D`. Internally, a filler gives a family over the full frames at every `p`, so a painting with no remaining layers can apply it directly.

```agda
data Pre : ℕ → Set₁
Fil : {n : ℕ} → Pre n → Set₁

data Pre where
  nil : Pre 0
  _∷_ : {n : ℕ} (D : Pre n) → Fil D → Pre (suc n)

frame : {n : ℕ} (p k : ℕ) (D : Pre n) → HSet₀
Fil D = (p : ℕ) → Dom (frame p 0 D) → HSet₀
```

A layer at `p` and `k` lies over a frame of dimension $p + k + 1$. A painting at the same indices lies over a frame of dimension $p + k$.

```agda
layer : {n : ℕ} (p k : ℕ) (D : Pre n)
        (d : Dom (frame p (k +1) D)) → HSet₀

painting : {n : ℕ} (p k : ℕ) (D : Pre n) (E : Fil D)
           (d : Dom (frame p k D)) → HSet₀
```

Restriction to face `q ≤ k` at label `ε` takes a frame over `D ∷ E₁` to one over `D`. For paintings, `E` supplies the source filler and `E₁` supplies the target filler.

```agda
restr-frame : {n : ℕ} (p k : ℕ)
              (D : Pre n) (E₁ : Fil D)
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : Dom (frame p (k +1) (D ∷ E₁)))
              → Dom (frame p k D)

restr-layer : {n : ℕ} (p k : ℕ)
              (D : Pre n) (E₁ : Fil D)
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : Dom (frame p (k +2) (D ∷ E₁)))
              (l : Dom (layer p (k +1) (D ∷ E₁) d))
              → Dom (layer p k D
                       (restr-frame p (k +1) D E₁ (q +1) Hq ε d))

restr-painting : {n : ℕ} (p k : ℕ)
                 (D : Pre n) (E₁ : Fil D) (E : Fil (D ∷ E₁))
                 (q : ℕ) .(Hq : q ≤ k) (ε : arity)
                 (d : Dom (frame p (k +1) (D ∷ E₁)))
                 (c : Dom (painting p (k +1) (D ∷ E₁) E d))
                 → Dom (painting p k D E₁
                          (restr-frame p k D E₁ q Hq ε d))
```

The three coherences state that the faces with indices `r ≤ q ≤ k` commute. Both orders take a point over `(D ∷ E₁) ∷ E₂` to one over `D`.

```agda
coh-frame : {n : ℕ} (p k : ℕ)
            (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : Dom (frame p (k +2) ((D ∷ E₁) ∷ E₂)))
            → restr-frame p k D E₁ q Hq ε
                (restr-frame p (k +1) (D ∷ E₁) E₂ r (Hr ↕ ↑ Hq) ω d)
              ≡ restr-frame p k D E₁ r (Hr ↕ Hq) ω
                  (restr-frame p (k +1) (D ∷ E₁) E₂ (q +1) Hq ε d)

coh-layer : {n : ℕ} (p k : ℕ)
            (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : Dom (frame p (k +3) ((D ∷ E₁) ∷ E₂)))
            (l : Dom (layer p (k +2) ((D ∷ E₁) ∷ E₂) d))
            → PathP (λ i → Dom (layer p k D
                       (coh-frame p (k +1) D E₁ E₂ (q +1) Hq (r +1) Hr ε ω d i)))
                (restr-layer p k D E₁ q Hq ε _
                   (restr-layer p (k +1) (D ∷ E₁) E₂ r (Hr ↕ ↑ Hq) ω d l))
                (restr-layer p k D E₁ r (Hr ↕ Hq) ω _
                   (restr-layer p (k +1) (D ∷ E₁) E₂ (q +1) Hq ε d l))

coh-painting : {n : ℕ} (p k : ℕ)
               (D : Pre n) (E₁ : Fil D) (E₂ : Fil (D ∷ E₁))
               (E : Fil ((D ∷ E₁) ∷ E₂))
               (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
               (d : Dom (frame p (k +2) ((D ∷ E₁) ∷ E₂)))
               (c : Dom (painting p (k +2) ((D ∷ E₁) ∷ E₂) E d))
               → PathP (λ i → Dom (painting p k D E₁
                          (coh-frame p k D E₁ E₂ q Hq r Hr ε ω d i)))
                   (restr-painting p k D E₁ E₂ q Hq ε _
                      (restr-painting p (k +1) (D ∷ E₁) E₂ E r (Hr ↕ ↑ Hq) ω d c))
                   (restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω _
                      (restr-painting p (k +1) (D ∷ E₁) E₂ E (q +1) Hq ε d c))
```

## Definitions

```agda
frame zero k D = hunit
frame (p +1) k D =
  hΣ (frame p (k +1) D) (layer p k D)
```

Over `D ∷ E`, a layer gives a painting of face zero for each label. Restricting a painting to that face returns `l ε` even for variable `p` and `k`. The internal definition also covers the empty prefix by taking the layer to be terminal. This case lies outside the tower, since a layer requires at least one dimension.

```agda
layer p k nil d = hunit
layer p k (D ∷ E) d =
  hΠ arity (λ ε → painting p k D E (restr-frame p k D E 0 tt ε d))

painting p zero D E d = E p d
painting p (k +1) D E d =
  hΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))

restr-frame zero k D E₁ q Hq ε d = tt
restr-frame (p +1) k D E₁ q Hq ε (d , l) =
  restr-frame p (k +1) D E₁ (q +1) Hq ε d ,
  restr-layer p k D E₁ q Hq ε d l

restr-layer p k nil E₁ q Hq ε d l = tt
restr-layer p k (D ∷ E₁) E₂ q Hq ε d l ω =
  subst (λ x → Dom (painting p k D E₁ x))
    (coh-frame p k D E₁ E₂ q Hq 0 tt ε ω d)
    (restr-painting p k D E₁ E₂ q Hq ε _ (l ω))

restr-painting p k D E₁ _ zero _ ε _ (l , _) = l ε
restr-painting p zero D E₁ E (q +1) ()
restr-painting p (k +1) D E₁ E (q +1) Hq ε d (l , c) =
  restr-layer p k D E₁ q Hq ε d l ,
  restr-painting (p +1) k D E₁ E q Hq ε (d , l) c

coh-frame zero k D E₁ E₂ q Hq r Hr ε ω d = refl
coh-frame (p +1) k D E₁ E₂ q Hq r Hr ε ω (d , l) = λ i →
  coh-frame p (k +1) D E₁ E₂ (q +1) Hq (r +1) Hr ε ω d i ,
  coh-layer p k D E₁ E₂ q Hq r Hr ε ω d l i
```

At each label `θ` the three maps are the restrictions along `q`, `r` and face zero. With these maps fixed, the expected path determines the edges of the hexagon.

```agda
coh-layer p k nil E₁ E₂ q Hq r Hr ε ω d l = λ _ → tt
coh-layer p k (D ∷ E₁) E₂ E₃ q Hq r Hr ε ω d l = funExtP λ θ →
  cohLayerP
    {P = λ x → Dom (painting p k D E₁ x)}
    {S = restr-frame p k D E₁ 0 tt θ}
    {F = restr-painting p k D E₁ E₂ q Hq ε}
    {G = restr-painting p k D E₁ E₂ r (Hr ↕ Hq) ω}
    (coh-painting p k D E₁ E₂ E₃ q Hq r Hr ε ω _ (l θ))
    (isSet→Hexagon
       {Q = restr-frame p k D E₁ q Hq ε} {R = restr-frame p k D E₁ r (Hr ↕ Hq) ω}
       {S = restr-frame p k D E₁ 0 tt θ} (isSetDom (frame p k D)))
```

The painting coherence has two cases. At `r = 0` both sides reduce to the same restricted painting, transported on one side, and the coherence is the filler of the transport in `restr-layer`. For positive `q` and `r`, the proof pairs the layer coherence with the painting coherence at the next layer. The pair lies over the frame coherence because the corresponding clause of `coh-frame` unfolds to a pair with the same first component.

```agda
coh-painting p k D E₁ E₂ E q Hq zero Hr ε ω d (l , c) =
  subst-filler (λ x → Dom (painting p k D E₁ x))
    (coh-frame p k D E₁ E₂ q Hq 0 tt ε ω d)
    (restr-painting p k D E₁ E₂ q Hq ε _ (l ω))
coh-painting p k D E₁ E₂ E zero Hq (r +1) ()
coh-painting p zero D E₁ E₂ E (q +1) ()
coh-painting p (k +1) D E₁ E₂ E (q +1) Hq (r +1) Hr ε ω d (l , c) = λ i →
  coh-layer p k D E₁ E₂ q Hq r Hr ε ω d l i ,
  coh-painting (p +1) k D E₁ E₂ E q Hq r Hr ε ω (d , l) c i
```

## The tower

The full frame uses all `n` layers of the prefix. A family over this frame determines an internal filler by taking the terminal family at every other index. At numeral indices `extendAt` computes this choice, so the family stored at its own index applies directly to the frame.

```agda
fullframe : {n : ℕ} (D : Pre n) → HSet₀
fullframe {n} D = frame n 0 D

toFil : {n : ℕ} (D : Pre n) → (Dom (fullframe D) → HSet₀) → Fil D
toFil {n} D = extendAt hunit n (λ p → Dom (frame p 0 D))
```

A finite prefix `PreAt n` stores each family only at its own dimension. The conversion `toPre` builds an internal prefix from projections. For a numeral `n` it exposes all the prefix constructors even when the families are variables.

```agda
PreAt : ℕ → Set₁
toPre : (n : ℕ) → PreAt n → Pre n

PreAt zero    = Unit*
PreAt (suc n) = Σ (PreAt n) (λ D → Dom (fullframe (toPre n D)) → HSet₀)

toPre zero    _ = nil
toPre (suc n) D = let P = toPre n (D .fst) in P ∷ toFil P (D .snd)
```

A ν-set extends a prefix by one filler after another, without end. `νSets` starts from the empty prefix.

```agda
record νSet→ (n : ℕ) (D : PreAt n) : Set₁ where
  coinductive
  constructor _∷ν_
  field
    this : Dom (fullframe (toPre n D)) → HSet₀
    next : νSet→ (n +1) (D , this)
open νSet→ public

νSets : Set₁
νSets = νSet→ 0 tt*
```
