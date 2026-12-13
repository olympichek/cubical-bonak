# The tower of sets

A ν-set over a type `arity` of face labels is an infinite sequence of families of sets, the fillers. Each filler is indexed by the frames of its dimension, which collect the faces of a cell. The arity `⊤` gives augmented semi-simplicial sets and `Bool` gives semi-cubical sets.

## Design

Only the fillers are stored. `Pre n` is the list of the first `n` of them. Frames, layers, paintings, their restrictions and the coherences of the restrictions are functions of this prefix, defined in one mutual block.

A frame has two indices `p` and `k`. The frame at `p` and `k` consists of the first `p` layers of a frame of dimension $p + k$, and a painting supplies the remaining `k` layers and the filler. The dimension appears only as the length of the prefix. Bounds on face indices are relative, as in `q ≤ k` and `r ≤ q`. Since `suc q ≤ suc k` reduces to `q ≤ k`, a proof of a bound passes to the next level unchanged.

Adding a layer to a frame increases `p` and decreases `k`, and the prefix stays the same. Its type `Pre (p + k)` must then agree definitionally at different splittings of its length. The rewrite rules of [`Bonak.Lib.NatRew`](Lib/NatRew.lagda.md) provide this.

The prefix is a record without η-equality. With η, a comparison of two prefixes would expand into a comparison of their fields, and conversion checking would repeat this work at every level of the prefix. The choice affects only performance. Without η, a clause that matches a prefix reduces only on a prefix in constructor form, so some clauses of the coherences match `D ∷ E` without using the components. The built-in Σ-type always has η, which is why the prefix has its own record `Snoc`.

A layer is a function on `arity`, so restriction to face zero is function application: at `q = 0`, `restr-painting` returns `l ε`. This reduction holds for variable `p` and `k`.

The coherences of layers and paintings are dependent paths over the frame coherence. For frames and paintings, a path in a Σ-type is a pair of paths, and the proof pairs the coherences of the components. A dependent path between functions is a function into dependent paths, so the layer coherence is proved at each label. There `restr-layer` transports a painting along a frame coherence, and `cohLayerP` relates the two transported paintings. It uses a square of frame coherences, which `isSet→Square` provides because frames form a set.

### Termination

Every definition of the block takes the dimension `n` as its first argument, with an irrelevant proof of `EqN n (p + k)`. The recursion decreases the length of the prefix, but the termination checker cannot read that length from the recursively defined type `Pre`. The argument `n` makes it a structural argument.

A definition has a single dimension variable, which is the lowest dimension in its type. The frames, layers and paintings of higher dimensions in the same type are at `n +1` and `n +2`. An independent variable for a higher dimension would not typecheck: a layer reduces only at a successor dimension, so the right-hand side of a clause has the dimensions that its patterns determine, and an independent variable is not convertible with them. Fillers are the exception. `Fil` quantifies over the dimension of the frame, so that `painting` applies a stored filler at `k = 0` without a coercion.

Because the types mention these higher dimensions, some calls in the block pass a dimension larger than the one their caller received, by a bounded number of successors. The block is accepted with `--termination-depth=2` and rejected at depth 1.

The proof of `EqN` has no computational content. Since `EqN (suc n) (suc m)` reduces to `EqN n m`, the same proof serves at every dimension in a type. It closes the clauses at dimension zero of the three definitions that match the dimension, `layer`, `restr-layer` and `coh-layer`. It also restricts a filler to frames of the right dimension, since at any other dimension it is a proof of `⊥`. Every other definition passes the dimension along as a determined term, so at a numeral dimension all dimension arguments reduce away.

```agda
{-# OPTIONS --rewriting --termination-depth=2 #-}

module Bonak.νSet (arity : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Coherence.Pasting using (subst-filler; isSet→Square)
open import Bonak.Coherence.Hexagon using (cohLayerP)
open import Bonak.Lib.NatRew

HSet₀ : Set₁
HSet₀ = HSet lzero
```

`Snoc` takes the types of its two fields as parameters, so it is declared outside the mutual block.

```agda
record Snoc (A : Set₁) (B : A → Set₁) : Set₁ where
  no-eta-equality; pattern
  constructor _∷_
  field
    pre : A
    fil : B pre
open Snoc public
```

## Signatures

Every definition takes its arguments in the same order: the dimension `n`, the indices `p` and `k`, the proof of `EqN`, the prefix, and then its own arguments. With the dimension in the same position everywhere, the termination checker compares it across all the calls of the block.

The three indices satisfy $n = p + k$, and each controls one recursion. Frames recurse on `p` and paintings on `k`. Layers recurse on `n`, removing the last filler of the prefix. A clause cannot match an index that is determined by the others, so all three are arguments.

`Pre n` is the type of prefixes of length `n`. `Fil p k D` is the type of families of sets over the frames at `p` and `k`, and a prefix is extended by such a family over the full frame, where `k = 0`.

```agda
Pre : ℕ → Set₁
Fil : (p k : ℕ) (D : Pre (p + k)) → Set₁

Pre zero   = Unit*
Pre (n +1) = Snoc (Pre n) (Fil n 0)

frame : (n p k : ℕ) .(e : EqN n (p + k)) (D : Pre (p + k)) → HSet₀
```

A filler assigns a set to a point of the frame, at any dimension `m` equal to $p + k$.

```agda
Fil p k D = (m : ℕ) .(f : EqN m (p + k)) → Dom (frame m p k f D) → HSet₀
```

A layer at `p` and `k` lies over a frame of dimension $p + k + 1$, and its dimension argument is that of the frame.

```agda
layer : (n p k : ℕ) .(e : EqN n (p + k +1)) (D : Pre (p + k +1))
        (d : Dom (frame n p (k +1) e D)) → HSet₀
```

A painting at `p` and `k` lies over a frame of dimension $p + k$, and its filler is the family `E`.

```agda
painting : (n p k : ℕ) .(e : EqN n (p + k)) (D : Pre (p + k))
           (E : Fil (p + k) 0 D)
           (d : Dom (frame n p k e D)) → HSet₀
```

The three restrictions take the face with index `q ≤ k` and label `ε`, from dimension $p + k + 1$ to dimension $p + k$. The dimension argument is that of the result.

```agda
restr-frame : (n p k : ℕ) .(e : EqN n (p + k))
              (D : Pre (p + k +1))
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : Dom (frame (n +1) p (k +1) e D))
              → Dom (frame n p k e (pre D))

restr-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
              (D : Pre (p + k +2))
              (q : ℕ) .(Hq : q ≤ k) (ε : arity)
              (d : Dom (frame (n +1) p (k +2) e D))
              (l : Dom (layer (n +1) p (k +1) e D d))
              → Dom (layer n p k e (pre D)
                       (restr-frame n p (k +1) e D (q +1) Hq ε d))

restr-painting : (n p k : ℕ) .(e : EqN n (p + k))
                 (D : Pre (p + k +1)) (E : Fil (p + k +1) 0 D)
                 (q : ℕ) .(Hq : q ≤ k) (ε : arity)
                 (d : Dom (frame (n +1) p (k +1) e D))
                 (c : Dom (painting (n +1) p (k +1) e D E d))
                 → Dom (painting n p k e (pre D) (fil D)
                          (restr-frame n p k e D q Hq ε d))
```

The three coherences state that the faces with indices `r ≤ q ≤ k` commute. The dimension argument is that of the result, two below the dimension of the point.

```agda
coh-frame : (n p k : ℕ) .(e : EqN n (p + k))
            (D : Pre (p + k +2))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : Dom (frame (n +2) p (k +2) e D))
            → restr-frame n p k e (pre D) q Hq ε
                (restr-frame (n +1) p (k +1) e D r
                   (le-trans r q (k +1) Hr (le-up q k Hq)) ω d)
              ≡ restr-frame n p k e (pre D) r (le-trans r q k Hr Hq) ω
                  (restr-frame (n +1) p (k +1) e D (q +1) Hq ε d)

coh-layer : (n p k : ℕ) .(e : EqN n (p + k +1))
            (D : Pre (p + k +3))
            (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
            (d : Dom (frame (n +2) p (k +3) e D))
            (l : Dom (layer (n +2) p (k +2) e D d))
            → PathP (λ i → Dom (layer n p k e (pre (pre D))
                       (coh-frame n p (k +1) e D (q +1) Hq (r +1) Hr ε ω d i)))
                (restr-layer n p k e (pre D) q Hq ε
                   (restr-frame (n +1) p (k +2) e D (r +1)
                      (le-trans r q (k +1) Hr (le-up q k Hq)) ω d)
                   (restr-layer (n +1) p (k +1) e D r
                      (le-trans r q (k +1) Hr (le-up q k Hq)) ω d l))
                (restr-layer n p k e (pre D) r (le-trans r q k Hr Hq) ω
                   (restr-frame (n +1) p (k +2) e D (q +2) Hq ε d)
                   (restr-layer (n +1) p (k +1) e D (q +1) Hq ε d l))

coh-painting : (n p k : ℕ) .(e : EqN n (p + k))
               (D : Pre (p + k +2))
               (E : Fil (p + k +2) 0 D)
               (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : arity)
               (d : Dom (frame (n +2) p (k +2) e D))
               (c : Dom (painting (n +2) p (k +2) e D E d))
               → PathP (λ i → Dom (painting n p k e (pre (pre D)) (fil (pre D))
                          (coh-frame n p k e D q Hq r Hr ε ω d i)))
                   (restr-painting n p k e (pre D) (fil D) q Hq ε
                      (restr-frame (n +1) p (k +1) e D r
                         (le-trans r q (k +1) Hr (le-up q k Hq)) ω d)
                      (restr-painting (n +1) p (k +1) e D E r
                         (le-trans r q (k +1) Hr (le-up q k Hq)) ω d c))
                   (restr-painting n p k e (pre D) (fil D) r
                      (le-trans r q k Hr Hq) ω
                      (restr-frame (n +1) p (k +1) e D (q +1) Hq ε d)
                      (restr-painting (n +1) p (k +1) e D E (q +1) Hq ε d c))
```

## Definitions

```agda
frame n zero   k e D = hunit
frame n (p +1) k e D =
  hΣ (frame n p (k +1) e D) (layer n p k e D)
```

A layer matches the prefix and the dimension together, because its paintings are one dimension lower.

```agda
layer zero   p k ()
layer (n +1) p k e (D ∷ E) d =
  hΠ arity (λ ε → painting n p k e D E
                    (restr-frame n p k e (D ∷ E) 0 tt ε d))

painting n p zero   e D E d = E n e d
painting n p (k +1) e D E d =
  hΣ (layer n p k e D d) (λ l → painting n (p +1) k e D E (d , l))

restr-frame n zero   k e D q Hq ε d       = tt
restr-frame n (p +1) k e D q Hq ε (d , l) =
  restr-frame n p (k +1) e D (q +1) Hq ε d ,
  restr-layer n p k e D q Hq ε d l

restr-layer zero   p k ()
restr-layer (n +1) p k e P@((D ∷ E₁) ∷ E₂) q Hq ε d l ω =
  subst (λ x → Dom (painting n p k e D E₁ x))
    (coh-frame n p k e P q Hq 0 tt ε ω d)
    (restr-painting n p k e (D ∷ E₁) E₂ q Hq ε
      (restr-frame (n +1) p (k +1) e P 0 tt ω d) (l ω))

restr-painting n p k      e (D ∷ E₁) E zero   Hq ε d (l , c) = l ε
restr-painting n p zero   e D        E (q +1) ()
restr-painting n p (k +1) e (D ∷ E₁) E (q +1) Hq ε d (l , c) =
  restr-layer n p k e (D ∷ E₁) q Hq ε d l ,
  restr-painting n (p +1) k e (D ∷ E₁) E q Hq ε (d , l) c

coh-frame n zero   k e D q Hq r Hr ε ω d       = refl
coh-frame n (p +1) k e D q Hq r Hr ε ω (d , l) = λ i →
  coh-frame n p (k +1) e D (q +1) Hq (r +1) Hr ε ω d i ,
  coh-layer n p k e D q Hq r Hr ε ω d l i
```

The layer coherence is proved at each label `θ`. Its two sides are the transported paintings of `restr-layer`. `cohLayerP` relates them, given the painting coherence and a square of frame coherences.

```agda
coh-layer zero   p k ()
coh-layer (n +1) p k e P₃@(P₂@(P₁@(D ∷ E₁) ∷ E₂) ∷ E₃)
          q Hq r Hr ε ω d l = λ i θ →
  let
    H₁ = le-trans r q (k +1) Hr (le-up q k Hq)
    H₂ = le-trans r q k Hr Hq
  in
  cohLayerP
    {P = λ x → Dom (painting n p k e D E₁ x)}
    {rf0 = restr-frame n p k e P₁ 0 tt θ}
    {F = restr-painting n p k e P₁ E₂ q Hq ε}
    {G = restr-painting n p k e P₁ E₂ r H₂ ω}
    {E1 = coh-frame (n +1) p (k +1) e P₃ (q +1) Hq (r +1) Hr ε ω d}
    {C2 = coh-frame (n +1) p (k +1) e P₃ r H₁ 0 tt ω θ d}
    {D2 = coh-frame (n +1) p (k +1) e P₃ (q +1) Hq 0 tt ε θ d}
    {C1 = coh-frame n p k e P₂ q Hq 0 tt ε θ
            (restr-frame (n +2) p (k +2) e P₃ (r +1) H₁ ω d)}
    {D1 = coh-frame n p k e P₂ r H₂ 0 tt ω θ
            (restr-frame (n +2) p (k +2) e P₃ (q +2) Hq ε d)}
    (coh-painting n p k e P₂ E₃ q Hq r Hr ε ω _ (l θ))
    (isSet→Square (isSetDom (frame n p k e D)) _ _ _ _) i
```

The painting coherence has two cases. At `r = 0` both sides reduce to the same restricted painting, transported on one side, and the coherence is the filler of the transport in `restr-layer`. This clause matches the prefix so that `restr-painting` reduces at face zero. For positive `q` and `r`, the proof pairs the layer coherence with the painting coherence at the next layer. The pair lies over the frame coherence because the corresponding clause of `coh-frame` unfolds to a pair with the same first component.

```agda
coh-painting n p k      e P@((D ∷ E₁) ∷ E₂) E q      Hq zero   Hr ε ω d (l , c) =
  subst-filler (λ x → Dom (painting n p k e D E₁ x))
    (coh-frame n p k e P q Hq 0 tt ε ω d)
    (restr-painting n p k e (D ∷ E₁) E₂ q Hq ε
      (restr-frame (n +1) p (k +1) e P 0 tt ω d) (l ω))
coh-painting n p k      e D                 E zero   Hq (r +1) ()
coh-painting n p zero   e D                 E (q +1) ()
coh-painting n p (k +1) e P@((D ∷ E₁) ∷ E₂) E (q +1) Hq (r +1) Hr ε ω d (l , c) = λ i →
  coh-layer n p k e P q Hq r Hr ε ω d l i ,
  coh-painting n (p +1) k e P E q Hq r Hr ε ω (d , l) c i
```

## The tower

The full frame over a prefix of length `n` has all `n` layers and dimension `n`.

```agda
fullframe : {n : ℕ} (D : Pre n) → HSet₀
fullframe {n} D = frame n n 0 (eqN-refl n) D
```

In `PreAt n`, each filler is a family over the full frames of its own dimension only. `PreAt` is a nested Σ-type, which has η, and `toPre` builds a prefix from projections. The image of a variable is then in constructor form, and the definitions of the block reduce on it. At a numeral `n`, `PreAt n` normalizes to the types of the `n` fillers over their unfolded frames.

```agda
PreAt : ℕ → Set₁
toPre : (n : ℕ) → PreAt n → Pre n

PreAt zero    = Unit*
PreAt (suc n) = Σ (PreAt n) (λ D → Dom (fullframe (toPre n D)) → HSet₀)

toPre zero    _ = tt*
toPre (suc n) D = toPre n (D .fst) ∷
  (λ m f d → D .snd (cast m n
    (λ m' g → Dom (frame m' n 0 g (toPre n (D .fst)))) f d))
```

A ν-set extends a prefix by one filler after another, without end. `νSets` starts from the empty prefix.

```agda
record νSet→ (n : ℕ) (D : Pre n) : Set₁ where
  coinductive
  constructor _∷ν_
  field
    this : Fil n 0 D
    next : νSet→ (n +1) (D ∷ this)
open νSet→ public

νSets : Set₁
νSets = νSet→ 0 tt*
```
