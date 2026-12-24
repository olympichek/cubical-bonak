# ν-types with explicit face identities

The type of face labels determines the shapes. Unit gives augmented semi-simplicial types, and two labels give semi-cubical types. The towers `νTypes` and `νhTypes` store the face identities used in the decomposition into frames, layers and paintings. Their definitions take no parametricity argument.

See [the coinductive tower](#the-coinductive-tower) for the observations and [the comparison theorem](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md#the-comparison-theorem) for the role of the Leibniz principle.

## Design

Frames, layers, paintings and their restrictions are defined in one mutual block, with the indices and the bounds of the [ν-set tower](/Bonak/Truncations/νSet.lagda.md#design). A layer is restricted by transport along the identity that exchanges two faces of a frame. For sets this identity is computed, because the hexagon needed to continue holds in every set. Arbitrary types have no such hexagon, so here the identity is stored.

The identities at one length form a sequence in `p`. The identity at `p +1` compares restrictions of frames with `p +1` layers, and these are defined using the identities below `p +1`. The sequence is therefore a [dependent stream](/Bonak/Lib/Coinduction.lagda.md#dependent-streams-of-choices) whose state at `p` consists of the first `p` identities. Every operation on frames at `p` takes this state as an argument.

A prefix has two parts. The store `S : Store n` holds one stream of identities for each length below `n`. The prefix `D : Pre T S` holds the filler families, for a type `T` of labels. A store mentions neither labels nor fillers, because each of its identities is one operation on all label types and all prefixes over the preceding stores. A family of unrelated pointwise choices would require a different uniqueness argument.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=2 #-}
module Bonak.Parametricity.νType where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open Snoc public
open import Bonak.Lib.LeProp
open import Bonak.Parametricity.Universe public
open import Bonak.Lib.Coinduction using (module Chain)
```

## Stored identities

`Past S p` consists of the first `p` identities at length `n`, and `coh-frame-type S p c` is the type of the next one.

```agda
Store : ℕ → Set₁
Past : {n : ℕ} → Store n → ℕ → Set₁
coh-frame-type : {n : ℕ} (S : Store n) (p : ℕ) → Past S p → Set₁

Past S zero = Unit*
Past S (p +1) = Σ (Past S p) (coh-frame-type S p)

module Identities {n : ℕ} (S : Store n) =
  Chain (Past S) tt* (coh-frame-type S) (λ p c a → c , a)

Choices : {n : ℕ} → Store n → Set₁
Choices S = Identities.Choices S

Store zero = Unit*
Store (suc n) = Σ (Store n) Choices
```

A stream `s` determines the first `p` identities and the next one at every `p`. By definition `past s (p +1)` is the pair of `past s p` and `coh-frame s p`.

```agda
past : {n : ℕ} {S : Store n} → Choices S → (p : ℕ) → Past S p
past {S = S} s p = fst (Identities.scan S s p)

coh-frame : {n : ℕ} {S : Store n} (s : Choices S) (p : ℕ)
            → coh-frame-type S p (past s p)
coh-frame {S = S} s p = Chain.Stream.choose (snd (Identities.scan S s p))
```

## Signatures

The fillers over `D : Pre T S` form a family over the full frames at every `p`, as in the ν-set tower. These frames use the identities at the length of `D`, so a prefix of length `suc n` consists of the stream `s` in its store, a prefix over `S` and fillers over that prefix.

```agda
Pre : (T : Set) {n : ℕ} → Store n → Set₁
Fil : {T : Set} {n : ℕ} {S : Store n} → Choices S → Pre T S → Set₁

Pre T {zero} S = Unit*
Pre T {suc n} (S , s) = Snoc (Pre T S) (Fil s)

frame : {T : Set} {n : ℕ} {S : Store n} (p k : ℕ) (c : Past S p) (D : Pre T S) → Set
Fil s D = (p : ℕ) → frame p 0 (past s p) D → Set

painting : {T : Set} {n : ℕ} {S : Store n} (p k : ℕ) (s : Choices S)
           (D : Pre T S) (E : Fil s D) (d : frame p k (past s p) D) → Set

layer : {T : Set} {n : ℕ} {S : Store n} (p k : ℕ) (c : Past S p)
        (D : Pre T S) (d : frame p (k +1) c D) → Set
```

Restricting a frame uses the identities `c` at the length of `D`. The resulting frame uses the stream `s` one length below. Restricting a layer also takes the identity `a` that follows `c`.

```agda
restr-frame : {T : Set} {n : ℕ} {S : Store n} {s : Choices S}
              (p k : ℕ) (c : Past (S , s) p) (D : Pre T (S , s))
              (q : ℕ) .(Hq : q ≤ k) (ε : T)
              (d : frame p (k +1) c D)
              → frame p k (past s p) (D .pre)

restr-painting : {T : Set} {n : ℕ} {S : Store n} {s : Choices S}
                 (p k : ℕ) (t : Choices (S , s)) (D : Pre T (S , s)) (E : Fil t D)
                 (q : ℕ) .(Hq : q ≤ k) (ε : T)
                 (d : frame p (k +1) (past t p) D)
                 (e : painting p (k +1) t D E d)
                 → painting p k s (D .pre) (D .fil)
                     (restr-frame p k (past t p) D q Hq ε d)

restr-layer : {T : Set} {n : ℕ} {S : Store n} {s : Choices S}
              (p k : ℕ) (c : Past (S , s) p) (a : coh-frame-type (S , s) p c)
              (D : Pre T (S , s)) (q : ℕ) .(Hq : q ≤ k) (ε : T)
              (d : frame p (k +2) c D)
              (l : layer p (k +1) c D d)
              → layer p k (past s p) (D .pre)
                  (restr-frame p (k +1) c D (q +1) Hq ε d)
```

The identity at `p` states that the faces with indices `r ≤ q ≤ k` commute. Two restrictions need a prefix of length at least two, so the identities at lengths zero and one are trivial.

```agda
coh-frame-type {zero} S p c = Unit*
coh-frame-type {suc zero} S p c = Unit*
coh-frame-type {suc (suc n)} ((S , s) , t) p c =
  (k q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
  (T : Set) (D : Pre T ((S , s) , t)) (ε ω : T) (d : frame p (k +2) c D) →
  restr-frame p k (past t p) (D .pre) q Hq ε
    (restr-frame p (k +1) c D r (Hr ↕ ↑ Hq) ω d)
  ≡ restr-frame p k (past t p) (D .pre) r (Hr ↕ Hq) ω
      (restr-frame p (k +1) c D (q +1) Hq ε d)
```

## Definitions

A frame at `p +1` splits its state into the identities used by the frame at `p` and the identity used to restrict the new layer.

```agda
frame zero k c D = ⊤
frame (p +1) k (c , a) D = Σ (frame p (k +1) c D) (layer p k c D)

painting p zero s D E d = E p d
painting p (k +1) s D E d =
  Σ (layer p k (past s p) D d) (λ l → painting (p +1) k s D E (d , l))

layer {n = zero} p k c D d = ⊤
layer {T} {suc n} {S , s} p k c D d =
  (ε : T) → painting p k s (D .pre) (D .fil) (restr-frame p k c D 0 tt ε d)

restr-frame zero k c D q Hq ε d = tt
restr-frame (p +1) k (c , a) D q Hq ε (d , l) =
  restr-frame p (k +1) c D (q +1) Hq ε d ,
  restr-layer p k c a D q Hq ε d l

restr-painting p k t D E zero Hq ε d (l , _) = l ε
restr-painting p zero t D E (q +1) ()
restr-painting p (k +1) t D E (q +1) Hq ε d (l , e) =
  restr-layer p k (past t p) (coh-frame t p) D q Hq ε d l ,
  restr-painting (p +1) k t D E q Hq ε (d , l) e
```

Restricting a layer uses the identity at `r = 0`.

```agda
restr-layer {n = zero} p k c a D q Hq ε d l = tt
restr-layer {n = suc n} {S , s} {t} p k c a D q Hq ε d l ω =
  subst (painting p k s (D .pre .pre) (D .pre .fil))
    (a k q Hq 0 tt _ D ε ω d)
    (restr-painting p k t (D .pre) (D .fil) q Hq ε _ (l ω))
```

## The coinductive tower

A finite prefix `PreAt n` stores for each step a filler family of type `FilAt n d`, over the full frames only, and a stream of type `CohAt n d`. The stream supplies the identities at length `suc n`, which the next step uses. The functions `store` and `current` collect the streams of the preceding steps and the stream at length `n`, and `toPre` decodes the filler families. At length zero the identities are trivial. The first entry of `PreAt` after the empty prefix gives the augmentation in the one-label case.

```agda
module Tower (T : Set) (V : Universe) where
  PreAt : ℕ → Set₁
  store : ∀ n → PreAt n → Store n
  current : ∀ n (d : PreAt n) → Choices (store n d)
  toPre : ∀ n (d : PreAt n) → Pre T (store n d)

  fullframe : ∀ n → PreAt n → Set
  fullframe n d = frame n 0 (past (current n d) n) (toPre n d)

  FilAt : ∀ n → PreAt n → Set₁
  FilAt n d = fullframe n d → Code V

  CohAt : ∀ n → PreAt n → Set₁
  CohAt n d = Choices (store n d , current n d)

  PreAt zero = Unit*
  PreAt (suc n) = Σ[ d ∈ PreAt n ] (FilAt n d × CohAt n d)

  store zero d = tt*
  store (suc n) (d , E , t) = store n d , current n d

  current zero d = Identities.fill tt* (λ _ _ → tt*) 0 tt*
  current (suc n) (d , E , t) = t

  toFil : ∀ n d → FilAt n d → Fil (current n d) (toPre n d)
  toFil n d E = extendAt ⊤ n (λ p → frame p 0 (past (current n d) p) (toPre n d))
    (λ x → El V (E x))

  toPre zero d = tt*
  toPre (suc n) (d , E , t) = snoc (toPre n d) (toFil n d E)
```

The field `this` supplies the next filler family and `coh` supplies the next stream of face identities.

```agda
  record ν→ (n : ℕ) (d : PreAt n) : Set₁ where
    coinductive
    constructor extend
    field
      this : FilAt n d
      coh : CohAt n d
      next : ν→ (suc n) (d , this , coh)
  open ν→ public

  νTypes : Set₁
  νTypes = ν→ 0 tt*
```

## Closure of the boundaries

Given unit and products indexed by the type of labels, [closure under dependent sums](/Bonak/Parametricity/Universe.lagda.md) propagates from fillers to all partial frames, layers and paintings. The proof works for arbitrary stored identities.

```agda
  module Formation (closed : BoundaryClosure T V) where
    private
      extension : (n : ℕ) (A : ℕ → Set) (E : A n → Code V) (p : ℕ) (x : A p) →
        Contains V (extendAt ⊤ n A (λ z → El V (E z)) p x)
      extension zero A E zero x = E x , refl
      extension zero A E (suc p) x = unit closed
      extension (suc n) A E zero x = unit closed
      extension (suc n) A E (suc p) x = extension n (λ k → A (suc k)) E p x

    frame-in : ∀ n p k d →
      Contains V (frame p k (past (current n d) p) (toPre n d))
    layer-in : ∀ n p k d x →
      Contains V (layer p k (past (current n d) p) (toPre n d) x)
    painting-in : ∀ n p k d E x →
      Contains V (painting p k (current n d) (toPre n d) (toFil n d E) x)

    frame-in n zero k d = unit closed
    frame-in n (suc p) k d =
      sum V {B = layer p k (past (current n d) p) (toPre n d)}
        (frame-in n p (suc k) d) (layer-in n p k d)

    layer-in zero p k d x = unit closed
    layer-in (suc n) p k (d , E , t) x =
      product closed λ ε → painting-in n p k d E _

    painting-in n p zero d E x =
      extension n (λ j → frame j 0 (past (current n d) j) (toPre n d)) E p x
    painting-in n p (suc k) d E x =
      sum V {B = λ l → painting (suc p) k (current n d) (toPre n d) (toFil n d E) (x , l)}
        (layer-in n p k d x) (λ l → painting-in n (suc p) k d E (x , l))

    fullframe-in : ∀ n d → Contains V (fullframe n d)
    fullframe-in n d = frame-in n n zero d
```

## Unrestricted and truncated types

In a type expression `νTypes T` denotes the infinite tower. In a module application, `module A = νTypes T` exposes its prefixes and observations, including `A.PreAt n` for prefixes of length `n`. The same convention applies to `νhTypes T h`.

The continuations `νType→` and `νhType→` specialize the same coinductive record `ν→`. In `νhTypes T h` the height $h$ bounds the colour and each filler. Height zero means sets and height one means groupoids, so the [truncation index](/Bonak/Parametricity/Universe.lagda.md#truncation-heights) is `suc h`. The number of layers remains unrestricted.

```agda
module νTypes (T : Set) where
  open Tower T TypeUniverse public renaming (ν→ to νType→)
  open Formation (TypeUniverse-closed T) public

module νhTypes (T : Set) (h : ℕ) where
  open Tower T (HTypeUniverse (suc h)) public
    renaming (ν→ to νhType→; νTypes to νhTypes)
  open Formation (HTypeUniverse-closed (suc h) T) public

open νTypes public using (νType→; νTypes)
open νhTypes public using (νhType→; νhTypes)
```
