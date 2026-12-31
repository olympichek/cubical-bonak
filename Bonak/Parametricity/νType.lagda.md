# ν-types with explicit face identities

The type of face labels determines the shapes. Unit gives augmented semi-simplicial types, and two labels give semi-cubical types. The tower is defined over a [universe](/Bonak/Parametricity/Universe.lagda.md) of small types, from which the labels and the fillers are taken. Its instances `νTypes` and `νhTypes` use the universe of all small types and the universe of types of a given truncation height. The tower stores the face identities used in the decomposition into frames, layers and paintings, and its definition takes no parametricity argument.

See [the coinductive tower](#the-coinductive-tower) for the observations and [the comparison theorem](/Bonak/Parametricity/ContractibleCoherence.lagda.md#the-comparison-theorem) for the role of the Leibniz principle.

## Design

Frames, layers, paintings and their restrictions are defined in one mutual block, with the indices and the bounds of the [ν-set tower](/Bonak/Truncations/νSet.lagda.md#design). A layer is restricted by transport along the identity that exchanges two faces of a frame. For sets this identity is computed, because the hexagon needed to continue holds in every set. Arbitrary types have no such hexagon, so here the identity is stored. It is an [inductive identity](/Bonak/Lib/Identity.lagda.md), because transport along reflexivity then computes on a variable family. This simplifies the boundary whenever the two faces agree by computation, as in the [first five prefixes](/Bonak/Parametricity/Examples/νType.lagda.md#face-identities-that-hold-by-computation).

The identities at one length form a sequence in `p`. The identity at `p +1` compares restrictions of frames with `p +1` layers, and these are defined using the identities below `p +1`. The sequence is therefore a [dependent stream](/Bonak/Lib/Coinduction.lagda.md#dependent-streams-of-choices) whose state at `p` consists of the first `p` identities. Every operation on frames at `p` takes this state as an argument.

A prefix has two parts. The store `S : Store n` holds one stream of identities for each length below `n`. The prefix `D : Pre T S` holds the filler families, for a type `T` of labels. A store mentions neither labels nor fillers, because each of its identities is one operation on all label types of the universe and all prefixes over the preceding stores. A family of unrelated pointwise choices would require a different uniqueness argument.

The operations `frame`, `layer` and `painting` return elements of `Universe`, that is, codes consisting of a small type and a proof of membership. The clauses combine these codes with the unit type, dependent sums and dependent products. All boundaries therefore belong to the universe by construction.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=2 #-}
module Bonak.Parametricity.νType where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open Snoc public
open import Bonak.Lib.LeProp
open import Bonak.Lib.Identity using () renaming (_≡_ to _≡ᵉ_; subst to substᵉ)
open import Bonak.Parametricity.Universe public
open import Bonak.Lib.Coinduction using (module Chain)

module Over (V : Class) where
  open Class V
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
  Pre : (T : Universe) {n : ℕ} → Store n → Set₁
  Fil : {T : Universe} {n : ℕ} {S : Store n} → Choices S → Pre T S → Set₁

  Pre T {zero} S = Unit*
  Pre T {suc n} (S , s) = Snoc (Pre T S) (Fil s)

  frame : {T : Universe} {n : ℕ} {S : Store n}
    (p k : ℕ) (c : Past S p) (D : Pre T S) → Universe
  Fil s D = (p : ℕ) → Dom (frame p 0 (past s p) D) → Universe

  painting : {T : Universe} {n : ℕ} {S : Store n} (p k : ℕ) (s : Choices S)
             (D : Pre T S) (E : Fil s D) (d : Dom (frame p k (past s p) D)) → Universe

  layer : {T : Universe} {n : ℕ} {S : Store n} (p k : ℕ) (c : Past S p)
          (D : Pre T S) (d : Dom (frame p (k +1) c D)) → Universe
```

Restricting a frame uses the identities `c` at the length of `D`. The resulting frame uses the stream `s` one length below. Restricting a layer also takes the identity `a` that follows `c`.

```agda
  restr-frame : {T : Universe} {n : ℕ} {S : Store n} {s : Choices S}
                (p k : ℕ) (c : Past (S , s) p) (D : Pre T (S , s))
                (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                (d : Dom (frame p (k +1) c D))
                → Dom (frame p k (past s p) (D .pre))

  restr-painting : {T : Universe} {n : ℕ} {S : Store n} {s : Choices S}
                   (p k : ℕ) (t : Choices (S , s)) (D : Pre T (S , s)) (E : Fil t D)
                   (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                   (d : Dom (frame p (k +1) (past t p) D))
                   (e : Dom (painting p (k +1) t D E d))
                   → Dom (painting p k s (D .pre) (D .fil)
                       (restr-frame p k (past t p) D q Hq ε d))

  restr-layer : {T : Universe} {n : ℕ} {S : Store n} {s : Choices S}
                (p k : ℕ) (c : Past (S , s) p) (a : coh-frame-type (S , s) p c)
                (D : Pre T (S , s)) (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                (d : Dom (frame p (k +2) c D))
                (l : Dom (layer p (k +1) c D d))
                → Dom (layer p k (past s p) (D .pre)
                    (restr-frame p (k +1) c D (q +1) Hq ε d))
```

The identity at `p` states that the faces with indices `r ≤ q ≤ k` commute. Two restrictions need a prefix of length at least two, so the identities at lengths zero and one are trivial.

```agda
  coh-frame-type {zero} S p c = Unit*
  coh-frame-type {suc zero} S p c = Unit*
  coh-frame-type {suc (suc n)} ((S , s) , t) p c =
    (k q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
    (T : Universe) (D : Pre T ((S , s) , t)) (ε ω : Dom T) (d : Dom (frame p (k +2) c D)) →
    restr-frame p k (past t p) (D .pre) q Hq ε
      (restr-frame p (k +1) c D r (Hr ↕ ↑ Hq) ω d)
    ≡ᵉ restr-frame p k (past t p) (D .pre) r (Hr ↕ Hq) ω
         (restr-frame p (k +1) c D (q +1) Hq ε d)
```

## Definitions

A frame at `p +1` splits its state into the identities used by the frame at `p` and the identity used to restrict the new layer.

```agda
  frame zero k c D = `⊤
  frame (p +1) k (c , a) D = `Σ (frame p (k +1) c D) (layer p k c D)

  painting p zero s D E d = E p d
  painting p (k +1) s D E d =
    `Σ (layer p k (past s p) D d) (λ l → painting (p +1) k s D E (d , l))

  layer {n = zero} p k c D d = `⊤
  layer {T} {suc n} {S , s} p k c D d =
    `Π (Dom T) (λ ε → painting p k s (D .pre) (D .fil) (restr-frame p k c D 0 tt ε d))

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

Restricting a layer transports along the identity at `r = 0`.

```agda
  restr-layer {n = zero} p k c a D q Hq ε d l = tt
  restr-layer {n = suc n} {S , s} {t} p k c a D q Hq ε d l ω =
    substᵉ (λ x → Dom (painting p k s (D .pre .pre) (D .pre .fil) x))
      (a k q Hq 0 tt _ D ε ω d)
      (restr-painting p k t (D .pre) (D .fil) q Hq ε _ (l ω))
```

## The coinductive tower

A finite prefix `PreAt n` stores for each step a filler family of type `FilAt n d`, over the full frames only, and a stream of type `CohAt n d`. The stream supplies the identities at length `suc n`, which the next step uses. The functions `store` and `current` collect the streams of the preceding steps and the stream at length `n`, and `toPre` extends each filler family to all indices. At length zero the identities are trivial. The first entry of `PreAt` after the empty prefix gives the augmentation in the one-label case.

```agda
  module Tower (T : Universe) where
    PreAt : ℕ → Set₁
    store : ∀ n → PreAt n → Store n
    current : ∀ n (d : PreAt n) → Choices (store n d)
    toPre : ∀ n (d : PreAt n) → Pre T (store n d)

    fullframe : ∀ n → PreAt n → Universe
    fullframe n d = frame n 0 (past (current n d) n) (toPre n d)

    FilAt : ∀ n → PreAt n → Set₁
    FilAt n d = Dom (fullframe n d) → Universe

    CohAt : ∀ n → PreAt n → Set₁
    CohAt n d = Choices (store n d , current n d)

    PreAt zero = Unit*
    PreAt (suc n) = Σ[ d ∈ PreAt n ] (FilAt n d × CohAt n d)

    store zero d = tt*
    store (suc n) (d , E , t) = store n d , current n d

    current zero d = Identities.fill tt* (λ _ _ → tt*) 0 tt*
    current (suc n) (d , E , t) = t

    toFil : ∀ n d → FilAt n d → Fil (current n d) (toPre n d)
    toFil n d E =
      extendAt `⊤ n (λ p → Dom (frame p 0 (past (current n d) p) (toPre n d))) E

    toPre zero d = tt*
    toPre (suc n) (d , E , t) = snoc (toPre n d) (toFil n d E)
```

The field `this` supplies the next filler family and `coh` supplies the next stream of face identities.

```agda
    record νType→ (n : ℕ) (d : PreAt n) : Set₁ where
      coinductive
      constructor extend
      field
        this : FilAt n d
        coh : CohAt n d
        next : νType→ (suc n) (d , this , coh)
    open νType→ public

    νTypes : Set₁
    νTypes = νType→ 0 tt*
```

## Unrestricted and truncated types

The tower `νTypes T` takes any small type `T` of labels and imposes no bound on the fillers. In `νhTypes h T` the height $h$ bounds the labels, the colour and each filler. Height zero means sets and height one means groupoids, as in the class [`HTypes h`](/Bonak/Parametricity/Universe.lagda.md#types-of-a-given-height). The number of layers remains unrestricted.

In a type expression `νTypes T` denotes the infinite tower. In a module application, `module A = νTypes T` exposes its prefixes and observations, including `A.PreAt n` for prefixes of length `n`. The same convention applies to `νhTypes h T`. The continuations `νhType→` are the instance of the coinductive record `νType→` for types of height $h$.

```agda
module νTypes (T : Set) where
  open Over.Tower AllTypes (T , tt) public

module νhTypes (h : ℕ) (T : HType h) where
  open Over.Tower (HTypes h) T public
    renaming (νType→ to νhType→; νTypes to νhTypes)

open νTypes public using (νType→; νTypes)
open νhTypes public using (νhType→; νhTypes)
```
