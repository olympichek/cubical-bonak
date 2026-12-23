# ν-types with explicit face identities

The type of face labels determines the shapes. Unit gives augmented semi-simplicial types, and two labels give semi-cubical types. The towers `νTypes` and `νhTypes` store the face identities used in the decomposition into frames, layers and paintings. Their definitions take no parametricity argument.

See [the coinductive tower](#the-coinductive-tower) for the observations and [the comparison theorem](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md#the-comparison-theorem) for the role of the Leibniz principle.

At a fixed prefix length, compute one row for each number of exposed layers. Within a row the restriction maps are available before the next coherence choice. This order lets the choice be a field of an ordinary dependent stream.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=4 #-}
module Bonak.Parametricity.νType where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open Snoc
open import Bonak.Lib.LeProp
open import Bonak.Parametricity.Universe public
open import Bonak.Lib.Coinduction using
  (module Chain; module Rec; _≡ᵉ_; same; cast; reverse)

record Frames : Set₂ where
  field
    Pre : Set → Set₁
    frame : (T : Set) (p k : ℕ) → Pre T → Set
    empty : ∀ T k D → frame T zero k D
    layer : ∀ T p k D → frame T p (suc k) D → Set
    push : ∀ T p k D x → layer T p k D x → frame T (suc p) k D

  Fil : ∀ T → Pre T → Set₁
  Fil T D = (p : ℕ) → frame T p zero D → Set

  Longer : Set → Set₁
  Longer T = Snoc (Pre T) (Fil T)

module Paintings (X : Frames) where
  open Frames X

  Family : ℕ → Set₁
  Family k = (T : Set) (p : ℕ) (D : Pre T) → Fil T D → frame T p k D → Set

  base : Family zero
  base T p D E x = E p x

  add : (k : ℕ) → Family k → Family (suc k)
  add k P T p D E x = Σ[ l ∈ layer T p k D x ] P T (suc p) D E (push T p k D x l)

  open Rec Family base add public
  module Of (t : Table) where
    paint : ∀ T p k D → Fil T D → frame T p k D → Set
    paint T p k = at t k T p

    box : ∀ T p k D E x → add k (at t k) T p D E x → paint T p (suc k) D E x
    box T p k D E x = cast (λ P → P T p D E x) (link t k)

    unbox : ∀ T p k D E x → paint T p (suc k) D E x → add k (at t k) T p D E x
    unbox T p k D E x = cast (λ P → P T p D E x) (reverse (link t k))

record Shape : Set₂ where
  constructor shape
  field
    frames : Frames
    table : Paintings.Table frames
  open Frames frames public
  open Paintings.Of frames table public
```

## One row of restrictions

Given the preceding shape, a row at $p$ gives partial frames and the restriction to any allowed face. A layer takes one painting of face zero per label.

```agda
record Row (S : Shape) (p : ℕ) : Set₁ where
  open Shape S
  field
    F : (T : Set) (k : ℕ) → Longer T → Set
    rf : ∀ T k D q → .(q ≤ k) → T → F T (suc k) D → frame T p k (D .pre)

  L : ∀ T k D → F T (suc k) D → Set
  L T k D x = (ε : T) → paint T p k (D .pre) (D .fil) (rf T k D 0 tt ε x)

record Stage : Set₂ where
  field
    shapeAt : Shape
  open Shape shapeAt public
  field
    Choice : (p : ℕ) → Row shapeAt p → Set₁
    restrict : ∀ p (w : Row shapeAt p) → Choice p w →
      ∀ T k D q .(h : q ≤ k) (ε : T) (x : Row.F w T (k +2) D) →
      Row.L w T (suc k) D x →
      layer T p k (D .pre) (Row.rf w T (suc k) D (suc q) h ε x)
```

## Adding an exposed layer

Each new frame is the pair of the preceding frame and a layer. Restrict its first component at the shifted face index and transport the restricted layer along the chosen path. The table keeps the two components indexed by the same transition.

```agda
module Grow (A : Stage) where
  open Stage A
  private S = shapeAt

  start : Row S 0
  Row.F start _ _ _ = ⊤
  Row.rf start T k D q h ε x = empty T k (D .pre)

  step : ∀ p (w : Row S p) → Choice p w → Row S (suc p)
  Row.F (step p w c) T k D = Σ (Row.F w T (suc k) D) (Row.L w T k D)
  Row.rf (step p w c) T k D q h ε (x , l) =
    push T p k (D .pre) (Row.rf w T (suc k) D (suc q) h ε x)
      (restrict p w c T k D q h ε x l)

  open Chain (Row S) start Choice step public

  module At (t : Table) where
    private
      w = at t
      c = value t

    nextFrames : Frames
    Frames.Pre nextFrames = Longer
    Frames.frame nextFrames T p = Row.F (w p) T
    Frames.empty nextFrames T k D = cast (λ r → Row.F r T k D) (first t) tt
    Frames.layer nextFrames T p = Row.L (w p) T
    Frames.push nextFrames T p k D x l =
      cast (λ r → Row.F r T k D) (link t p) (x , l)

    -- The transition carries both components, so restricting a pair
    -- gives the pair of restrictions along the very same equation.
    pairStep : ∀ T p k D q .(h : q ≤ k) ε (x : Row.F (w p) T (k +2) D)
      (l : Row.L (w p) T (suc k) D x) →
      push T p k (D .pre) (Row.rf (w p) T (suc k) D (suc q) h ε x)
        (restrict p (w p) (c p) T k D q h ε x l)
      ≡ᵉ Row.rf (w (suc p)) T k D q h ε (Frames.push nextFrames T p (suc k) D x l)
    pairStep T p k D q h ε x l = go _ (link t p)
      where
      go : (r : Row S (suc p)) (e : step p (w p) (c p) ≡ᵉ r) →
        Row.rf (step p (w p) (c p)) T k D q h ε (x , l) ≡ᵉ
        Row.rf r T k D q h ε (cast (λ v → Row.F v T (suc k) D) e (x , l))
      go ._ same = same
```

## Restricting a painting

Face zero selects an entry. At a positive face we restrict the leading layer and recurse on the remaining painting. In `Square`, the face identity is one operation quantified over the label type, the internal prefix and the partial frame. A family of unrelated pointwise choices would require a different uniqueness argument.

```agda
    module New (u : Paintings.Table nextFrames) where
      B : Shape
      B = shape nextFrames u
      private module N = Shape B

      RP : Set₁
      RP = ∀ T p k D E q .(h : q ≤ k) (ε : T) (x : N.frame T p (suc k) D) →
        N.paint T p (suc k) D E x →
        paint T p k (D .pre) (D .fil) (Row.rf (w p) T k D q h ε x)

      restrict-painting : RP
      restrict-painting T p k D E zero h ε x y =
        fst (N.unbox T p k D E x y) ε
      restrict-painting T p zero D E (suc q) ()
      restrict-painting T p (suc k) D E (suc q) h ε x y =
        let l , z = N.unbox T p (suc k) D E x y
            m = restrict p (w p) (c p) T k D q h ε x l
            a = Row.rf (w p) T (suc k) D (suc q) h ε x
            v = restrict-painting T (suc p) k D E q h ε
              (N.push T p (suc k) D x l) z
        in box T p k (D .pre) (D .fil) a
          (m , cast (paint T (suc p) k (D .pre) (D .fil))
            (reverse (pairStep T p k D q h ε x l)) v)

      -- Each choice is an operation on all prefixes of this length.
      -- Restricting a layer uses the case r = 0.
      Square : ∀ p → Row B p → Set₁
      Square p v = (k q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q)
        (T : Set) (D : N.Longer T) (ε ω : T) (x : Row.F v T (k +2) D) →
        Row.rf (w p) T k (D .pre) q h ε
          (Row.rf v T (suc k) D r (g ↕ ↑ h) ω x)
        ≡ Row.rf (w p) T k (D .pre) r (g ↕ h) ω
          (Row.rf v T (suc k) D (suc q) h ε x)

      assemble : RP → Stage
      Stage.shapeAt (assemble rp) = B
      Stage.Choice (assemble rp) = Square
      Stage.restrict (assemble rp) p v a T k D q h ε x l ω =
        subst (paint T p k (D .pre .pre) (D .pre .fil))
          (a k q h 0 tt T D ε ω x)
          (rp T p k (D .pre) (D .fil) q h ε
            (Row.rf v T (suc k) D 0 tt ω x) (l ω))

    eval : (u : Paintings.Table nextFrames) → Stage
    eval u = New.assemble u (New.restrict-painting u)

    result : Stage
    result = eval (Paintings.computed nextFrames)

  nextStage : Choices → Stage
  nextStage s = At.result (tabulate s)
```

## The empty prefix

The first step has no pairs of faces to compare. Its choice type is terminal.

```agda
module Initial where
  Family : ℕ → Set₁
  Family _ = (T : Set) (k : ℕ) → Unit* {lsuc lzero} → Set

  start : Family zero
  start T k D = ⊤

  step : ∀ p → Family p → Family (suc p)
  step p X T k D = X T (suc k) D × ⊤

  module Rows = Rec Family start step

  emptyFrames : Rows.Table → Frames
  Frames.Pre (emptyFrames t) T = Unit*
  Frames.frame (emptyFrames t) T p = Rows.at t p T
  Frames.empty (emptyFrames t) T k D = cast (λ r → r T k D) (Rows.first t) tt
  Frames.layer (emptyFrames t) T p k D x = ⊤
  Frames.push (emptyFrames t) T p k D x l = cast (λ r → r T k D) (Rows.link t p) (x , l)

  build : (t : Rows.Table) → Paintings.Table (emptyFrames t) → Stage
  Stage.shapeAt (build t u) = shape (emptyFrames t) u
  Stage.Choice (build t u) p w = Unit*
  Stage.restrict (build t u) p v a T k D q h ε x l = tt

  eval : Rows.Table → Stage
  eval t = build t (Paintings.computed (emptyFrames t))

initial : Stage
initial = Initial.eval Initial.Rows.computed
```

## The coinductive tower

The finite prefix stores a filler family and a [dependent stream](/Bonak/Lib/Coinduction.lagda.md#dependent-streams-of-choices) of face identities for each step. At a prefix `d`, `stageAt` computes the current stage and `toPre` decodes the stored families. The field `this` supplies a filler family of type `FilAt n d`. The field `coh` supplies the stream of type `CohAt n d` used to compute restrictions at the next prefix length. The first entry of `PreAt` after the empty prefix gives the augmentation in the one-label case.

```agda
module Tower (T : Set) (V : Universe) where
  open Stage using (Pre; Fil)
  Input : (n : ℕ) (A : Stage) → Pre A T → Set₁
  Input n A D = Stage.frame A T n 0 D → Code V

  toFil : (n : ℕ) (A : Stage) (D : Pre A T) → Input n A D → Fil A T D
  toFil n A D E = extendAt ⊤ n (λ p → Stage.frame A T p 0 D) (λ x → El V (E x))

  PreAt : ℕ → Set₁
  stageAt : ∀ n → PreAt n → Stage
  toPre : ∀ n (d : PreAt n) → Pre (stageAt n d) T
  FilAt : ∀ n → PreAt n → Set₁
  CohAt : ∀ n → PreAt n → Set₁

  FilAt n d = Input n (stageAt n d) (toPre n d)
  CohAt n d = Grow.Choices (stageAt n d)

  PreAt zero = Unit*
  PreAt (suc n) = Σ[ d ∈ PreAt n ] (FilAt n d × CohAt n d)

  stageAt zero d = initial
  stageAt (suc n) (d , E , c) = Grow.nextStage (stageAt n d) c
  toPre zero d = tt*
  toPre (suc n) (d , E , c) =
    snoc (toPre n d) (toFil n (stageAt n d) (toPre n d) E)

  fullframe : ∀ n → PreAt n → Set
  fullframe n d = Stage.frame (stageAt n d) T n 0 (toPre n d)

  record ν→ (n : ℕ) (D : PreAt n) : Set₁ where
    coinductive
    constructor extend
    field
      this : FilAt n D
      coh : CohAt n D
      next : ν→ (suc n) (D , this , coh)
  open ν→ public

  νTypes : Set₁
  νTypes = ν→ 0 tt*
```

## Operations on prefixes

The length n indexes the stored families. The indices p and k specify the split of the frame. The restrictions use the row and choice read from the stored stream.

```agda
  frame : ∀ n p k → PreAt n → Set
  frame n p k d = Stage.frame (stageAt n d) T p k (toPre n d)

  layer : ∀ n p k d → frame n p (suc k) d → Set
  layer n p k d = Stage.layer (stageAt n d) T p k (toPre n d)

  painting : ∀ n p k d → FilAt n d → frame n p k d → Set
  painting n p k d E = Stage.paint (stageAt n d) T p k (toPre n d)
    (toFil n (stageAt n d) (toPre n d) E)

  restr-frame : ∀ n p k (d : PreAt (suc n)) q → .(q ≤ k) → T →
    frame (suc n) p (suc k) d → frame n p k (fst d)
  restr-frame n p k (d , E , c) =
    Row.rf (Grow.at {A} (Grow.tabulate A c) p) T k (toPre (suc n) (d , E , c))
    where A = stageAt n d

  restr-layer : ∀ n p k (d : PreAt (suc n)) q .(h : q ≤ k) ε
    (x : frame (suc n) p (k +2) d) → layer (suc n) p (suc k) d x →
    layer n p k (fst d) (restr-frame n p (suc k) d (suc q) h ε x)
  restr-layer n p k (d , E , c) =
    Stage.restrict A p (Grow.at {A} t p) (Grow.value {A} t p) T k
      (toPre (suc n) (d , E , c))
    where
    A = stageAt n d
    t = Grow.tabulate A c

  restr-painting : ∀ n p k (d : PreAt (suc n)) E q .(h : q ≤ k) ε
    (x : frame (suc n) p (suc k) d) → painting (suc n) p (suc k) d E x →
    painting n p k (fst d) (fst (snd d)) (restr-frame n p k d q h ε x)
  restr-painting n p k (d , E , c) G =
    M.restrict-painting T p k (toPre (suc n) z)
      (toFil (suc n) (stageAt (suc n) z) (toPre (suc n) z) G)
    where
    z : PreAt (suc n)
    z = d , E , c
    module A = Grow.At (stageAt n d) (Grow.tabulate (stageAt n d) c)
    module M = A.New (Paintings.computed A.nextFrames)

  coh-frame : ∀ n p k (d : PreAt (n +2)) q .(h : q ≤ k) r .(g : r ≤ q) (ε ω : T)
    (x : frame (n +2) p (k +2) d) →
    restr-frame n p k (fst d) q h ε
      (restr-frame (suc n) p (suc k) d r (g ↕ ↑ h) ω x)
    ≡ restr-frame n p k (fst d) r (g ↕ h) ω
      (restr-frame (suc n) p (suc k) d (suc q) h ε x)
  coh-frame n p k d q h r g =
    Grow.value {A} (Grow.tabulate A (d .snd .snd)) p k q h r g T (toPre (n +2) d)
    where A = stageAt (suc n) (fst d)
```

## Closure of the boundaries

Given unit and products indexed by the type of labels, [closure under dependent sums](/Bonak/Parametricity/Universe.lagda.md) propagates from fillers to all partial frames, layers and paintings. The proof works for arbitrary stored choices.

```agda
  module Formation (closed : BoundaryClosure T V) where
    private
      extension : (n : ℕ) (A : ℕ → Set) (E : A n → Code V) (p : ℕ) (x : A p) →
        Contains V (extendAt ⊤ n A (λ z → El V (E z)) p x)
      extension zero A E zero x = E x , refl
      extension zero A E (suc p) x = unit closed
      extension (suc n) A E zero x = unit closed
      extension (suc n) A E (suc p) x = extension n (λ k → A (suc k)) E p x

    frame-in : ∀ n p k d → Contains V (frame n p k d)
    layer-in : ∀ n p k d x → Contains V (layer n p k d x)
    painting-in : ∀ n p k d E x → Contains V (painting n p k d E x)

    frame-in zero zero k d = unit closed
    frame-in (suc n) zero k d = unit closed
    frame-in zero (suc p) k d =
      sum V {B = layer 0 p k d} (frame-in 0 p (suc k) d) (layer-in 0 p k d)
    frame-in (suc n) (suc p) k d =
      sum V {B = layer (suc n) p k d}
        (frame-in (suc n) p (suc k) d) (layer-in (suc n) p k d)

    layer-in zero p k d x = unit closed
    layer-in (suc n) p k d x = product closed λ ε →
      painting-in n p k (fst d) (d .snd .fst) (restr-frame n p k d 0 tt ε x)

    painting-in zero p zero d E x = extension 0 (λ j → frame 0 j 0 d) E p x
    painting-in (suc n) p zero d E x =
      extension (suc n) (λ j → frame (suc n) j 0 d) E p x
    painting-in zero p (suc k) d E x =
      sum V {B = λ l → painting 0 (suc p) k d E (x , l)}
        (layer-in 0 p k d x) (λ l → painting-in 0 (suc p) k d E (x , l))
    painting-in (suc n) p (suc k) d E x =
      sum V {B = λ l → painting (suc n) (suc p) k d E (x , l)}
        (layer-in (suc n) p k d x)
        (λ l → painting-in (suc n) (suc p) k d E (x , l))

    fullframe-in : ∀ n d → Contains V (fullframe n d)
    fullframe-in n d = frame-in n n zero d
```

## Unrestricted and truncated types

In a type expression `νTypes T` denotes the infinite tower. In a module application, `module A = νTypes T` exposes its operations, including `A.PreAt n` for prefixes of length `n`. The same convention applies to `νhTypes T h`.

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
