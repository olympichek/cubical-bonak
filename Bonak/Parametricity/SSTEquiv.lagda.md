# Comparing histories with unit-arity ν-types

Given the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md), the [ν-type](/Bonak/Parametricity/νType.lagda.md) with one face label is equivalent to the [history limit](/Bonak/Parametricity/SST.lagda.md). The same comparison works for fillers of any truncation height. A history of rank $n$ includes the colours, so it corresponds to a prefix of length $n+1$.

We compare the towers with computed coherence choices first. For histories, composition supplies the projection square. For ν-types the equations in `Computed` give the face identities. Contractibility of the [history squares](/Bonak/Parametricity/Proofs/HistorySquares.lagda.md) and [face identities](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md) then recovers the stored choices.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=4 #-}
module Bonak.Parametricity.SSTEquiv where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open import Bonak.Lib.Truncation
  using (isSet⊤; hset; Dom; isSetDom; hgpd; GDom; isGroupoidDom)
open import Bonak.Parametricity.Universe using (Universe; Code; El; TypeUniverse; HTypeUniverse)
open Snoc
open import Bonak.Lib.LeProp
open import Bonak.Lib.Equiv using (Path; isContr; isContrΣ; _≃_; compEquiv; ua; uaβ)
open import Bonak.Lib.Relations using (Rigid)
open import Bonak.Parametricity.Leibniz using
  (Leibniz; SplitLeibniz; preimage; Endpoint; endpoint; names; none)
import Bonak.Parametricity.SST as Raw
import Bonak.Parametricity.Proofs.HistorySquares as Squares
import Bonak.Parametricity.νType as Nu
import Bonak.Parametricity.Proofs.FaceIdentities as Faces
import Bonak.Lib.Limits as Limits
```

## Canonical history rows

The row at rank zero classifies colour types. Each step retains the support needed to compute the following square.

```agda
module Fold (ep : Endpoint) where
  open Raw using (State; act; NaturalitySquare; ap)
    renaming (_≡_ to _≡ᵉ_; refl to same; subst to cast)
  open Squares using (Support; begin; module Induction)
  open Squares.Maps using (module Algebra)

  centre : ∀ {d} → Support d → NaturalitySquare d
  centre w = Algebra.canonical (Support.alg w)

  abstract
    advance : ∀ {d} (w : Support d) → Support (Raw.next d (centre w))
    advance = Induction.step ep

  row : ℕ → Σ State Support
  row zero = Raw.initial , begin ep
  row (suc p) = Raw.next (fst (row p)) (centre (snd (row p))) , advance (snd (row p))

  d : ℕ → State
  d p = fst (row p)
  s : ∀ p → NaturalitySquare (d p)
  s p = centre (snd (row p))

  Row : ℕ → Set₁
  Row p = Raw.Pre (d p)
  B : ∀ p → Row p → Set
  B p = Raw.Boundary (d p)
  merge : ∀ p → Row (suc p) → Row p
  merge p (x , a) = Raw.merge (d p) x a
  restr : ∀ p X → B p (merge p X) → B p (fst X)
  restr p X = Raw.restr (d p) (fst X) (snd X)
  Hom : ∀ p → Row p → Row p → Set
  Hom p = Raw.Hom (d p)
  lift : ∀ p X Y → Hom (suc p) X Y → Hom p (merge p X) (merge p Y)
  lift p (x , a) (y , b) (f , u) = Raw.lift (d p) x y f a b u
  proj : ∀ p X → Hom p (merge p X) (fst X)
  proj p X = Raw.proj (d p) (fst X) (snd X)
```

## Folding unexposed layers

The number of exposed layers and the prefix length vary independently. Use unit where an internal index extends beyond a stored prefix. In `pack`, each `merge` folds one unexposed layer into its predecessor.

```agda
  Pre : ℕ → Set₁
  Fil : ∀ {n} → Pre n → Set₁
  Pre zero = Unit*
  Pre (suc n) = Snoc (Pre n) (Fil {n})

  base : ∀ {n} p → Pre n → Row p
  pack : ∀ {n} (p k : ℕ) → Pre n → Row p
  pack p zero X = base p X
  pack p (suc k) X = merge p (pack (suc p) k X)

  frame : ∀ {n} (p k : ℕ) → Pre n → Set
  frame zero k X = ⊤
  frame (suc p) k X = B p (pack p k X)
  Fil X = (p : ℕ) → frame p 0 X → Set

  base {zero} zero X = ⊤
  base {zero} (suc p) X = base p X , λ _ → ⊤
  base {suc n} zero X = X .fil 0 tt
  base {suc n} (suc p) X = base p (X .pre) , X .fil (suc p)

  layer : ∀ {n} (p k : ℕ) X → frame {n} p (suc k) X → Set
  layer zero k X z = frame 1 k X
  layer (suc p) k X z = snd (pack (suc p) k X) (restr p (pack (suc p) k X) z)
  push : ∀ {n} p k X z → layer {n} p k X z → frame (suc p) k X
  push zero k X z l = l
  push (suc p) k X z l = z , l

  painting : ∀ {n} (p k : ℕ) X → Fil {n} X → frame p k X → Set
  painting p zero X E z = E p z
  painting p (suc k) X E z = Σ (layer p k X z) (λ l → painting (suc p) k X E (push p k X z l))
```

## Reading the last family

After exposing the last family, the last component of the packed prefix becomes the painting of the preceding prefix. The operation `decode` uses that identity to read a layer as a painting.

```agda
  expose : ∀ {n} (p k : ℕ) (X : Pre (suc n)) → pack (suc p) k X ≡ᵉ
    (pack p k (X .pre) , painting (suc p) k (X .pre) (X .fil))
  expose p zero X = same
  expose p (suc k) X = ap (merge (suc p)) (expose (suc p) k X)

  drop : ∀ {n} (p k : ℕ) (X : Pre (suc n)) →
    fst (pack (suc p) k X) ≡ᵉ pack p k (X .pre)
  drop p k X = ap fst (expose p k X)

  face : ∀ {n} (p k : ℕ) (X : Pre (suc n)) (q : ℕ) → .(q ≤ k) →
    Hom p (pack p (suc k) X) (pack p k (X .pre))
  face p k X zero _ = cast (Hom p (pack p (suc k) X)) (drop p k X)
    (proj p (pack (suc p) k X))
  face p zero X (suc q) ()
  face p (suc k) X (suc q) h =
    lift p (pack (suc p) (suc k) X) (pack (suc p) k (X .pre)) (face (suc p) k X q h)

  restr-frame : ∀ {n} (p k : ℕ) (X : Pre (suc n)) (q : ℕ) → .(q ≤ k) →
    frame p (suc k) X → frame p k (X .pre)
  restr-frame zero k X q h z = tt
  restr-frame (suc p) k X q h = act (d p) _ _ (face p k X q h)

  restr-layer : ∀ {n} (p k : ℕ) (X : Pre (suc n)) (q : ℕ) .(h : q ≤ k)
    (z : frame p (k +2) X) →
    layer p (suc k) X z → layer p k (X .pre) (restr-frame p (suc k) X (suc q) h z)
  restr-layer zero k X q h z l = restr-frame 1 k X q h l
  restr-layer (suc p) k X q h z l = snd (restr-frame (p +2) k X q h (z , l))

  unfold : ∀ p (X Y : Row (suc p)) (e : X ≡ᵉ Y) (z : B p (merge p X)) →
    snd X (restr p X z) ≡ᵉ snd Y
      (act (d p) _ _ (cast (Hom p (merge p X)) (ap fst e) (proj p X)) z)
  unfold p X .X same z = same

  view : ∀ {n} p k (X : Pre (suc n)) z →
    layer p k X z ≡ᵉ painting p k (X .pre) (X .fil) (restr-frame p k X 0 tt z)
  view zero zero X z = same
  view zero (suc k) X z = ap (merge 0) (expose 0 k X)
  view (suc p) k X z = unfold p _ _ (expose p k X) z

  decode : ∀ {n} p k (X : Pre (suc n)) z →
    layer p k X z → painting p k (X .pre) (X .fil) (restr-frame p k X 0 tt z)
  decode p k X z = cast (λ A → A) (view p k X z)

  restr-painting : ∀ {n} p k (X : Pre (suc n)) E q .(h : q ≤ k) z →
    painting p (suc k) X E z → painting p k (X .pre) (X .fil) (restr-frame p k X q h z)
  restr-painting p k X E zero _ z (l , _) = decode p k X z l
  restr-painting p zero X E (suc q) ()
  restr-painting zero (suc k) X E (suc q) h z (l , c) =
    restr-layer 0 k X q h z l , restr-painting 1 k X E q h l c
  restr-painting (suc p) (suc k) X E (suc q) h z (l , c) =
    restr-layer (suc p) k X q h z l , restr-painting (p +2) k X E q h (z , l) c
```

## The two components of a face map

Change both prefixes along `expose`. The resulting map pairs the restriction of the frame with the restriction of the remaining painting.

```agda
  change : ∀ p {X X' Y Y' : Row p} → X ≡ᵉ X' → Y ≡ᵉ Y' → Hom p X Y → Hom p X' Y'
  change p same same f = f

  projecting : ∀ p (X : Row (p +2)) (Y : Row (suc p)) (G : B (suc p) Y → Set)
    (α : X ≡ᵉ (Y , G)) (Y' : Row (suc p)) (β : Y ≡ᵉ Y') →
    change (suc p) (ap (merge (suc p)) α) β
      (cast (Hom (suc p) (merge (suc p) X)) (ap fst α) (proj (suc p) X)) ≡ᵉ
    (cast (Hom p (merge p Y)) (ap fst β) (proj p Y) ,
     λ z w → cast (λ A → A) (unfold p Y Y' β z) (fst w))
  projecting p ._ Y G same .Y same = same

  lifting : ∀ p (X X' Y Y' : Row (suc p)) (α : X ≡ᵉ X') (β : Y ≡ᵉ Y')
    (f : Hom (suc p) X Y) →
    change p (ap (merge p) α) (ap (merge p) β) (lift p X Y f) ≡ᵉ
    lift p X' Y' (change (suc p) α β f)
  lifting p X .X Y .Y same same f = same
```

After exposing both prefixes, the face map decomposes into the preceding face map and its action on paintings.

```agda
  components : ∀ {n} p k (X : Pre (n +2)) q .(h : q ≤ k) →
    change (suc p) (expose p (suc k) X) (expose p k (X .pre))
      (face (suc p) k X q h) ≡ᵉ
    (face p k (X .pre) q h , restr-painting (suc p) k (X .pre) (X .fil) q h)
  components p k X zero _ =
    projecting p (pack (p +2) k X) (pack (suc p) k (X .pre))
      (painting (p +2) k (X .pre) (X .fil)) (expose (suc p) k X)
      _ (expose p k (X .pre))
  components p zero X (suc q) ()
  components p (suc k) X (suc q) h =
    Raw._∙_ (lifting (suc p) _ _ _ _ (expose (suc p) (suc k) X)
      (expose (suc p) k (X .pre)) (face (p +2) k X q h))
      (ap (lift (suc p)
        (pack (suc p) (suc k) (X .pre) , painting (p +2) (suc k) (X .pre) (X .fil))
        (pack (suc p) k (X .pre .pre) , painting (p +2) k (X .pre .pre) (X .pre .fil)))
          (components (suc p) k X q h))
```

At the seed the structured map is just a function.

```agda
  first-view : ∀ {n} k (X : Pre (suc n))
             → frame 1 k X ≡ᵉ painting 0 k (X .pre) (X .fil) tt
  first-view k X = view 0 k X tt

  first-project : ∀ (X : Row 1) (Y : Set) (G : Y → Set)
    (α : X ≡ᵉ (Y , G)) (Y' : Set) (β : Y ≡ᵉ Y') →
    change 0 (ap (merge 0) α) β
      (cast (Hom 0 (merge 0 X)) (ap fst α) (proj 0 X)) ≡ᵉ
    (λ w → cast (λ A → A) β (fst w))
  first-project ._ Y G same .Y same = same

  initial : ∀ {n} k (X : Pre (n +2)) q .(h : q ≤ k) →
    change 0 (first-view (suc k) X) (first-view k (X .pre))
      (face 0 k X q h) ≡ᵉ restr-painting 0 k (X .pre) (X .fil) q h tt
  initial k X zero _ =
    first-project (pack 1 k X) (pack 0 k (X .pre))
      (painting 1 k (X .pre) (X .fil)) (expose 0 k X) _ (first-view k (X .pre))
  initial zero X (suc q) ()
  initial (suc k) X (suc q) h =
    Raw._∙_ (lifting 0 _ _ _ _ (expose 0 (suc k) X)
      (expose 0 k (X .pre)) (face 1 k X q h))
      (ap (lift 0 (pack 0 (suc k) (X .pre) , painting 1 (suc k) (X .pre) (X .fil))
        (pack 0 k (X .pre .pre) , painting 1 k (X .pre .pre) (X .pre .fil)))
        (components 0 k X q h))
```

## Commuting restriction with decoding

The stored projection square transports the last label. Compare both routes in a dependent pair containing the boundary and the map on labels. Its first projection is independent of the particular label.

```agda
  module _ (p : ℕ) where
    send : ∀ Z W (m : Hom (suc p) Z W) →
        Σ (B p (fst Z)) (snd Z) → Σ (B p (fst W)) (snd W)
    send Z W m (x , a) = act (d p) _ _ (fst m) x , snd m x a

    read : ∀ Z W (e : Z ≡ᵉ W) (x : B p (merge p Z)) →
           snd Z (restr p Z x) → Σ (B p (fst W)) (snd W)
    read Z W e x a = act (d p) _ _ (cast (Hom p (merge p Z)) (ap fst e)
      (proj p Z)) x , cast (λ A → A) (unfold p Z W e x) a

    funShift : ∀ {A Z : Set} (E : A → Set) {x y : A} (e : x ≡ᵉ y) (a : Z → E x) →
      _≡_ {A = Σ A (λ t → Z → E t)} (x , a) (y , λ l → cast E e (a l))
    funShift E same a = refl

    apply : ∀ (X Y X' Y' : Row (suc p)) (α : X ≡ᵉ X') (β : Y ≡ᵉ Y')
      (f : Hom (suc p) X Y) (g : Hom (suc p) X' Y') →
      change (suc p) α β f ≡ᵉ g → (x : B p (merge p X)) →
      _≡_ {A = Σ (B p (fst Y')) (λ z → snd X (restr p X x) → snd Y' z)}
           (act (d p) _ _ (fst g)
              (act (d p) _ _ (cast (Hom p (merge p X)) (ap fst α) (proj p X)) x) ,
            λ l → snd (send X' Y' g (read X X' α x l)))
           (act (d p) _ _ (cast (Hom p (merge p Y)) (ap fst β) (proj p Y))
              (act (d p) _ _ (lift p X Y f) x) , λ l → snd (read Y Y' β
                (act (d p) _ _ (lift p X Y f) x) (snd (act (d (suc p)) X Y f (x , l)))))
    apply X Y .X .Y same same f .f same x =
      funShift (snd Y) (s p (fst X) (fst Y) (fst f) (snd X) (snd Y) (snd f) x)
        (snd f (restr p X x))

  eval : ∀ (X Y X' Y' : Set) (α : X ≡ᵉ X') (β : Y ≡ᵉ Y')
    (f : X → Y) (g : X' → Y') → change 0 α β f ≡ᵉ g →
    (x : X) → g (cast (λ A → A) α x) ≡ cast (λ A → A) β (f x)
  eval X Y .X .Y same same f .f same x = refl
```

Keep the layer argument under a function type. The path of frames then depends only on the input frame, even when the type of layers above that frame is empty.

```agda
  commute : ∀ {n} p k (X : Pre (n +2)) q .(h : q ≤ k)
            (z : frame p (k +2) X) →
    let Y = X .pre
        w = restr-frame p (suc k) X 0 tt z
        u = restr-frame p (suc k) X (suc q) h z
    in _≡_ {A = Σ (frame p k (Y .pre))
      (λ t → layer p (suc k) X z → painting p k (Y .pre) (Y .fil) t)}
         (restr-frame p k Y q h w
           , λ l → restr-painting p k Y (X .fil) q h w (decode p (suc k) X z l))
         (restr-frame p k Y 0 tt u , λ l → decode p k Y u (restr-layer p k X q h z l))
  commute zero k X q h z i = tt , λ l →
    eval _ _ _ _ (first-view (suc k) X) (first-view k (X .pre))
      (face 0 k X q h) (restr-painting 0 k (X .pre) (X .fil) q h tt) (initial k X q h) l i
  commute (suc p) k X q h z =
    apply p _ _ _ _ (expose p (suc k) X) (expose p k (X .pre)) (face (suc p) k X q h)
      (face p k (X .pre) q h , restr-painting (suc p) k (X .pre) (X .fil) q h)
      (components p k X q h) z
```

## Terminal layers

An internal prefix with no stored fillers may still have a positive frame index. Every layer in this case is contractible.

```agda
  trivial : ∀ p → Row p → Set
  trivial zero X = isContr X
  trivial (suc p) (x , a) = trivial p x × (∀ z → isContr (a z))

  foldTrivial : ∀ p (X : Row (suc p)) → trivial (suc p) X → trivial p (merge p X)
  foldTrivial zero (x , a) (u , v) = isContrΣ u v
  foldTrivial (suc p) (x , a) (u , v) = foldTrivial p x u ,
    λ z → isContrΣ (snd u (restr p x z)) (λ y → v (z , y))

  baseTrivial : ∀ p D → trivial p (base {zero} p D)
  baseTrivial zero D = tt , λ _ → refl
  baseTrivial (suc p) D = baseTrivial p D , λ _ → tt , λ _ → refl

  packTrivial : ∀ p k D → trivial p (pack {zero} p k D)
  packTrivial p zero D = baseTrivial p D
  packTrivial p (suc k) D = foldTrivial p _ (packTrivial (suc p) k D)

  emptyLayer : ∀ p k X z → isContr (layer {zero} p k X z)
  emptyLayer zero k X z = packTrivial 0 k X
  emptyLayer (suc p) k X z = snd (packTrivial (suc p) k X) (restr p (pack (suc p) k X) z)
```

## Removing a unit argument

A layer with one face label takes a function out of the unit type. Evaluating it at `tt` recovers the corresponding history label. At the first layer we also remove the empty frame from the history side of the [relation](/Bonak/Lib/Relations.lagda.md).

```agda
private
  open import Bonak.Lib.Relations using (Both) renaming (total to relatedPair)

  unitBoth : Both (λ (_ _ : ⊤) → ⊤)
  unitBoth = (λ _ → (tt , tt) , λ _ → refl) , λ _ → (tt , tt) , λ _ → refl

  labelBoth : {A B Z : Set} (e : Z Raw.≡ B) → (R : A → B → Set) → Both R →
    Both (λ (a : ⊤ → A) (z : Z) → R (a tt) (Raw.subst (λ t → t) e z))
  labelBoth Raw.refl R t =
    (λ a → t .fst (a tt)) , λ y →
    let h = t .snd y in
    ((λ _ → h .fst .fst) , h .fst .snd) ,
    λ { (u , a) j → let w = h .snd (u tt , a) j in (λ _ → w .fst) , w .snd }
  forgetUnit : {X : ⊤ → Set} {Y : Set} {R : ⊤ → ⊤ → Set}
    (S : ∀ {x y} → R x y → X x → Y → Set) →
    Both {A = Σ ⊤ X} {B = Σ ⊤ (λ _ → Y)}
      (relatedPair {R = R} {X = X} {Y = λ _ → Y} S) →
    Both {A = Σ ⊤ X} {B = Y} (λ a b → relatedPair {R = R} {X = X} {Y = λ _ → Y} S a (tt , b))
  forgetUnit S h =
    (λ a → let t = h .fst a in (t .fst .fst .snd , t .fst .snd) ,
      λ { (b , c) i → let u = t .snd ((tt , b) , c) i in u .fst .snd , u .snd }) ,
    λ b → h .snd (tt , b)
```

## Two restrictions at unit arity

An operation defined only at unit arity need not come from one defined at every arity. Apply the same proof about grouped rows with a single possible arity. Its label arguments are contractible.

```agda
module Correspondence (law : SplitLeibniz) where
  open import Bonak.Lib.Relations
  ep = endpoint law
  module H = Fold ep
  module U = Faces.Computed law
  open U using (Pre; frame; restr-frame; Space; module Build)
  open U.Contexts Unit* (λ _ → ⊤) (λ _ _ _ _ → refl)

  module Twice (n p k q : ℕ) .(hq : q ≤ k) where
    private
      J = names ⊤ isSet⊤
      v = Build.present (n +2) p (k +2)
      X = Space (fst v)
      module V = View X
      D = V.prefix
      B = V.low D
      C = V.low B
      d : V.F J p (k +2) D
      d w = v .snd .fst ⊤ _ (w .fst .snd .snd)
      source : V.gf J p (k +2) D (V.hard D) d
      source = V.rename none J (λ ()) p (k +2) D (V.hard D)
        (λ w → v .snd .fst ⊤ _ (w .fst .snd .snd))
        (lowerLift (v .snd .snd .snd .snd {Ctx X} (λ _ → ⊤) D (V.hard D) (λ w → w .snd .snd)
          (accepted (fst v))))
      m = V.rf J p (suc k) D 0 tt tt d
      top = V.rf J p k B q hq tt m
      rigid : Rigid top
      rigid = V.firmF J p k C top
        (V.keepF J p k B (V.hard B) q hq tt m
         (V.keepF J p (suc k) D (V.hard D) 0 tt tt d source))

    section : (P : Pre ⊤ (n +2)) → frame ⊤ p (k +2) P → frame ⊤ p k (P .pre .pre)
    section P x = restr-frame ⊤ p k (P .pre) q hq tt
      (restr-frame ⊤ p (suc k) P 0 tt tt x)

    rigidity : Rigid section
    rigidity loop i j P x = subst (λ y → Path (section P y ≡ section P y)
      (λ t → loop t P y) refl) (v .snd .snd .snd .fst ⊤ P x)
      (λ a b → rigid (λ t w → loop t (D (w .fst)) (d w)) a b
        ((tt* , P , v .snd .snd .fst ⊤ P x) , λ _ → tt)) i j
```

## A relation between frames

Translate each internal prefix by reindexing every family along the comparison of the earlier frames. The [relation](/Bonak/Lib/Relations.lagda.md) has contractible fibres on either side. Its witnesses index the relations on layers and on paintings.

```agda
  tr : ∀ {n} → U.Pre ⊤ n → H.Pre n
  family : ∀ {n} (D : U.Pre ⊤ n) → U.Fil ⊤ D → H.Fil (tr D)
  tr {zero} _ = tt*
  tr {suc n} D = snoc (tr (D .pre)) (family (D .pre) (D .fil))
```

The layer and painting relations lie over a frame witness. At the first layer the fold has already discarded the unit field.

```agda
  frame-rel : ∀ {n} p k (D : U.Pre ⊤ n) → U.frame ⊤ p k D → H.frame p k (tr D) → Set
  frames : ∀ {n} p k (D : U.Pre ⊤ n) → Both (frame-rel p k D)
  family D E p y = E p (back {R = frame-rel p 0 D} (frames p 0 D) y)

  layer-rel : ∀ {n} p k (D : U.Pre ⊤ n) {x y} → frame-rel p (suc k) D x y →
    U.layer ⊤ p k D x → H.layer p k (tr D) y → Set
  painting-rel : ∀ {n} p k (D : U.Pre ⊤ n) E {x y} → frame-rel p k D x y →
    U.painting ⊤ p k D E x → H.painting p k (tr D) (family D E) y → Set

  layers : ∀ {n} p k (D : U.Pre ⊤ n) {x y} (a : frame-rel p (suc k) D x y) →
    Both (layer-rel p k D a)
  paintings : ∀ {n} p k (D : U.Pre ⊤ n) E {x y} (a : frame-rel p k D x y) →
    Both (painting-rel p k D E a)

  restr-frame-rel : ∀ {n} p k (D : U.Pre ⊤ (suc n)) q .(h : q ≤ k) {x y} →
    frame-rel p (suc k) D x y →
    frame-rel p k (D .pre) (U.restr-frame ⊤ p k D q h tt x) (H.restr-frame p k (tr D) q h y)
  restr-layer-rel : ∀ {n} p k (D : U.Pre ⊤ (suc n)) q .(h : q ≤ k)
    {x y} (a : frame-rel p (k +2) D x y) {u v} → layer-rel p (suc k) D a u v →
    layer-rel p k (D .pre) (restr-frame-rel p (suc k) D (suc q) h a)
      (U.restr-layer ⊤ p k D q h tt x u) (H.restr-layer p k (tr D) q h y v)
  restr-painting-rel : ∀ {n} p k (D : U.Pre ⊤ (suc n)) E q .(h : q ≤ k)
    {x y} (a : frame-rel p (suc k) D x y) {u v} → painting-rel p (suc k) D E a u v →
    painting-rel p k (D .pre) (D .fil) (restr-frame-rel p k D q h a)
      (U.restr-painting ⊤ p k D E q h tt x u)
        (H.restr-painting p k (tr D) (family D E) q h y v)
```

## Relating components

The first frame drops a unit field on the history side. At later steps both frames are pairs. In a layer, evaluate the unit-indexed painting at `tt` and decode the history layer.

```agda
  frame-rel zero k D _ _ = ⊤
  frame-rel 1 k D (x , u) v = Σ[ a ∈ frame-rel 0 (suc k) D x tt ] layer-rel 0 k D a u v
  frame-rel (p +2) k D (x , u) (y , v) =
    Σ[ a ∈ frame-rel (suc p) (suc k) D x y ] layer-rel (suc p) k D a u v

  layer-rel {zero} p k D a u v = ⊤
  layer-rel {suc n} p k D {x} {y} a u v =
    painting-rel p k (D .pre) (D .fil) (restr-frame-rel p k D 0 tt a)
      (u tt) (H.decode p k (tr D) y v)

  painting-rel p zero D E {x} {y} a u v =
    PathP (λ i → E p (align {R = frame-rel p 0 D} (frames p 0 D) a i)) u v
  painting-rel zero (suc k) D E a (u , l) (v , t) =
    Σ[ b ∈ layer-rel 0 k D a u v ] painting-rel 1 k D E (a , b) l t
  painting-rel (suc p) (suc k) D E a (u , l) (v , t) =
    Σ[ b ∈ layer-rel (suc p) k D a u v ] painting-rel (p +2) k D E (a , b) l t
```

## Contractible fibres

Use the dependent-pair lemma for a frame or painting, and the equivalence between a unit-indexed function and its value for a layer.

```agda
  frames zero k D = unitBoth
  frames 1 k D =
    forgetUnit {X = U.layer ⊤ 0 k D} {Y = H.frame 1 k (tr D)} {R = frame-rel 0 (suc k) D}
      (layer-rel 0 k D)
      (combine {R = frame-rel 0 (suc k) D} {X = U.layer ⊤ 0 k D} {Y = H.layer 0 k (tr D)}
        (layer-rel 0 k D) unitBoth (layers 0 k D))
  frames (p +2) k D =
    combine {R = frame-rel (suc p) (suc k) D} {X = U.layer ⊤ (suc p) k D}
      {Y = H.layer (suc p) k (tr D)}
      (layer-rel (suc p) k D) (frames (suc p) (suc k) D) (layers (suc p) k D)

  layers {zero} p k D {x} {y} a = (λ _ →
    let h = H.emptyLayer p k (tr D) y in (h .fst , tt) , λ z i → h .snd (z .fst) i , tt) ,
    λ _ → (tt , tt) , λ _ → refl
  layers {suc n} p k D {x} {y} a =
    labelBoth (H.view p k (tr D) y)
      (painting-rel p k (D .pre) (D .fil) (restr-frame-rel p k D 0 tt a))
      (paintings p k (D .pre) (D .fil) (restr-frame-rel p k D 0 tt a))

  paintings p zero D E a =
    pathBoth (λ i → E p (align {R = frame-rel p 0 D} (frames p 0 D) a i))
  paintings zero (suc k) D E {x} {y} a =
    combine {R = layer-rel zero k D a}
      {X = λ u → U.painting ⊤ 1 k D E (x , u)}
      {Y = λ v → H.painting 1 k (tr D) (family D E) (H.push zero k (tr D) y v)}
      (λ b → painting-rel 1 k D E (a , b)) (layers zero k D a)
      (λ b → paintings 1 k D E (a , b))
  paintings (suc p) (suc k) D E {x} {y} a =
    combine {R = layer-rel (suc p) k D a}
      {X = λ u → U.painting ⊤ (p +2) k D E (x , u)}
      {Y = λ v → H.painting (p +2) k (tr D) (family D E) (H.push (suc p) k (tr D) y v)}
      (λ b → painting-rel (p +2) k D E (a , b)) (layers (suc p) k D a)
      (λ b → paintings (p +2) k D E (a , b))
```

## Preserving restriction

The restrictions respect the relations on frames, layers and paintings simultaneously. At a positive layer the comparison must identify two different paths of relation witnesses. The lemma `compareOver` applies rigidity to the composite of two faces across the entire input section.

```agda
  restr-frame-rel zero k D q h a = tt
  restr-frame-rel 1 k D q h (a , b) = tt , restr-layer-rel 0 k D q h a b
  restr-frame-rel (p +2) k D q h (a , b) =
    restr-frame-rel (suc p) (suc k) D (suc q) h a , restr-layer-rel (suc p) k D q h a b

  restr-painting-rel zero k D E zero h a (b , c) = b
  restr-painting-rel (suc p) k D E zero h a (b , c) = b
  restr-painting-rel p zero D E (suc q) ()
  restr-painting-rel zero (suc k) D E (suc q) h a (b , c) =
    restr-layer-rel zero k D q h a b , restr-painting-rel 1 k D E q h (a , b) c
  restr-painting-rel (suc p) (suc k) D E (suc q) h a (b , c) =
    restr-layer-rel (suc p) k D q h a b , restr-painting-rel (p +2) k D E q h (a , b) c
```

In the successor case of `restr-layer-rel`, the left and right transports start at the same two-step restriction. Match their paths in the space of sections, then transport the painting relation along the resulting dependent path.

```agda
  restr-layer-rel {zero} p k D q h a b = tt
  restr-layer-rel {suc n} p k D q h {x} {y} a {u} {v} b =
    transport (λ i → painting-rel p k (D .pre .pre) (D .pre .fil)
      (match i) (source i) (target i)) start
    where
    module K = Twice n p k q h
    Γ = Σ[ Z ∈ U.Pre ⊤ (n +2) ] U.frame ⊤ p (k +2) Z
    E : Γ → Set
    E (Z , t) = Σ[ z ∈ H.frame p (k +2) (tr Z) ] frame-rel p (k +2) Z t z
    X : Γ → Set
    X (Z , _) = U.frame ⊤ p k (Z .pre .pre)
    Y : Γ → Set
    Y (Z , _) = H.frame p k (tr (Z .pre .pre))
    left : ∀ γ → X γ
    left (Z , t) = K.section Z t
    left' : ∀ γ → X γ
    left' (Z , t) = U.restr-frame ⊤ p k (Z .pre) 0 tt tt
      (U.restr-frame ⊤ p (suc k) Z (suc q) h tt t)
    right : ∀ γ → E γ → Y γ
    right (Z , _) (z , _) = H.restr-frame p k (tr (Z .pre)) q h
      (H.restr-frame p (suc k) (tr Z) 0 tt z)
    right' : ∀ γ → E γ → Y γ
    right' (Z , _) (z , _) = H.restr-frame p k (tr (Z .pre)) 0 tt
      (H.restr-frame p (suc k) (tr Z) (suc q) h z)
    rel : ∀ γ → X γ → Y γ → Set
    rel (Z , _) = frame-rel p k (Z .pre .pre)
    a₀ : ∀ γ e → rel γ (left γ) (right γ e)
    a₀ (Z , t) (z , w) = restr-frame-rel p k (Z .pre) q h (restr-frame-rel p (suc k) Z 0 tt w)
    a₁ : ∀ γ e → rel γ (left' γ) (right' γ e)
    a₁ (Z , t) (z , w) = restr-frame-rel p k (Z .pre) 0 tt
      (restr-frame-rel p (suc k) Z (suc q) h w)
    lhs : ∀ γ → left γ ≡ left' γ
    lhs (Z , t) = U.coh-frame ⊤ p k Z q h 0 tt tt tt t
    rhs : ∀ γ e → right γ e ≡ right' γ e
    rhs (Z , _) (z , _) i = fst (H.commute p k (tr Z) q h z i)

    match : PathP (λ i → rel (D , x) (lhs (D , x) i) (rhs (D , x) (y , a) i))
      (a₀ (D , x) (y , a)) (a₁ (D , x) (y , a))
    match = compareOver {Γ = Γ} {X = X} {Y = Y} E
      (λ γ → frames p (k +2) (fst γ) .fst (snd γ)) rel
      (λ γ → frames p k (fst γ .pre .pre)) left
      (λ z i j γ → K.rigidity (λ t Z w → z t (Z , w)) i j (fst γ) (snd γ))
      right left' right' lhs rhs a₀ a₁ (D , x) (y , a)

    source : (i : I) → U.painting ⊤ p k (D .pre .pre) (D .pre .fil) (lhs (D , x) i)
    source i = subst-filler (U.painting ⊤ p k (D .pre .pre) (D .pre .fil)) (lhs (D , x))
      (U.restr-painting ⊤ p k (D .pre) (D .fil) q h tt
        (U.restr-frame ⊤ p (suc k) D 0 tt tt x) (u tt)) i
    target : (i : I) → H.painting p k (tr (D .pre .pre))
      (family (D .pre .pre) (D .pre .fil)) (rhs (D , x) (y , a) i)
    target i = snd (H.commute p k (tr D) q h y i) v
    start = restr-painting-rel p k (D .pre) (D .fil) q h (restr-frame-rel p (suc k) D 0 tt a)
      {u tt} {H.decode p (suc k) (tr D) y v} b
```

## Inserting the history squares

The history consumes the first choice at each recursive call. Rows grow at the other end. The identity `reach` relates the states obtained in these two orders. Each state carries a [refinement](/Bonak/Parametricity/SST.lagda.md#truncation-level) that records the codes used for the colour type and fillers. The choices of squares are independent of these codes.

```agda
module Insert (ep : Endpoint) (U : Raw.Classifier) where
  open Raw using (State; Refinement; Carrier; ap)
    renaming (_≡_ to _≡ᵉ_; refl to same)
  open Squares using (Support; module Induction)
  open Limits
  open Fold ep using (row; d; s; centre; advance)
  module A = Raw.History U

  Data = Σ[ X ∈ State ] (Support X × Refinement X)
  P₀ : Data → Set₁
  P₀ u = Carrier (u .snd .snd)
  step : Data → Data
  step (X , w , R) = Raw.next X (centre w) , advance w , A.extend R (centre w)

  codes : ∀ n → Refinement (d n)
  codes zero = A.initialRefinement
  codes (suc n) = A.extend (codes n) (s n)

  ready : ℕ → Data
  ready n = d n , snd (row n) , codes n

  walk : ℕ → Data → Data
  walk zero u = u
  walk (suc n) u = walk n (step u)

  extend : ∀ n u {v} → v ≡ᵉ walk n u → step v ≡ᵉ walk (suc n) u
  extend zero u e = ap step e
  extend (suc n) u e = extend n (step u) e

  reach : ∀ n → ready n ≡ᵉ walk n (ready 0)
  reach zero = same
  reach (suc n) = extend n (ready 0) (reach n)

  insert : ∀ n u {v} → v ≡ᵉ walk n u → Iso (P₀ v) (A.stage n (u .snd .snd))
  insert zero u same = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  insert (suc n) (X , w , R) e =
    compose (insert n (step (X , w , R)) e)
      (contractΣ {B = λ c → A.stage n (A.extend R c)} (centre w)
        (Induction.contract ep w))

  bond : ∀ n u {v} (e : v ≡ᵉ walk n u) (x : P₀ (step v)) →
    A.drop n (u .snd .snd) (to (insert (suc n) u (extend n u e)) x) ≡
    to (insert n u e) (fst x)
  bond zero u same x = refl
  bond (suc n) u e x = cong (λ z → centre (u .snd .fst) , z) (bond n (step u) e x)
```

## Passing to the limit

The tower uses a [universe](/Bonak/Parametricity/Universe.lagda.md) `V` and the history uses a classifier `U`. The isomorphism `codes` identifies their codes, and `decodes` says they represent the same small types.

Scanning a tower gives a sequence of prefixes with reflexive bonds. In the reverse direction each bond reindexes the next family to the prefix constructed so far. The [shift](/Bonak/Lib/Limits.lagda.md#shifting-the-sequence) removes the empty prefix.

```agda
module Sequence (l : Leibniz) (V : Universe) (U : Raw.Classifier)
                (codes : Limits.Iso (Code V) (Raw.Code U))
                (decodes : ∀ c → Raw.El U (Limits.to codes c) ≡ El V c) where
  open import Agda.Builtin.Equality renaming (_≡_ to _≡ᵉ_; refl to same)
  open import Bonak.Lib.Identity using (line)
  open Limits
  module C = Correspondence (preimage l)
  module T = C.U.Tower ⊤ V
  import Bonak.Lib.Relations as Links
  import Bonak.Lib.Equiv as E

  module Scan where
    open T
    open import Bonak.Lib.Coinduction using () renaming (item to this; tail to next)
    B = PreAt
    R : ∀ n → B n → Set₁
    R n p = fullframe (toPre n p) → Code V
    cut : ∀ n → B (suc n) → B n
    cut n = fst
    L = Limit B cut

    W : ℕ → Set₁
    W n = Σ (B n) (ν→ n)
    step : ∀ n → W n → W (suc n)
    step n (p , v) = (p , this v) , next v
    scan : νTypes → ∀ n → W n
    scan v zero = tt* , v
    scan v (suc n) = step n (scan v n)

    out : νTypes → L
    out v = (λ n → fst (scan v n)) , λ n → same
```

The function `lift` rebases one filler over the chosen prefix. The second projection witnesses the next alignment, with its precise projection law.

```agda
    lift : ∀ n (p : B n) (q : B (suc n)) {t : B n} →
           fst q ≡ᵉ t → t ≡ᵉ p → Σ (R n p) (λ a → q ≡ᵉ (p , a))
    lift n ._ q same same = snd q , same

    module Unfold (c : L) where
      u = fst c
      h = snd c
      go : (n : ℕ) (p : B n) → u n ≡ᵉ p → ν→ n p
      this (go n p e) = fst (lift n p (u (suc n)) (h n) e)
      next (go n p e) = go (suc n) _ (snd (lift n p (u (suc n)) (h n) e))

    build : L → νTypes
    build c = Unfold.go c 0 tt* same

    eta : (v : νTypes) (n : ℕ) →
          Unfold.go (out v) n (fst (scan v n)) same ≡ snd (scan v n)
    this (eta v n i) = this (snd (scan v n))
    next (eta v n i) = eta v (suc n) i
```

## Compatibility of the reconstructed sequence

The second inverse law must also match the bond identities. The displayed square aligns the original bond with the reflexive bond of the reconstructed sequence.

```agda
    module _ (c : L) where
      open Unfold c
      Match : (n : ℕ) → W n → Set₁
      Match n (p , v) = Σ (u n ≡ᵉ p) λ e → go n p e ≡ᵉ v

      advance : ∀ n (w : W n) → Match n w → Match (suc n) (step n w)
      advance n (p , ._) (e , same) = snd (lift n p (u (suc n)) (h n) e) , same

      matches : ∀ n → Match n (scan (build c) n)
      matches zero = same , same
      matches (suc n) = advance n (scan (build c) n) (matches n)

      square : ∀ n (p t : B n) (q : B (suc n)) (b : fst q ≡ᵉ t) (e : t ≡ᵉ p) →
        PathP (λ i → fst (line (snd (lift n p q b e)) i) ≡ᵉ line e i) b same
      square n ._ ._ q same same = refl

      aligns : ∀ n (w : W n) (m : Match n w) →
        PathP (λ i → fst (line (fst (advance n w m)) i) ≡ᵉ line (fst m) i) (h n) same
      aligns n (p , ._) (e , same) = square n p (u n) (u (suc n)) (h n) e

      beta : c ≡ out (build c)
      fst (beta i) n = line (fst (matches n)) i
      snd (beta i) n = aligns n (scan (build c) n) (matches n) i

    agrees : Iso νTypes L
    agrees = iso out build (λ v → eta v 0) (λ c → sym (beta c))

  open Scan

  Prefixes : ℕ → Set₁
  Prefixes n = B (suc n)

  forget : ∀ n → Prefixes (suc n) → Prefixes n
  forget n = cut (suc n)

  asLimit : Iso T.νTypes (Limit Prefixes forget)
  asLimit = compose agrees (inverseIso (Shift.shift B cut))

  module H = C.H
  module K = Insert C.ep U
  module A = Raw.History U
```

## Translating a finite prefix

The comparison of frames works on decoded families. To reconstruct a history we must also retain each code. The path `aligned` identifies the result of erasing the translated codes with the row computed on decoded families. At a variable rank, [`extendAt-self`](/Bonak/Lib/Prefix.lagda.md#computing-with-a-family-extended-at-one-index) identifies the new family at its own index.

```agda
  Row : ℕ → Set₁
  Row n = Raw.Carrier (K.codes n)

  erase : ∀ n → Row n → H.Row n
  erase n = Raw.erase (K.codes n)

  decoded : ∀ n → Prefixes n → H.Row n
  decoded n a = H.base n (C.tr (T.toPre (suc n) a))

  frames : ∀ n a → H.B n (decoded n a) ≃ T.fullframe (T.toPre (suc n) a)
  frames n a = Links.equiv {R = C.frame-rel (suc n) 0 (T.toPre (suc n) a)}
    (C.frames (suc n) 0 (T.toPre (suc n) a))

  translate : ∀ n → Prefixes n → Row n
  aligned : ∀ n a → erase n (translate n a) ≡ decoded n a

  frameEquiv : ∀ n a → H.B n (erase n (translate n a)) ≃ T.fullframe (T.toPre (suc n) a)
  frameEquiv n a = compEquiv (E.pathToEquiv (cong (H.B n) (aligned n a))) (frames n a)

  translate zero (_ , G) = to codes (G tt)
  translate (suc n) (a , G) =
    translate n a , λ y → to codes (G (fst (frameEquiv n a) y))

  aligned zero (_ , G) = decodes (G tt)
  aligned (suc n) (a , G) = move ∙ adjust
    where
    p = aligned n a
    f = fst (frames n a)
    move : erase (suc n) (translate (suc n) (a , G)) ≡
      (decoded n a , λ y → Raw.El U (to codes (G (f y))))
    move i = p i , λ y →
      Raw.El U (to codes (G (f (transp (λ j → H.B n (p (i ∨ j))) i y))))
    adjust : (decoded n a , λ y → Raw.El U (to codes (G (f y)))) ≡
      decoded (suc n) (a , G)
    adjust i = decoded n a , λ y →
      (decodes (G (f y)) ∙ sym (extendAt-self ⊤ (suc n)
        (λ k → C.U.frame ⊤ k 0 (T.toPre (suc n) a)) (λ x → El V (G x)) (f y))) i

  Family : ∀ n → Row n → Set₁
  Family n b = H.B n (erase n b) → Raw.Code U

  new : ∀ n a → Iso (R (suc n) a) (Family n (translate n a))
  new n a = iso (λ G y → to codes (G (fst e y))) (λ G x → back codes (G (E.invEq e x)))
    (λ G i x → (left codes _ ∙ cong G (E.secEq e x)) i)
    (λ G i y → (right codes _ ∙ cong G (E.retEq e y)) i)
    where e = frameEquiv n a

  prefix : ∀ n → E.isEquiv (translate n)
  prefix zero = snd (equiv (iso (translate 0) (λ c → tt* , λ _ → back codes c)
    (λ a i → tt* , λ _ → left codes (snd a tt) i) (right codes)))
  prefix (suc n) = snd (equiv (total {F = R (suc n)} {G = Family n}
    (E.asIso (translate n , prefix n)) (new n)))
```

## The comparison square

Each finite comparison inserts the canonical square choices. The contraction of these choices supplies the inverse laws. The forward maps commute with the cuts at every rank.

```agda
  stage : ∀ n → Iso (Prefixes n) (A.Family n)
  stage n = compose (E.asIso (translate n , prefix n)) (K.insert n (K.ready 0) (K.reach n))

  commutes : ∀ n x →
    A.restrict n (to (stage (suc n)) x) ≡ to (stage n) (forget n x)
  commutes n x = K.bond n (K.ready 0) (K.reach n) (translate (suc n) x)

  reference : T.νTypes ≃ A.Limit
  reference = equiv (compose asLimit
    (Limits.map {Prefixes} {A.Family} forget A.restrict stage commutes))

  atRank : (x : T.νTypes) (n : ℕ) → fst (fst reference x) n ≡
    to (stage n) (fst (scan x (suc n)))
  atRank x n = refl

  comparisonEquiv : Nu.Tower.νTypes ⊤ V ≃ A.Limit
  comparisonEquiv = compEquiv (Faces.Proof.Compare.comparisonEquiv l ⊤ V) reference
```

## Forgetting unrestricted codes

When each code is a small type and decoding is the identity, forgetting the codes gives an equivalence with the original history. At rank zero this is the erasure of the refined prefix. Each successor keeps the same square and applies the equivalence to the remaining history.

```agda
private
  identityIso : {X : Set₁} → Limits.Iso X X
  identityIso = Limits.iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

classifierOf : Universe → Raw.Classifier
classifierOf V = Raw.classifier (Code V) (El V)

module Forget where
  open Limits
  open Raw using (State; Boundary; NaturalitySquare; Refinement; erase; HistoryAt)
  open Raw.History (classifierOf TypeUniverse)
  open import Bonak.Lib.Equiv using (isEquiv; asIso)
  open import Bonak.Lib.Sigma using (Σ-cong-equiv-fst)
  open import Bonak.Lib.Identity using (line)

  extendEquiv : ∀ {d : State} (R : Refinement d) → isEquiv (erase R) →
    (c : NaturalitySquare d) → isEquiv (erase (extend R c))
  extendEquiv {d} R e c =
    snd (Σ-cong-equiv-fst {B = λ x → Boundary d x → Set} (erase R , e))

  forgetEquiv : ∀ n {d : State} (R : Refinement d) → isEquiv (erase R) →
    isEquiv (forget n R)
  forgetEquiv zero R e = e
  forgetEquiv (suc n) {d} R e = snd (equiv
    (total {F = λ c → stage n (extend R c)} {G = λ c → HistoryAt n (Raw.next d c)}
      identityIso (λ c → asIso (forget n (extend R c) ,
        forgetEquiv n (extend R c) (extendEquiv R e c)))))

  finite : ∀ n → Iso (Family n) (HistoryAt n Raw.initial)
  finite n = asIso (forget n initialRefinement ,
    forgetEquiv n initialRefinement (snd (equiv (identityIso {Set}))))

  unrestricted : Raw.History.Limit (classifierOf TypeUniverse) ≃ Raw.SST
  unrestricted = equiv (Limits.map {Family} {λ n → HistoryAt n Raw.initial}
    restrict (λ n → Raw.truncate n Raw.initial) finite
      (λ n x → line (commutes n initialRefinement x)))
```

## Codes at each truncation height

At heights zero and one the history stores a set or groupoid record. The ν-type stores a pair of the underlying type and its truncation proof. Both conversions preserve the underlying type by computation. At all higher heights the codes coincide.

```agda
boundedCodes : ∀ h → Limits.Iso (Code (HTypeUniverse (suc h))) (Raw.Code (Raw.bounded h))
boundedCodes zero = Limits.iso
  (λ c → hset (fst c) (snd c)) (λ c → Dom c , isSetDom c)
  (λ _ → refl) (λ _ → refl)
boundedCodes (suc zero) = Limits.iso
  (λ c → hgpd (fst c) (snd c)) (λ c → GDom c , isGroupoidDom c)
  (λ _ → refl) (λ _ → refl)
boundedCodes (suc (suc h)) = identityIso

boundedEl : ∀ h c →
  Raw.El (Raw.bounded h) (Limits.to (boundedCodes h) c) ≡ El (HTypeUniverse (suc h)) c
boundedEl zero c = refl
boundedEl (suc zero) c = refl
boundedEl (suc (suc h)) c = refl
```

## Equivalence and equality

For any universe `V`, `ForUniverse.comparisonEquiv V` compares the tower with the [inverse limit](/Bonak/Lib/Limits.lagda.md#a-map-of-inverse-sequences) using the same codes. For unrestricted fillers we then forget the codes. For a truncation height $h$ we use `boundedCodes h` in the same comparison. In both cases univalence gives a path whose transport agrees with the forward map.

```agda
module Compare (l : Leibniz) where
  module ForUniverse (V : Universe) =
    Sequence l V (classifierOf V) identityIso (λ _ → refl)
  module S = ForUniverse TypeUniverse
  module Bounded (h : ℕ) =
    Sequence l (HTypeUniverse (suc h)) (Raw.bounded h) (boundedCodes h) (boundedEl h)

  reference : S.T.νTypes ≃ Raw.SST
  reference = compEquiv S.reference Forget.unrestricted

  atRank : (x : S.T.νTypes) (n : ℕ) → fst (fst reference x) n ≡
    Limits.to (Forget.finite n) (Limits.to (S.stage n) (fst (S.Scan.scan x (suc n))))
  atRank x n = refl

  νTypes≃SST : Nu.νTypes ⊤ ≃ Raw.SST
  νTypes≃SST = compEquiv S.comparisonEquiv Forget.unrestricted

  νTypes≡SST : Nu.νTypes ⊤ ≡ Raw.SST
  νTypes≡SST = ua νTypes≃SST

  νTypes≡SST-β : (x : Nu.νTypes ⊤) → transport νTypes≡SST x ≡ fst νTypes≃SST x
  νTypes≡SST-β = uaβ νTypes≃SST

  νhTypes≃SST≤ : ∀ h → Nu.νhTypes ⊤ h ≃ Raw.SST≤ h
  νhTypes≃SST≤ h = Bounded.comparisonEquiv h

  νhTypes≡SST≤ : ∀ h → Nu.νhTypes ⊤ h ≡ Raw.SST≤ h
  νhTypes≡SST≤ h = ua (νhTypes≃SST≤ h)

  νhTypes≡SST≤-β : ∀ h (x : Nu.νhTypes ⊤ h) →
    transport (νhTypes≡SST≤ h) x ≡ fst (νhTypes≃SST≤ h) x
  νhTypes≡SST≤-β h = uaβ (νhTypes≃SST≤ h)
```
