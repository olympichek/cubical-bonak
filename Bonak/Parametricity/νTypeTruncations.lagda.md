# Sets and groupoids as special cases of ν-types

The specializations of [ν-types](/Bonak/Parametricity/νType.lagda.md) to heights zero and one are equivalent to the [ν-sets](/Bonak/Truncations/νSet.lagda.md) and [ν-groupoids](/Bonak/Truncations/νGpd.lagda.md) over the same type of face labels. The labels are taken from the universe of fillers, so they form a set at height zero and a groupoid at height one. The equivalences use the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md). The bound is on the labels and fillers and not on the number of layers, so both results compare infinite towers.

## Matching observations

We first compare the towers with computed face identities. A [match](/Bonak/Lib/Coinduction.lagda.md#comparing-coinductive-systems) gives a path of input types and continues after each path of new families. The maps between a tower and the runs of its system preserve each observation by construction.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=4 --lossy-unification #-}
module Bonak.Parametricity.νTypeTruncations where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open import Bonak.Lib.Truncation
  using (isSet→isGroupoid; hset; hunit; hgpd; gunit; GDom; isSetDom; isGroupoidDom)
  renaming (Dom to HDom)
open Snoc
open import Bonak.Lib.LeProp
open import Bonak.Lib.Equiv using (_≃_; equiv; iso; pathToEquiv; compEquiv; ua; uaβ)
open import Bonak.Lib.Coinduction
open import Bonak.Parametricity.Universe using (module Class; HTypes; HType)
open import Bonak.Truncations.Coherence.Hexagon
  using (cohLayerP; Hexagon; isGroupoid→isPropHexagon; isSet→Hexagon)
open import Bonak.Parametricity.Leibniz using (SplitLeibniz; Leibniz; preimage)
import Bonak.Parametricity.νType as Nu
import Bonak.Parametricity.Proofs.FaceIdentities as Faces
import Bonak.Truncations.νSet
import Bonak.Truncations.νGpd

private
  record Related {X Y : Set₁} (x : X) (y : Y) (R : Set₁) : Set₁ where
    constructor relate
    field witness : R
  open Related

  prior : ∀ {X Y : Set₁} {x : X} {y : Y} {A : Set₁} {B : A → Set₁} →
    Related x y (Σ A B) → A
  prior a = fst (witness a)

  added : ∀ {X Y : Set₁} {x : X} {y : Y} {A : Set₁} {B : A → Set₁}
    (a : Related x y (Σ A B)) → B (prior a)
  added a = snd (witness a)

  compareRuns : {s t : System} {X : Set₁} → Match s t → Run t ≃ X → Run s ≃ X
  compareRuns m = compEquiv (pathToEquiv (cong Run (sameSystem m)))
```

Each witness of `Related` retains both endpoints as indices. Agda can then infer the prefixes and filler families in recursive calls. For a nonempty prefix, `prior` gives the preceding comparison and `added` gives the path of the last family.

## Extending a path of families

A new family extends to all indices by returning the unit code away from its own index. Both towers extend their families in this way, each with its own type of codes. The [computation of decoding after extension](/Bonak/Lib/Prefix.lagda.md#computing-with-a-family-extended-at-one-index) corrects the two endpoints at variable indices.

```agda
private
  extendFamily : ∀ {A C : Set₁} (a : A) (el : A → Set) (c : C) (decode : C → Set)
    (e : el a ≡ decode c) (n : ℕ) (Q : ℕ → I → Set) {E : Q n i0 → A} {G : Q n i1 → C} →
    PathP (λ i → Q n i → Set) (λ x → el (E x)) (λ x → decode (G x)) →
    (p : ℕ) → PathP (λ i → Q p i → Set)
      (λ x → el (extendAt a n (λ k → Q k i0) E p x))
      (λ x → decode (extendAt c n (λ k → Q k i1) G p x))
  extendFamily a el c decode e n Q {E} {G} h p i = hcomp′
    (λ j → λ { (i = i0) → λ x → extendAt-map a el n (λ k → Q k i0) E p x j
              ; (i = i1) → λ x → extendAt-map c decode n (λ k → Q k i1) G p x j })
    (extendAt (e i) n (λ k → Q k i) (h i) p)
```

## Sets

At height zero, the fillers have type `HType 0`. Conversion to `HSet₀` pairs each carrier with its sethood witness.

```agda
module SetComparison (law : SplitLeibniz) (L : HType 0) where
  open Class (HTypes 0) using (Dom; `⊤)
  T = Dom L
  module U = Faces.Computed (HTypes 0) law
  module A = U.Tower L
  module V = Bonak.Truncations.νSet T
  open V using (PreAt; fullframe; toPre; νSet→; this; next; νSets)

  pack : HType 0 → V.HSet₀
  pack c = hset (fst c) (snd c)

  tree : ∀ {k} → PreAt k → System
  Input (tree {k} p) = HDom (fullframe (toPre k p)) → HType 0
  after (tree p) a = tree (p , λ x → pack (a x))

  read : ∀ {k} {p : PreAt k} → Run (tree p) → νSet→ k p
  this (read r) x = pack (item r x)
  next (read r) = read (tail r)

  write : ∀ {k} {p : PreAt k} → νSet→ k p → Run (tree p)
  item (write r) x = HDom (this r x) , isSetDom (this r x)
  tail (write r) = write (next r)

  read-write : ∀ {k} {p : PreAt k} → (r : νSet→ k p) → read (write r) ≡ r
  this (read-write r i) = this r
  next (read-write r i) = read-write (next r) i

  write-read : ∀ {k} {p : PreAt k} → (r : Run (tree p)) → write (read r) ≡ r
  item (write-read r i) = item r
  tail (write-read r i) = write-read (tail r) i

  Run≃νSets : Run (tree {zero} tt*) ≃ νSets
  Run≃νSets = equiv (iso read write write-read read-write)

  Links : {n : ℕ} → U.Pre L n → V.Pre n → Set₁
  Joined : {n : ℕ} → U.Pre L n → V.Pre n → Set₁
  Joined D B = Related D B (Links D B)

  frame-path : ∀ {n} (p k : ℕ) {D : U.Pre L n} {B : V.Pre n} → Joined D B →
      Dom (U.frame L p k D) ≡ HDom (V.frame p k B)
  Family : ∀ {n} {D : U.Pre L n} {B : V.Pre n} → Joined D B → U.Fil L D → V.Fil B → Set₁
  Family a E G = Related E G ((p : ℕ) → PathP (λ i → frame-path p 0 a i → Set)
    (λ x → Dom (E p x)) (λ x → HDom (G p x)))
  Links {zero} D B = Unit*
  Links {suc n} D B = Σ[ a ∈ Joined (D .pre) (B .pre) ] Family a (D .fil) (B .fil)

  painting-path : ∀ {n} (p k : ℕ) {D : U.Pre L n} {B : V.Pre n} (a : Joined D B)
      {E : U.Fil L D} {G : V.Fil B} → Family a E G →
      PathP (λ i → frame-path p k a i → Set) (λ d → Dom (U.painting L p k D E d))
        (λ d → HDom (V.painting p k B G d))

  layer-path : ∀ {n} (p k : ℕ) {D : U.Pre L n} {B : V.Pre n} (a : Joined D B) →
      PathP (λ i → frame-path p (k +1) a i → Set)
        (λ d → Dom (U.layer L p k D d)) (λ d → HDom (V.layer p k B d))

  restr-frame-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +1)} {B : V.Pre (n +1)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (ε : T) →
       PathP (λ i → frame-path p (k +1) a i → frame-path p k (prior a) i)
         (U.restr-frame L p k D q h ε) (V.restr-frame p k B q h ε)

  restr-painting-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +1)} {B : V.Pre (n +1)}
    (a : Joined D B)
       {E : U.Fil L D} {G : V.Fil B} (b : Family a E G)
       (q : ℕ) .(h : q ≤ k) (ε : T) →
       PathP (λ i → (d : frame-path p (k +1) a i) → painting-path p (k +1) a b i d →
                painting-path p k (prior a) (added a) i (restr-frame-path p k a q h ε i d))
         (U.restr-painting L p k D E q h ε) (V.restr-painting p k B G q h ε)

  restr-layer-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +1)} {B : V.Pre (n +1)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (ε : T) →
       PathP (λ i → (d : frame-path p (k +2) a i) → layer-path p (k +1) a i d →
                layer-path p k (prior a) i (restr-frame-path p (k +1) a (q +1) h ε i d))
         (U.restr-layer L p k D q h ε) (V.restr-layer p k B q h ε)

  coh-frame-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +2)} {B : V.Pre (n +2)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) (ε ω : T) →
       PathP (λ i → (d : frame-path p (k +2) a i) →
         restr-frame-path p k (prior a) q h ε i
           (restr-frame-path p (k +1) a r (g ↕ ↑ h) ω i d) ≡
         restr-frame-path p k (prior a) r (g ↕ h) ω i
           (restr-frame-path p (k +1) a (q +1) h ε i d))
         (U.coh-frame L p k D q h r g ε ω) (V.coh-frame p k B q h r g ε ω)

  coh-painting-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +2)} {B : V.Pre (n +2)} (a : Joined D B)
       {E : U.Fil L D} {G : V.Fil B} (b : Family a E G)
       (q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) (ε ω : T) →
       PathP (λ i → (d : frame-path p (k +2) a i) (x : painting-path p (k +2) a b i d) →
         PathP (λ j → painting-path p k (prior (prior a)) (added (prior a)) i
           (coh-frame-path p k a q h r g ε ω i d j))
           (restr-painting-path p k (prior a) (added a) q h ε i _
             (restr-painting-path p (k +1) a b r (g ↕ ↑ h) ω i d x))
           (restr-painting-path p k (prior a) (added a) r (g ↕ h) ω i _
             (restr-painting-path p (k +1) a b (q +1) h ε i d x)))
         (U.coh-painting L p k D E q h r g ε ω) (V.coh-painting p k B G q h r g ε ω)

  coh-layer-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +2)} {B : V.Pre (n +2)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) (ε ω : T) →
       PathP (λ i → (d : frame-path p (k +3) a i) (x : layer-path p (k +2) a i d) →
         PathP (λ j → layer-path p k (prior (prior a)) i
           (coh-frame-path p (k +1) a (q +1) h (r +1) g ε ω i d j))
           (restr-layer-path p k (prior a) q h ε i _
             (restr-layer-path p (k +1) a r (g ↕ ↑ h) ω i d x))
           (restr-layer-path p k (prior a) r (g ↕ h) ω i _
             (restr-layer-path p (k +1) a (q +1) h ε i d x)))
         (U.coh-layer L p k D q h r g ε ω) (V.coh-layer p k B q h r g ε ω)
```

## Component paths

The frame step pairs two dependent paths. A painting moves one layer across the cut, so its recursive argument follows the same pair.

```agda
  frame-path zero k a i = ⊤
  frame-path (suc p) k a i = Σ (frame-path p (suc k) a i) (layer-path p k a i)
  painting-path p zero a b i = witness b p i
  painting-path p (suc k) a b i d =
    Σ (layer-path p k a i d) (λ l → painting-path (suc p) k a b i (d , l))
  layer-path {zero} p k a i d = ⊤
  layer-path {suc n} p k a i d =
    (ε : T) → painting-path p k (prior a) (added a) i (restr-frame-path p k a 0 tt ε i d)

  restr-frame-path zero k a q h ε i d = tt
  restr-frame-path (suc p) k a q h ε i (d , l) =
    restr-frame-path p (suc k) a (suc q) h ε i d , restr-layer-path p k a q h ε i d l

  restr-painting-path p k a b zero h ε i d (l , _) = l ε
  restr-painting-path p zero a b (suc q) ()
  restr-painting-path p (suc k) a b (suc q) h ε i d (l , x) =
    restr-layer-path p k a q h ε i d l , restr-painting-path (suc p) k a b q h ε i (d , l) x

  restr-layer-path {zero} p k a q h ε i d l = tt
  restr-layer-path {suc n} p k a q h ε i d l ω =
    subst (painting-path p k (prior (prior a)) (added (prior a)) i)
      (coh-frame-path p k a q h 0 tt ε ω i d)
      (restr-painting-path p k (prior a) (added a) q h ε i _ (l ω))

  coh-frame-path zero k a q h r g ε ω i d = refl
  coh-frame-path (suc p) k a q h r g ε ω i (d , l) = λ j →
    coh-frame-path p (suc k) a (suc q) h (suc r) g ε ω i d j
      , coh-layer-path p k a q h r g ε ω i d l j

  coh-painting-path p k a b q h zero g ε ω i d (l , x) =
    subst-filler (painting-path p k (prior (prior a)) (added (prior a)) i)
      (coh-frame-path p k a q h 0 tt ε ω i d)
      (restr-painting-path p k (prior a) (added a) q h ε i _ (l ω))
  coh-painting-path p k a b zero h (suc r) ()
  coh-painting-path p zero a b (suc q) ()
  coh-painting-path p (suc k) a b (suc q) h (suc r) g ε ω i d (l , x) = λ j →
    coh-layer-path p k a q h r g ε ω i d l j
      , coh-painting-path (suc p) k a b q h r g ε ω i (d , l) x j
```

## The set hexagon

Transport the reference filling along the path of hexagon boundaries. The final type of fillings is a proposition because a set is a groupoid.

```agda
  coh-layer-path {zero} p k a q h r g ε ω i d l = λ _ → tt
  coh-layer-path {suc n} p k {D} {B} a q h r g ε ω i d l = funExtP λ θ →
    cohLayerP
      {P = painting-path p k (prior a₂) (added a₂) i}
      {S = restr-frame-path p k a₂ 0 tt θ i}
      {F = restr-painting-path p k a₂ (added a₁) q h ε i}
      {G = restr-painting-path p k a₂ (added a₁) r (g ↕ h) ω i}
      (coh-painting-path p k a₁ (added a) q h r g ε ω i _ (l θ))
      (join θ i d)
    where
    a₁ = prior a
    a₂ = prior a₁

    H : T → (j : I) → frame-path p (k +3) a j → Set
    H θ j w = Hexagon
      (restr-frame-path p k a₂ q h ε j)
      (restr-frame-path p k a₂ r (g ↕ h) ω j)
      (restr-frame-path p k a₂ 0 tt θ j)
      (coh-frame-path p (k +1) a r (g ↕ ↑ h) 0 tt ω θ j w)
      (coh-frame-path p (k +1) a (q +1) h 0 tt ε θ j w)
      (coh-frame-path p (k +1) a (q +1) h (r +1) g ε ω j w)
      (coh-frame-path p k a₁ q h r g ε ω j (restr-frame-path p (k +2) a 0 tt θ j w))
      (coh-frame-path p k a₁ q h 0 tt ε θ j
        (restr-frame-path p (k +2) a (r +1) (g ↕ ↑ h) ω j w))
      (coh-frame-path p k a₁ r (g ↕ h) 0 tt ω θ j
        (restr-frame-path p (k +2) a (q +2) h ε j w))
    left : (θ : T) → (w : frame-path p (k +3) a i0) → H θ i0 w
    left θ w = U.Close.fill n p k q h r g L D w (U.labs ε ω θ)
    right : (θ : T) → (w : frame-path p (k +3) a i1) → H θ i1 w
    right θ w = isSet→Hexagon
      {Q = V.restr-frame p k (B .pre .pre) q h ε}
      {R = V.restr-frame p k (B .pre .pre) r (g ↕ h) ω}
      {S = V.restr-frame p k (B .pre .pre) 0 tt θ}
      (isSetDom (V.frame p k (B .pre .pre .pre)))

    join : (θ : T) → PathP (λ j → (w : frame-path p (k +3) a j) → H θ j w) (left θ) (right θ)
    join θ = toPathP (λ j w → isGroupoid→isPropHexagon
      {Q = V.restr-frame p k (B .pre .pre) q h ε}
      {R = V.restr-frame p k (B .pre .pre) r (g ↕ h) ω}
      {S = V.restr-frame p k (B .pre .pre) 0 tt θ}
      (isSet→isGroupoid (isSetDom (V.frame p k (B .pre .pre .pre))))
      (transport (λ j → (w : frame-path p (k +3) a j) → H θ j w) (left θ) w) (right θ w) j)

  match : ∀ {n} (D : A.PreAt n) (B : V.PreAt n) → Joined (A.toPre n D) (V.toPre n B) →
          Match (A.tree n D) (tree B)
  inputs (match {n} D B a) i = frame-path n 0 a i → HType 0
  extend (match {n} D B a) {x} {y} h =
    match (D , x) (B , λ z → pack (y z))
      (relate (a , relate (extendFamily `⊤ Dom hunit HDom refl n (λ k i → frame-path k 0 a i)
        {E = x} {G = λ z → pack (y z)} (λ i z → h i z .fst))))

  Computed≃νSets : A.νTypes ≃ V.νSets
  Computed≃νSets = compareRuns (match {zero} tt* tt* (relate tt*)) Run≃νSets
```

## Groupoids

At height one, the fillers have type `HType 1` and each family carries a groupoid witness. The groupoid restriction has a different proof of layer coherence, so its endpoints are checked separately.

```agda
module GroupoidComparison (law : SplitLeibniz) (L : HType 1) where
  open Class (HTypes 1) using (Dom; `⊤)
  T = Dom L
  module U = Faces.Computed (HTypes 1) law
  module A = U.Tower L
  module V = Bonak.Truncations.νGpd T
  open V using (PreAt; fullframe; toPre; νGpd→; this; next; νGpds)

  pack : HType 1 → V.HGpd₀
  pack c = hgpd (fst c) (snd c)

  tree : ∀ {k} → PreAt k → System
  Input (tree {k} p) = GDom (fullframe (toPre k p)) → HType 1
  after (tree p) a = tree (p , λ x → pack (a x))

  read : ∀ {k} {p : PreAt k} → Run (tree p) → νGpd→ k p
  this (read r) x = pack (item r x)
  next (read r) = read (tail r)

  write : ∀ {k} {p : PreAt k} → νGpd→ k p → Run (tree p)
  item (write r) x = GDom (this r x) , isGroupoidDom (this r x)
  tail (write r) = write (next r)

  read-write : ∀ {k} {p : PreAt k} → (r : νGpd→ k p) → read (write r) ≡ r
  this (read-write r i) = this r
  next (read-write r i) = read-write (next r) i

  write-read : ∀ {k} {p : PreAt k} → (r : Run (tree p)) → write (read r) ≡ r
  item (write-read r i) = item r
  tail (write-read r i) = write-read (tail r) i

  Run≃νGpds : Run (tree {zero} tt*) ≃ νGpds
  Run≃νGpds = equiv (iso read write write-read read-write)

  Links : {n : ℕ} → U.Pre L n → V.Pre n → Set₁
  Joined : {n : ℕ} → U.Pre L n → V.Pre n → Set₁
  Joined D B = Related D B (Links D B)

  frame-path : ∀ {n} (p k : ℕ) {D : U.Pre L n} {B : V.Pre n} → Joined D B →
      Dom (U.frame L p k D) ≡ GDom (V.frame p k B)
  Family : ∀ {n} {D : U.Pre L n} {B : V.Pre n} → Joined D B → U.Fil L D → V.Fil B → Set₁
  Family a E G = Related E G ((p : ℕ) → PathP (λ i → frame-path p 0 a i → Set)
    (λ x → Dom (E p x)) (λ x → GDom (G p x)))
  Links {zero} D B = Unit*
  Links {suc n} D B = Σ[ a ∈ Joined (D .pre) (B .pre) ] Family a (D .fil) (B .fil)

  painting-path : ∀ {n} (p k : ℕ) {D : U.Pre L n} {B : V.Pre n} (a : Joined D B)
      {E : U.Fil L D} {G : V.Fil B} → Family a E G →
      PathP (λ i → frame-path p k a i → Set) (λ d → Dom (U.painting L p k D E d))
        (λ d → GDom (V.painting p k B G d))

  layer-path : ∀ {n} (p k : ℕ) {D : U.Pre L n} {B : V.Pre n} (a : Joined D B) →
      PathP (λ i → frame-path p (k +1) a i → Set)
        (λ d → Dom (U.layer L p k D d)) (λ d → GDom (V.layer p k B d))

  restr-frame-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +1)} {B : V.Pre (n +1)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (ε : T) →
       PathP (λ i → frame-path p (k +1) a i → frame-path p k (prior a) i)
         (U.restr-frame L p k D q h ε) (V.restr-frame p k B q h ε)

  restr-painting-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +1)} {B : V.Pre (n +1)}
    (a : Joined D B)
       {E : U.Fil L D} {G : V.Fil B} (b : Family a E G)
       (q : ℕ) .(h : q ≤ k) (ε : T) →
       PathP (λ i → (d : frame-path p (k +1) a i) → painting-path p (k +1) a b i d →
                painting-path p k (prior a) (added a) i (restr-frame-path p k a q h ε i d))
         (U.restr-painting L p k D E q h ε) (V.restr-painting p k B G q h ε)

  restr-layer-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +1)} {B : V.Pre (n +1)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (ε : T) →
       PathP (λ i → (d : frame-path p (k +2) a i) → layer-path p (k +1) a i d →
                layer-path p k (prior a) i (restr-frame-path p (k +1) a (q +1) h ε i d))
         (U.restr-layer L p k D q h ε) (V.restr-layer p k B q h ε)

  coh-frame-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +2)} {B : V.Pre (n +2)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) (ε ω : T) →
       PathP (λ i → (d : frame-path p (k +2) a i) →
         restr-frame-path p k (prior a) q h ε i
           (restr-frame-path p (k +1) a r (g ↕ ↑ h) ω i d) ≡
         restr-frame-path p k (prior a) r (g ↕ h) ω i
           (restr-frame-path p (k +1) a (q +1) h ε i d))
         (U.coh-frame L p k D q h r g ε ω) (V.coh-frame p k B q h r g ε ω)

  coh-painting-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +2)} {B : V.Pre (n +2)} (a : Joined D B)
       {E : U.Fil L D} {G : V.Fil B} (b : Family a E G)
       (q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) (ε ω : T) →
       PathP (λ i → (d : frame-path p (k +2) a i) (x : painting-path p (k +2) a b i d) →
         PathP (λ j → painting-path p k (prior (prior a)) (added (prior a)) i
           (coh-frame-path p k a q h r g ε ω i d j))
           (restr-painting-path p k (prior a) (added a) q h ε i _
             (restr-painting-path p (k +1) a b r (g ↕ ↑ h) ω i d x))
           (restr-painting-path p k (prior a) (added a) r (g ↕ h) ω i _
             (restr-painting-path p (k +1) a b (q +1) h ε i d x)))
         (U.coh-painting L p k D E q h r g ε ω) (V.coh-painting p k B G q h r g ε ω)

  coh-layer-path : ∀ {n} (p k : ℕ) {D : U.Pre L (n +2)} {B : V.Pre (n +2)} (a : Joined D B)
       (q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) (ε ω : T) →
       PathP (λ i → (d : frame-path p (k +3) a i) (x : layer-path p (k +2) a i d) →
         PathP (λ j → layer-path p k (prior (prior a)) i
           (coh-frame-path p (k +1) a (q +1) h (r +1) g ε ω i d j))
           (restr-layer-path p k (prior a) q h ε i _
             (restr-layer-path p (k +1) a r (g ↕ ↑ h) ω i d x))
           (restr-layer-path p k (prior a) r (g ↕ h) ω i _
             (restr-layer-path p (k +1) a (q +1) h ε i d x)))
         (U.coh-layer L p k D q h r g ε ω) (V.coh-layer p k B q h r g ε ω)
```

## Component paths for groupoids

The component paths have the same endpoints as in the two recursive definitions. The second projection of a painting follows the first layer along its path.

```agda
  frame-path zero k a i = ⊤
  frame-path (suc p) k a i = Σ (frame-path p (suc k) a i) (layer-path p k a i)
  painting-path p zero a b i = witness b p i
  painting-path p (suc k) a b i d =
    Σ (layer-path p k a i d) (λ l → painting-path (suc p) k a b i (d , l))
  layer-path {zero} p k a i d = ⊤
  layer-path {suc n} p k a i d =
    (ε : T) → painting-path p k (prior a) (added a) i (restr-frame-path p k a 0 tt ε i d)

  restr-frame-path zero k a q h ε i d = tt
  restr-frame-path (suc p) k a q h ε i (d , l) =
    restr-frame-path p (suc k) a (suc q) h ε i d , restr-layer-path p k a q h ε i d l

  restr-painting-path p k a b zero h ε i d (l , _) = l ε
  restr-painting-path p zero a b (suc q) ()
  restr-painting-path p (suc k) a b (suc q) h ε i d (l , x) =
    restr-layer-path p k a q h ε i d l , restr-painting-path (suc p) k a b q h ε i (d , l) x

  restr-layer-path {zero} p k a q h ε i d l = tt
  restr-layer-path {suc n} p k a q h ε i d l ω =
    subst (painting-path p k (prior (prior a)) (added (prior a)) i)
      (coh-frame-path p k a q h 0 tt ε ω i d)
      (restr-painting-path p k (prior a) (added a) q h ε i _ (l ω))

  coh-frame-path zero k a q h r g ε ω i d = refl
  coh-frame-path (suc p) k a q h r g ε ω i (d , l) = λ j →
    coh-frame-path p (suc k) a (suc q) h (suc r) g ε ω i d j
      , coh-layer-path p k a q h r g ε ω i d l j

  coh-painting-path p k a b q h zero g ε ω i d (l , x) =
    subst-filler (painting-path p k (prior (prior a)) (added (prior a)) i)
      (coh-frame-path p k a q h 0 tt ε ω i d)
      (restr-painting-path p k (prior a) (added a) q h ε i _ (l ω))
  coh-painting-path p k a b zero h (suc r) ()
  coh-painting-path p zero a b (suc q) ()
  coh-painting-path p (suc k) a b (suc q) h (suc r) g ε ω i d (l , x) = λ j →
    coh-layer-path p k a q h r g ε ω i d l j
      , coh-painting-path (suc p) k a b q h r g ε ω i (d , l) x j
```

## The groupoid hexagon

The final filling here is the recursively computed `coh2-frame`. Uniqueness of a filling with fixed boundary in a groupoid identifies it with the transported reference filling.

```agda
  coh-layer-path {zero} p k a q h r g ε ω i d l = λ _ → tt
  coh-layer-path {suc n} p k {D} {B} a q h r g ε ω i d l = funExtP λ θ →
    cohLayerP
      {P = painting-path p k (prior a₂) (added a₂) i}
      {S = restr-frame-path p k a₂ 0 tt θ i}
      {F = restr-painting-path p k a₂ (added a₁) q h ε i}
      {G = restr-painting-path p k a₂ (added a₁) r (g ↕ h) ω i}
      (coh-painting-path p k a₁ (added a) q h r g ε ω i _ (l θ))
      (join θ i d)
    where
    a₁ = prior a
    a₂ = prior a₁

    H : T → (j : I) → frame-path p (k +3) a j → Set
    H θ j w = Hexagon
      (restr-frame-path p k a₂ q h ε j)
      (restr-frame-path p k a₂ r (g ↕ h) ω j)
      (restr-frame-path p k a₂ 0 tt θ j)
      (coh-frame-path p (k +1) a r (g ↕ ↑ h) 0 tt ω θ j w)
      (coh-frame-path p (k +1) a (q +1) h 0 tt ε θ j w)
      (coh-frame-path p (k +1) a (q +1) h (r +1) g ε ω j w)
      (coh-frame-path p k a₁ q h r g ε ω j (restr-frame-path p (k +2) a 0 tt θ j w))
      (coh-frame-path p k a₁ q h 0 tt ε θ j
        (restr-frame-path p (k +2) a (r +1) (g ↕ ↑ h) ω j w))
      (coh-frame-path p k a₁ r (g ↕ h) 0 tt ω θ j
        (restr-frame-path p (k +2) a (q +2) h ε j w))
    left : (θ : T) → (w : frame-path p (k +3) a i0) → H θ i0 w
    left θ w = U.Close.fill n p k q h r g L D w (U.labs ε ω θ)
    right : (θ : T) → (w : frame-path p (k +3) a i1) → H θ i1 w
    right θ w = V.coh2-frame p k B q h r g 0 tt ε ω θ w

    join : (θ : T) → PathP (λ j → (w : frame-path p (k +3) a j) → H θ j w) (left θ) (right θ)
    join θ = toPathP (λ j w → isGroupoid→isPropHexagon
      {Q = V.restr-frame p k (B .pre .pre) q h ε}
      {R = V.restr-frame p k (B .pre .pre) r (g ↕ h) ω}
      {S = V.restr-frame p k (B .pre .pre) 0 tt θ}
      (isGroupoidDom (V.frame p k (B .pre .pre .pre)))
      (transport (λ j → (w : frame-path p (k +3) a j) → H θ j w) (left θ) w) (right θ w) j)

  match : ∀ {n} (D : A.PreAt n) (B : V.PreAt n) → Joined (A.toPre n D) (V.toPre n B) →
          Match (A.tree n D) (tree B)
  inputs (match {n} D B a) i = frame-path n 0 a i → HType 1
  extend (match {n} D B a) {x} {y} h =
    match (D , x) (B , λ z → pack (y z))
      (relate (a , relate (extendFamily `⊤ Dom gunit GDom refl n (λ k i → frame-path k 0 a i)
        {E = x} {G = λ z → pack (y z)} (λ i z → h i z .fst))))

  Computed≃νGpds : A.νTypes ≃ V.νGpds
  Computed≃νGpds = compareRuns (match {zero} tt* tt* (relate tt*)) Run≃νGpds
```

## Equivalences and equalities

Use [contractibility of the face identities](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md#the-comparison-theorem) to remove the explicit stream of choices and compose with the corresponding match. Univalence gives paths of types. Transport along either path acts by the forward map of the equivalence.

```agda
module Compare (l : Leibniz) where
  open Bonak.Truncations.νSet using (νSets)
  open Bonak.Truncations.νGpd using (νGpds)

  νhTypes₀≃νSets : (T : HType 0) → Nu.νhTypes 0 T ≃ νSets (fst T)
  νhTypes₀≃νSets T = compEquiv (Faces.Compare.νTypes≃Computed l (HTypes 0) T)
    (SetComparison.Computed≃νSets (preimage l) T)

  νhTypes₁≃νGpds : (T : HType 1) → Nu.νhTypes 1 T ≃ νGpds (fst T)
  νhTypes₁≃νGpds T = compEquiv (Faces.Compare.νTypes≃Computed l (HTypes 1) T)
    (GroupoidComparison.Computed≃νGpds (preimage l) T)

  νhTypes₀≡νSets : (T : HType 0) → Nu.νhTypes 0 T ≡ νSets (fst T)
  νhTypes₀≡νSets T = ua (νhTypes₀≃νSets T)

  νhTypes₁≡νGpds : (T : HType 1) → Nu.νhTypes 1 T ≡ νGpds (fst T)
  νhTypes₁≡νGpds T = ua (νhTypes₁≃νGpds T)

  νhTypes₀≡νSets-β : (T : HType 0) (x : Nu.νhTypes 0 T) →
    transport (νhTypes₀≡νSets T) x ≡ fst (νhTypes₀≃νSets T) x
  νhTypes₀≡νSets-β T = uaβ (νhTypes₀≃νSets T)

  νhTypes₁≡νGpds-β : (T : HType 1) (x : Nu.νhTypes 1 T) →
    transport (νhTypes₁≡νGpds T) x ≡ fst (νhTypes₁≃νGpds T) x
  νhTypes₁≡νGpds-β T = uaβ (νhTypes₁≃νGpds T)
```
