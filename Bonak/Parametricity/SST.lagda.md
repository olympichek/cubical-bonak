# Augmented semi-simplicial types

The history construction produces `SST` for arbitrary small fillers and `SST≤ h` for fillers of truncation level $h$. Both allow infinitely many layers. The construction records choices of naturality squares. The [proof that the choices are contractible](/Bonak/Parametricity/Proofs/HistorySquares.lagda.md#contractibility-after-every-finite-history) uses the Leibniz principle.

We use [inductive identities](/Bonak/Lib/Identity.lagda.md) for transport in a history. This makes transport along reflexivity compute even for a variable family.

```agda
module Bonak.Parametricity.SST where

open import Bonak.Lib.Prelude using (lzero)
open import Bonak.Lib.Truncation using (HSet; HGpd; Dom; GDom; isNType)
import Bonak.Lib.Limits as Limits
open import Bonak.Lib.Identity public using (ℕ; zero; suc; Σ; _,_; fst; snd;
  _≡_; refl; subst; ap; sym; _∙_)
```

## Prefixes and boundaries

A state supplies a type `Pre` of prefixes, a family `Boundary` of boundaries and maps `Hom` acting on them. Given a filler family, `merge` adds its labels to the prefix. The projection `proj` forgets those labels, and `restr` is its action on boundaries. The square says that applying a map and then forgetting gives the same boundary as forgetting and then applying the underlying map.

```agda
record State : Set₂ where
  field
    Pre : Set₁
    Boundary : Pre → Set
    Hom : Pre → Pre → Set
    act : (p q : Pre) → Hom p q → Boundary p → Boundary q
    merge : (p : Pre) → (Boundary p → Set) → Pre
    proj : (p : Pre) (X : Boundary p → Set) → Hom (merge p X) p

  restr : (p : Pre) (X : Boundary p → Set) → Boundary (merge p X) → Boundary p
  restr p X = act (merge p X) p (proj p X)

  Cell : (p q : Pre) → Hom p q → (Boundary p → Set) → (Boundary q → Set) → Set
  Cell p q f X Y = (t : Boundary p) → X t → Y (act p q f t)

  field
    lift : (p q : Pre) (f : Hom p q) (X : Boundary p → Set) (Y : Boundary q → Set) →
           Cell p q f X Y → Hom (merge p X) (merge q Y)

  NaturalitySquare : Set₁
  NaturalitySquare =
    (p q : Pre) (f : Hom p q) (X : Boundary p → Set) (Y : Boundary q → Set)
    (a : Cell p q f X Y) (z : Boundary (merge p X)) →
    act p q f (restr p X z) ≡
      restr q Y (act (merge p X) (merge q Y) (lift p q f X Y a) z)

  NextPre : Set₁
  NextPre = Σ Pre (λ p → Boundary p → Set)

  NextBoundary : NextPre → Set
  NextBoundary (p , X) = Σ (Boundary (merge p X)) (λ z → X (restr p X z))

  NextHom : NextPre → NextPre → Set
  NextHom (p , X) (q , Y) = Σ (Hom p q) (λ f → Cell p q f X Y)
```

The witness of `NaturalitySquare` transports the last label along the boundary map. The next merge pairs each old label with the label of its cone.

```agda
  module Advance (s : NaturalitySquare) where
    cell : (p q : Pre) (X : Boundary p → Set) (Y : Boundary q → Set)
           (f : Hom p q) (a : Cell p q f X Y) (z : Boundary (merge p X)) →
           X (restr p X z) → Y (restr q Y (act (merge p X) (merge q Y) (lift p q f X Y a) z))
    cell p q X Y f a z t = subst Y (s p q f X Y a z) (a (restr p X z) t)

    action : (u v : NextPre) → NextHom u v → NextBoundary u → NextBoundary v
    action (p , X) (q , Y) (f , a) (z , t) =
      act (merge p X) (merge q Y) (lift p q f X Y a) z , cell p q X Y f a z t

    nextMerge : (u : NextPre) → (NextBoundary u → Set) → NextPre
    nextMerge (p , X) J = merge p X , λ z → Σ (X (restr p X z)) (λ t → J (z , t))

open State public

next : (d : State) → NaturalitySquare d → State
Pre (next d s) = NextPre d
Boundary (next d s) = NextBoundary d
Hom (next d s) = NextHom d
act (next d s) = Advance.action d s
merge (next d s) = Advance.nextMerge d s
proj (next d s) (p , X) J = proj d p X , λ _ v → fst v
lift (next d s) (p , X) (q , Y) (f , a) J K b =
  lift d p q f X Y a , λ z w →
    Advance.cell d s p q X Y f a z (fst w) , b (z , fst w) (snd w)
```

At the initial state a boundary is just a colour. The first merge pairs a colour with a vertex, and the projection forgets that vertex.

```agda
initial : State
Pre initial = Set
Boundary initial X = X
Hom initial X Y = X → Y
act initial X Y f = f
merge initial = Σ
proj initial X Y = fst
lift initial X Y f F G a z = f (fst z) , a (fst z) (snd z)
```

## Finite histories

At each successor, keep a witness for the projection square and continue from the resulting state. The map `truncate` forgets the last step and preserves all earlier witnesses. `HistoryAt n initial` is the type of histories of rank $n$. Rank zero consists of a colour type. The [inverse limit](/Bonak/Lib/Limits.lagda.md) records the compatibility paths as part of the structure.

```agda
HistoryAt : ℕ → State → Set₁
HistoryAt zero d = Pre d
HistoryAt (suc n) d = Σ (NaturalitySquare d) (λ s → HistoryAt n (next d s))

truncate : (n : ℕ) (d : State) → HistoryAt (suc n) d → HistoryAt n d
truncate zero d (s , p) = fst p
truncate (suc n) d (s , p) = s , truncate n (next d s) p

SST : Set₁
SST = Limits.Limit (λ n → HistoryAt n initial) (λ n → truncate n initial)
```

## Truncation level

The rest of this page defines `SST≤ h`, the semi-simplicial types whose colours and fillers are truncated at height $h$. Such a history has the same shape and the same naturality squares as before. Only its families of types change: each becomes a family of codes for truncated types.

A `Classifier` is a type of codes together with the small type that each code stands for. The codes of `bounded h` are the types of height $h$. Height zero means sets and height one means groupoids, given by the records [`HSet` and `HGpd`](/Bonak/Lib/Truncation.lagda.md#types-of-sets-and-groupoids) that the ν-set and ν-groupoid towers also use. From height two on, a code is a type paired with a proof of `isNType`. This predicate counts from propositions at zero, so the proof is at index $h + 1$.

```agda
record Classifier : Set₂ where
  constructor classifier
  field
    Code : Set₁
    El   : Code → Set
open Classifier public

bounded : ℕ → Classifier
bounded zero = classifier (HSet lzero) Dom
bounded (suc zero) = classifier (HGpd lzero) GDom
bounded (suc (suc h)) = classifier (Σ Set (isNType (suc (suc (suc h))))) fst
```

A `Refinement` of a state is a type of coded prefixes with a map `erase` to the prefixes of that state. Initially a coded prefix is a code for the type of colours. Each `extend` adds a family of codes indexed by the boundaries of the erased prefix, and `erase` decodes that family. Boundaries, maps and naturality squares are thus those of the underlying history, whatever the bound.

A `stage` of rank $n$ consists of $n$ choices of squares followed by a coded prefix. `Limit` is the inverse limit of the stages along `drop`, and `underlying` forgets the codes to give an element of `SST`.

```agda
record Refinement (d : State) : Set₂ where
  constructor refine
  field
    Carrier : Set₁
    erase : Carrier → Pre d
open Refinement public

module History (U : Classifier) where
  initialRefinement : Refinement initial
  initialRefinement = refine (Code U) (El U)

  extend : {d : State} → Refinement d → (c : NaturalitySquare d) → Refinement (next d c)
  Carrier (extend {d} R c) = Σ (Carrier R) (λ x → Boundary d (erase R x) → Code U)
  erase (extend R c) (x , A) = erase R x , λ t → El U (A t)

  stage : ℕ → {d : State} → Refinement d → Set₁
  stage zero R = Carrier R
  stage (suc n) {d} R = Σ (NaturalitySquare d) (λ c → stage n (extend R c))

  drop : (n : ℕ) {d : State} (R : Refinement d) → stage (suc n) R → stage n R
  drop zero R (c , p) = fst p
  drop (suc n) R (c , p) = c , drop n (extend R c) p

  Family : ℕ → Set₁
  Family n = stage n initialRefinement

  restrict : (n : ℕ) → Family (suc n) → Family n
  restrict n = drop n initialRefinement

  Limit : Set₁
  Limit = Limits.Limit Family restrict

  forget : (n : ℕ) {d : State} (R : Refinement d) → stage n R → HistoryAt n d
  forget zero R = erase R
  forget (suc n) R (c , p) = c , forget n (extend R c) p

  commutes : (n : ℕ) {d : State} (R : Refinement d) (p : stage (suc n) R) →
    truncate n d (forget (suc n) R p) ≡ forget n R (drop n R p)
  commutes zero R (c , p) = refl
  commutes (suc n) R (c , p) = ap (λ x → c , x) (commutes n (extend R c) p)

  underlying : Limit → SST
  underlying (t , h) =
    (λ n → forget n initialRefinement (t n)) ,
    λ n → commutes n initialRefinement (t (suc n)) ∙ ap (forget n initialRefinement) (h n)

SST≤ : ℕ → Set₁
SST≤ h = History.Limit (bounded h)
```
