# Augmented semi-simplicial types

The history construction is defined over a [universe](/Bonak/Parametricity/Universe.lagda.md) of small types, from which the colours and fillers are taken. Its instances are `SST` for arbitrary small fillers and `SST≤ h` for fillers of truncation height $h$. Both allow infinitely many layers. The construction records choices of naturality squares. The [proof that the choices are contractible](/Bonak/Parametricity/Proofs/HistorySquares.lagda.md#contractibility-after-every-finite-history) uses the Leibniz principle.

We use [inductive identities](/Bonak/Lib/Identity.lagda.md) for transport in a history. This makes transport along reflexivity compute even for a variable family.

```agda
module Bonak.Parametricity.SST where

open import Bonak.Parametricity.Universe using (Class; AllTypes; HTypes)
import Bonak.Lib.Limits as Limits
open import Bonak.Lib.Identity public using (ℕ; zero; suc; Σ; _,_; fst; snd;
  _≡_; refl; subst; ap; sym; _∙_)
```

## Prefixes and boundaries

A state supplies a type `Pre` of prefixes, a type `Boundary p` of boundaries for each prefix and maps `Hom` acting on them. The boundaries belong to the universe. The field `boundary` gives their code and `Boundary` its underlying type. Given a filler family, `merge` adds its labels to the prefix. The projection `proj` forgets those labels, and `restr` is its action on boundaries. The square says that applying a map and then forgetting gives the same boundary as forgetting and then applying the underlying map.

```agda
module Histories (V : Class) where
  open Class V

  record State : Set₂ where
    field
      Pre : Set₁
      boundary : Pre → Universe

    Boundary : Pre → Set
    Boundary p = Dom (boundary p)

    field
      Hom : Pre → Pre → Set
      act : (p q : Pre) → Hom p q → Boundary p → Boundary q
      merge : (p : Pre) → (Boundary p → Universe) → Pre
      proj : (p : Pre) (X : Boundary p → Universe) → Hom (merge p X) p

    restr : (p : Pre) (X : Boundary p → Universe) → Boundary (merge p X) → Boundary p
    restr p X = act (merge p X) p (proj p X)

    Cell : (p q : Pre) → Hom p q → (Boundary p → Universe) → (Boundary q → Universe) → Set
    Cell p q f X Y = (t : Boundary p) → Dom (X t) → Dom (Y (act p q f t))

    field
      lift : (p q : Pre) (f : Hom p q)
             (X : Boundary p → Universe) (Y : Boundary q → Universe) →
             Cell p q f X Y → Hom (merge p X) (merge q Y)

    NaturalitySquare : Set₁
    NaturalitySquare =
      (p q : Pre) (f : Hom p q) (X : Boundary p → Universe) (Y : Boundary q → Universe)
      (a : Cell p q f X Y) (z : Boundary (merge p X)) →
      act p q f (restr p X z) ≡
        restr q Y (act (merge p X) (merge q Y) (lift p q f X Y a) z)

    NextPre : Set₁
    NextPre = Σ Pre (λ p → Boundary p → Universe)

    nextBoundary : NextPre → Universe
    nextBoundary (p , X) = `Σ (boundary (merge p X)) (λ z → X (restr p X z))

    NextBoundary : NextPre → Set
    NextBoundary u = Dom (nextBoundary u)

    NextHom : NextPre → NextPre → Set
    NextHom (p , X) (q , Y) = Σ (Hom p q) (λ f → Cell p q f X Y)
```

The witness of `NaturalitySquare` transports the last label along the boundary map. The next merge pairs each old label with the label of its cone.

```agda
    module Advance (s : NaturalitySquare) where
      cell : (p q : Pre) (X : Boundary p → Universe) (Y : Boundary q → Universe)
             (f : Hom p q) (a : Cell p q f X Y) (z : Boundary (merge p X)) →
             Dom (X (restr p X z)) →
             Dom (Y (restr q Y (act (merge p X) (merge q Y) (lift p q f X Y a) z)))
      cell p q X Y f a z t = subst (λ y → Dom (Y y)) (s p q f X Y a z) (a (restr p X z) t)

      action : (u v : NextPre) → NextHom u v → NextBoundary u → NextBoundary v
      action (p , X) (q , Y) (f , a) (z , t) =
        act (merge p X) (merge q Y) (lift p q f X Y a) z , cell p q X Y f a z t

      nextMerge : (u : NextPre) → (NextBoundary u → Universe) → NextPre
      nextMerge (p , X) J = merge p X , λ z → `Σ (X (restr p X z)) (λ t → J (z , t))

  open State public

  next : (d : State) → NaturalitySquare d → State
  Pre (next d s) = NextPre d
  boundary (next d s) = nextBoundary d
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
  Pre initial = Universe
  boundary initial X = X
  Hom initial X Y = Dom X → Dom Y
  act initial X Y f = f
  merge initial = `Σ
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

  Limit : Set₁
  Limit = Limits.Limit (λ n → HistoryAt n initial) (λ n → truncate n initial)
```

## Unrestricted and truncated histories

An element of `SST` is a history whose colours and fillers are arbitrary small types. In `SST≤ h` they are types of truncation height $h$, where height zero means sets and height one means groupoids. The number of ranks is unrestricted in both cases.

```agda
SST : Set₁
SST = Histories.Limit AllTypes

SST≤ : ℕ → Set₁
SST≤ h = Histories.Limit (HTypes h)
```
