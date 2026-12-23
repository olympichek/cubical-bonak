# Face presentations and ν-sets

The cells, faces and exchange paths of a ν-set form a face presentation. In the other direction a presentation determines a tower, one filler family at a time. The two constructions are mutually inverse.

```agda
module Bonak.Truncations.Presheaf.Set.Tower (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (hunit; isProp→PathP)
open import Bonak.Lib.Equiv using (isContr; Iso; iso; equiv; isContr→isProp)
open import Bonak.Truncations.νSet A
open import Bonak.Truncations.Presheaf.Fibers using (uniqueLift)
open import Bonak.Truncations.Presheaf.Set.Presentation A
  using (Presentation; level; face; commute; X)
open import Bonak.Truncations.Presheaf.Set.Window A
```

## From face presentations to ν-sets

Observing a tower gives one entry at each level. The cells are paintings over the empty partial frame. The restrictions and their exchange paths are the faces and compatibility witnesses of this entry.

```agda
private variable
  n : ℕ

observe : (n : ℕ) → νSets → Σ[ D ∈ PreAt n ] νSet→ n D
observe zero Y = tt* , Y
observe (suc n) Y = (observe n Y .fst , observe n Y .snd .this) , observe n Y .snd .next

atLevel : (n : ℕ) (D : PreAt (n +1)) → Entry n (view n (D .fst))
atLevel n (D , F) = extend n D F

read : νSets → Presentation
read Y .level n = atLevel n (observe (n +1) Y .fst) .fst
read Y .face n q h a x = atLevel (n +1) (observe (n +2) Y .fst) .snd x .fst q h a
read Y .commute n q h r j a b x =
  atLevel (n +2) (observe (n +3) Y .fst) .snd x .snd q h r j a b
```

Given a path from the current prefix window to the presentation window, a choice consists of a filler family and a path identifying its entry with the next entry of the presentation. The [classification of extensions](/Bonak/Truncations/Presheaf/Set/Window.lagda.md#classifying-a-new-filler-family) makes these choices contractible.

At dimension zero we choose the fiber of the unique map to the unit set explicitly. This lets the first filler compute even when the presentation is a variable.

```agda
module Construction (P : Presentation) where
  open Presented P

  State : ℕ → Set₁
  State n = Σ[ D ∈ PreAt n ] (view n D ≡ window n)

  initial : State 0
  initial = tt* , refl

  Choice : State n → Set₁
  Choice {n} (D , w) = Σ[ F ∈ Filler n D ]
    PathP (λ i → Entry n (w i)) (extend n D F) (entry n)

  opaque
    unique : (s : State n) → isContr (Choice s)
    unique {n} (D , w) = uniqueLift (λ i → Entry n (w i)) (extend n D)
      (extension n D) (entry n)

  choose : (s : State n) → Choice s
  choose {zero} (D , w) = F , spacePath (extend 0 D F) (entry 0)
    (equiv (iso fst (λ x → x , refl) (λ _ → refl) (λ _ → refl))) (λ _ → refl)
    where F = classify hunit .Iso.back (entry 0)
  choose {suc n} s = unique s .fst

  advance : (s : State n) → Choice s → State (n +1)
  advance {n} (D , w) (F , e) = (D , F) , λ i → shift n (w i) (e i)

  build : (s : State n) → νSet→ n (s .fst)
  build s .this = choose s .fst
  build s .next = build (advance s (choose s))

  tower : νSets
  tower = build initial

  stage : (n : ℕ) → State n
  stage zero = initial
  stage (suc n) = advance (stage n) (choose (stage n))

  reached : (n : ℕ) → observe n tower ≡ (stage n .fst , build (stage n))
  reached zero = refl
  reached (suc n) i = (reached n i .fst , reached n i .snd .this) , reached n i .snd .next
```

The path `reached` identifies each observed prefix with the one produced by `stage`. Reading cells along this path gives `alongStages`. The path of entries then compares the cells at one stage, the faces at the next and the exchange law one step later. The shift ensures that these paths share their endpoints.

```agda
  alongStages : I → Presentation
  alongStages i .level n = atLevel n (reached (n +1) i .fst) .fst
  alongStages i .face n q h a x = atLevel (n +1) (reached (n +2) i .fst) .snd x .fst q h a
  alongStages i .commute n q h r j a b x =
    atLevel (n +2) (reached (n +3) i .fst) .snd x .snd q h r j a b

  identify : alongStages i1 ≡ P
  identify i .level n = choose (stage n) .snd i .fst
  identify i .face n q h a x = choose (stage (n +1)) .snd i .snd x .fst q h a
  identify i .commute n q h r j a b x =
    choose (stage (n +2)) .snd i .snd x .snd q h r j a b

  read-build : read tower ≡ P
  read-build = (λ i → alongStages i) ∙ identify
```

## The round trip on towers

The original tower supplies a filler at every observed prefix. Its entry agrees with the entry read from the tower, one component at a time. Contractibility identifies this choice with the one made by `choose`. Guarded corecursion extends the comparison through the whole tower.

```agda
module Roundtrip (Y : νSets) where
  open Construction (read Y)
  open Presented (read Y)
  prefix : (n : ℕ) → PreAt n
  prefix n = observe n Y .fst

  alignment : (n : ℕ) → view n (prefix n) ≡ window n
  original : (n : ℕ) → State n
  original n = prefix n , alignment n

  given : (n : ℕ) → Choice (original n)
  boundaryPath : (n : ℕ) (x : X (read Y) n)
               → PathP (λ i → Match n (alignment n i))
                   (atLevel n (prefix (n +1)) .snd x) (entry n .snd x)
  given n = observe n Y .snd .this , λ i → level (read Y) n , λ x → boundaryPath n x i

  alignment zero = refl
  alignment (suc n) i = shift n (alignment n i) (given n .snd i)

  exchange : (n : ℕ) (x : X (read Y) (n +1))
           → PathP (λ i → Law n (level (read Y) n) (alignment (n +1) i .snd)
                        (entry (n +1) .snd x .fst))
               (atLevel (n +1) (prefix (n +2)) .snd x .snd) (entry (n +1) .snd x .snd)
  boundaryPath zero x = refl
  boundaryPath (suc n) x i = entry (n +1) .snd x .fst , exchange n x i
  exchange zero x = refl
  exchange (suc n) x = refl

  step : (s : State n) (p : s ≡ original n)
       → PathP (λ i → Choice (p i)) (choose s) (given n)
  step s p = isProp→PathP (λ i → isContr→isProp (unique (p i))) _ _

  compare : (s : State n) (p : s ≡ original n)
          → PathP (λ i → νSet→ n (p i .fst)) (build s) (observe n Y .snd)
  compare s p i .this = step s p i .fst
  compare s p i .next = compare (advance s (choose s))
    (λ j → advance (p j) (step s p j)) i

  build-read : tower ≡ Y
  build-read = compare initial refl

towerIso : Iso Presentation νSets
towerIso .Iso.to = Construction.tower
towerIso .Iso.back = read
towerIso .Iso.left = Construction.read-build
towerIso .Iso.right = Roundtrip.build-read
```
