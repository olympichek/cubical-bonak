# Paths, squares and cubes

This module provides fillers and compositions for paths, squares and cubes. The dependent version of an operation `foo` is named `fooP`, and a filler `foo-fill` has `foo` as its last face.

```agda
module Bonak.Coherence.Pasting where

open import Bonak.Lib.Prelude

private variable
  ℓ ℓ' : Level
  A B : Set ℓ
```

`fill′` is the filler of `comp′`: `fill′ A u u0 i1` is `comp′ A u u0`, and `fill′ A u u0 i0` is `u0`.

```agda
fill′ : (A : I → Set ℓ) {φ : I} (u : (i : I) → Partial φ (A i))
        (u0 : Sub (A i0) φ (u i0)) (i : I) → A i
fill′ A {φ} u u0 i =
  comp′ (λ j → A (i ∧ j))
        (λ j → λ { (φ = i1) → u (i ∧ j) itIsOne
                 ; (i = i0) → outS u0 })
        (outS u0)
```

`subst-filler` connects an element to its transport.

```agda
subst-filler : (P : A → Set ℓ') {x y : A} (p : x ≡ y) (u : P x)
               → PathP (λ i → P (p i)) u (subst P p u)
subst-filler P p u i =
  transp (λ j → P (p (i ∧ j))) (~ i) u
```

`compPath-filler` is the filler of path composition.

```agda
compPath-filler : {x y z : A} (p : x ≡ y) (q : y ≡ z)
                  → PathP (λ j → x ≡ q j) p (p ∙ q)
compPath-filler {x = x} p q j i =
  hfill (λ k → λ { (i = i0) → x ; (i = i1) → q k }) (inS (p i)) j
```

Dependent paths compose over the composite of their base paths, and their filler lies over `compPath-filler`.

```agda
compPathP-filler : {ℓ ℓ' : Level} {A : Set ℓ} {P : A → Set ℓ'}
  {x y z : A} {p : x ≡ y} {q : y ≡ z}
  {u : P x} {v : P y} {w : P z}
  (α : PathP (λ i → P (p i)) u v) (β : PathP (λ i → P (q i)) v w)
  (j i : I) → P (compPath-filler p q j i)
compPathP-filler {P = P} {p = p} {q} {u} α β j i =
  fill′ (λ j' → P (compPath-filler p q j' i))
        (λ j' → λ { (i = i0) → u ; (i = i1) → β j' })
        (inS (α i)) j

compPathP : {P : A → Set ℓ'} {x y z : A} {p : x ≡ y} {q : y ≡ z}
            {u : P x} {v : P y} {w : P z}
            → PathP (λ i → P (p i)) u v → PathP (λ i → P (q i)) v w
            → PathP (λ i → P ((p ∙ q) i)) u w
compPathP {P = P} α β i = compPathP-filler {P = P} α β i1 i
```

## Squares

A `SquareP` is a square in a family of types over two interval variables. A `Square` is a square in a single type.

```agda
SquareP : (A : I → I → Set ℓ)
          {a₀₀ : A i0 i0} {a₀₁ : A i0 i1}
          (a₀₋ : PathP (λ j → A i0 j) a₀₀ a₀₁)
          {a₁₀ : A i1 i0} {a₁₁ : A i1 i1}
          (a₁₋ : PathP (λ j → A i1 j) a₁₀ a₁₁)
          (a₋₀ : PathP (λ i → A i i0) a₀₀ a₁₀)
          (a₋₁ : PathP (λ i → A i i1) a₀₁ a₁₁) → Set ℓ
SquareP A a₀₋ a₁₋ a₋₀ a₋₁ =
  PathP (λ i → PathP (λ j → A i j) (a₋₀ i) (a₋₁ i)) a₀₋ a₁₋

Square : {a₀₀ a₀₁ a₁₀ a₁₁ : A}
         (a₀₋ : a₀₀ ≡ a₀₁) (a₁₋ : a₁₀ ≡ a₁₁)
         (a₋₀ : a₀₀ ≡ a₁₀) (a₋₁ : a₀₁ ≡ a₁₁) → Set _
Square {A = A} top bot = SquareP (λ _ _ → A) top bot
```

In a set, any four paths with matching endpoints bound a square.

```agda
isSet→Square : isSet A → {a₀₀ a₀₁ a₁₀ a₁₁ : A}
               (a₀₋ : a₀₀ ≡ a₀₁) (a₁₋ : a₁₀ ≡ a₁₁)
               (a₋₀ : a₀₀ ≡ a₁₀) (a₋₁ : a₀₁ ≡ a₁₁)
               → Square a₀₋ a₁₋ a₋₀ a₋₁
isSet→Square sA a₀₋ a₁₋ a₋₀ a₋₁ =
  isProp→PathP (λ i → sA (a₋₀ i) (a₋₁ i)) a₀₋ a₁₋
```

## Cubes

A `Cube` is a path between two squares. Its four lateral faces are families of paths indexed by the direction `m` of the cube, and at each `m` they bound a square.

```agda
Cube : {A : Set ℓ} {a₀₀ a₀₁ a₁₀ a₁₁ : I → A}
  (a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m) (a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m)
  (a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m) (a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m)
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1)) → Set ℓ
Cube a₀₋ a₁₋ a₋₀ a₋₁ sq₀ sq₁ =
  PathP (λ m → Square (a₀₋ m) (a₁₋ m) (a₋₀ m) (a₋₁ m)) sq₀ sq₁
```

From the initial square and the four lateral faces, `squareCube-fill` gives the square at every `m`. Dependent compositions use these intermediate squares as their base.

```agda
squareCube-fill : {A : Set ℓ} {x₀₀ x₀₁ x₁₀ x₁₁ : I → A}
  (top : (m : I) → x₀₀ m ≡ x₀₁ m) (bot : (m : I) → x₁₀ m ≡ x₁₁ m)
  (left : (m : I) → x₀₀ m ≡ x₁₀ m) (right : (m : I) → x₀₁ m ≡ x₁₁ m)
  → Square (top i0) (bot i0) (left i0) (right i0)
  → (m : I) → Square (top m) (bot m) (left m) (right m)
squareCube-fill top bot left right σ m i j =
  hfill (λ k → λ { (i = i0) → top k j
                 ; (i = i1) → bot k j
                 ; (j = i0) → left k i
                 ; (j = i1) → right k i })
        (inS (σ i j)) m
```

A `CubeFiller` fills every cube boundary in a type.

```agda
CubeFiller : Set ℓ → Set ℓ
CubeFiller A =
  {a₀₀ a₀₁ a₁₀ a₁₁ : I → A}
  {a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m} {a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m}
  {a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m} {a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m}
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1))
  → Cube a₀₋ a₁₋ a₋₀ a₋₁ sq₀ sq₁
```

In a groupoid, the squares with a given boundary form a proposition, so every cube boundary has a filler.

```agda
isGroupoid→Cube : {A : Set ℓ} → isGroupoid A → CubeFiller A
isGroupoid→Cube gA {a₀₋ = a₀₋} {a₁₋} {a₋₀} {a₋₁} sq₀ sq₁ =
  isProp→PathP
    (λ m → isSet→isPropPathP (λ i → a₋₀ m i ≡ a₋₁ m i)
             (gA (a₋₀ m i1) (a₋₁ m i1)) (a₀₋ m) (a₁₋ m))
    sq₀ sq₁
```

`squareCubeP` composes in a cube of types. From the square at `m = i0` and the four lateral faces, it gives the square at `m = i1`.

```agda
squareCubeP : (A : I → I → I → Set ℓ)
  {x₀₀ : (m : I) → A m i0 i0} {x₀₁ : (m : I) → A m i0 i1}
  {x₁₀ : (m : I) → A m i1 i0} {x₁₁ : (m : I) → A m i1 i1}
  (top : (m : I) → PathP (A m i0) (x₀₀ m) (x₀₁ m))
  (bot : (m : I) → PathP (A m i1) (x₁₀ m) (x₁₁ m))
  (left : (m : I) → PathP (λ i → A m i i0) (x₀₀ m) (x₁₀ m))
  (right : (m : I) → PathP (λ i → A m i i1) (x₀₁ m) (x₁₁ m))
  → SquareP (A i0) (top i0) (bot i0) (left i0) (right i0)
  → SquareP (A i1) (top i1) (bot i1) (left i1) (right i1)
squareCubeP A top bot left right σ i j =
  comp′ (λ m → A m i j)
    (λ m → λ { (i = i0) → top m j
             ; (i = i1) → bot m j
             ; (j = i0) → left m i
             ; (j = i1) → right m i })
    (σ i j)
```

## Composition of squares

Vertical composition stacks two squares along the first direction. The two sides of the result are composites.

```agda
module _ {ℓ : Level} {X : Set ℓ}
  {x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ : X}
  {top : x₀₀ ≡ x₀₁} {mid : x₁₀ ≡ x₁₁} {bot : x₂₀ ≡ x₂₁}
  {c₁ : x₀₀ ≡ x₁₀} {d₁ : x₀₁ ≡ x₁₁} {c₂ : x₁₀ ≡ x₂₀} {d₂ : x₁₁ ≡ x₂₁}
  (B₁ : Square top mid c₁ d₁) (B₂ : Square mid bot c₂ d₂)
  where

  squareStack-fill : (o m j : I) → X
  squareStack-fill o m j =
    squareCube-fill (λ _ → top) (λ k → B₂ k)
      (λ k → compPath-filler c₁ c₂ k) (λ k → compPath-filler d₁ d₂ k) B₁ o m j

  squareStack : Square top bot (c₁ ∙ c₂) (d₁ ∙ d₂)
  squareStack m j = squareStack-fill i1 m j

  infixr 30 _∙v_
  _∙v_ = squareStack
```

Horizontal composition composes two squares along the second direction, one path at a time. The sides of the result are the outer sides of the two squares.

```agda
module _ {ℓ : Level} {X : Set ℓ}
  {xu₀ xu₁ xm₀ xm₁ xv₀ xv₁ : X}
  {U₀ : xu₀ ≡ xm₀} {U₁ : xu₁ ≡ xm₁}
  {V₀ : xm₀ ≡ xv₀} {V₁ : xm₁ ≡ xv₁}
  {γS : xu₀ ≡ xu₁} {γM : xm₀ ≡ xm₁} {γE : xv₀ ≡ xv₁}
  (U : Square U₀ U₁ γS γM) (V : Square V₀ V₁ γM γE)
  where

  squareCompose : Square (U₀ ∙ V₀) (U₁ ∙ V₁) γS γE
  squareCompose m = U m ∙ V m

  infixr 30 _∙h_
  _∙h_ = squareCompose
```

The module `Over` gives the dependent versions of both compositions in a family `P`. The family is a module parameter because an infix application cannot supply it.

```agda
module Over {ℓ ℓ' : Level} {X : Set ℓ} (P : X → Set ℓ') where

  module _
    {x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ : X}
    {top : x₀₀ ≡ x₀₁} {mid : x₁₀ ≡ x₁₁} {bot : x₂₀ ≡ x₂₁}
    {c₁ : x₀₀ ≡ x₁₀} {d₁ : x₀₁ ≡ x₁₁} {c₂ : x₁₀ ≡ x₂₀} {d₂ : x₁₁ ≡ x₂₁}
    {B₁ : Square top mid c₁ d₁} {B₂ : Square mid bot c₂ d₂}
    {ftop₀ : P x₀₀} {ftop₁ : P x₀₁} {fmid₀ : P x₁₀} {fmid₁ : P x₁₁}
    {fbot₀ : P x₂₀} {fbot₁ : P x₂₁}
    {ftop : PathP (λ j → P (top j)) ftop₀ ftop₁}
    {fmid : PathP (λ j → P (mid j)) fmid₀ fmid₁}
    {fbot : PathP (λ j → P (bot j)) fbot₀ fbot₁}
    {γ₁ : PathP (λ m → P (c₁ m)) ftop₀ fmid₀}
    {δ₁ : PathP (λ m → P (d₁ m)) ftop₁ fmid₁}
    {γ₂ : PathP (λ m → P (c₂ m)) fmid₀ fbot₀}
    {δ₂ : PathP (λ m → P (d₂ m)) fmid₁ fbot₁}
    (σ₁ : SquareP (λ m j → P (B₁ m j)) ftop fmid γ₁ δ₁)
    (σ₂ : SquareP (λ m j → P (B₂ m j)) fmid fbot γ₂ δ₂)
    where

    squareStackP : SquareP (λ m j → P (squareStack B₁ B₂ m j)) ftop fbot
            (compPathP {P = P} γ₁ γ₂) (compPathP {P = P} δ₁ δ₂)
    squareStackP = squareCubeP (λ o m j → P (squareStack-fill B₁ B₂ o m j))
      (λ _ → ftop) (λ o → σ₂ o)
      (λ o m → compPathP-filler {P = P} γ₁ γ₂ o m)
      (λ o m → compPathP-filler {P = P} δ₁ δ₂ o m) σ₁

    infixr 30 _∙vP_
    _∙vP_ = squareStackP

  module _
    {xu₀ xu₁ xm₀ xm₁ xv₀ xv₁ : X}
    {U₀ : xu₀ ≡ xm₀} {U₁ : xu₁ ≡ xm₁}
    {V₀ : xm₀ ≡ xv₀} {V₁ : xm₁ ≡ xv₁}
    {γS : xu₀ ≡ xu₁} {γM : xm₀ ≡ xm₁} {γE : xv₀ ≡ xv₁}
    {U : Square U₀ U₁ γS γM} {V : Square V₀ V₁ γM γE}
    {fu₀ : P xu₀} {fu₁ : P xu₁} {fm₀ : P xm₀} {fm₁ : P xm₁}
    {fv₀ : P xv₀} {fv₁ : P xv₁}
    {α₀ : PathP (λ i → P (U₀ i)) fu₀ fm₀}
    {α₁ : PathP (λ i → P (U₁ i)) fu₁ fm₁}
    {β₀ : PathP (λ i → P (V₀ i)) fm₀ fv₀}
    {β₁ : PathP (λ i → P (V₁ i)) fm₁ fv₁}
    {gS : PathP (λ m → P (γS m)) fu₀ fu₁}
    {gM : PathP (λ m → P (γM m)) fm₀ fm₁}
    {gE : PathP (λ m → P (γE m)) fv₀ fv₁}
    (σ : SquareP (λ m i → P (U m i)) α₀ α₁ gS gM)
    (τ : SquareP (λ m i → P (V m i)) β₀ β₁ gM gE)
    where

    squareComposeP : SquareP (λ m i → P (squareCompose U V m i))
        (compPathP {P = P} α₀ β₀) (compPathP {P = P} α₁ β₁) gS gE
    squareComposeP m = compPathP {P = P} (σ m) (τ m)

    infixr 30 _∙hP_
    _∙hP_ = squareComposeP
```

`squareChangeSides` replaces the two sides of a square along squares whose own sides are constant. It keeps the other two faces.

```agda
module _ {ℓ' : Level} {X : Set ℓ'}
  {b₀₀ b₀₁ b₁₀ b₁₁ : X}
  {bA₀ : b₀₀ ≡ b₀₁} {bA₁ : b₁₀ ≡ b₁₁}
  {bL bL' : b₀₀ ≡ b₁₀} {bR bR' : b₀₁ ≡ b₁₁}
  (BG : Square bA₀ bA₁ bL bR)
  (BCL : Square bL bL' (λ _ → b₀₀) (λ _ → b₁₀))
  (BCR : Square bR bR' (λ _ → b₀₁) (λ _ → b₁₁))
  where

  squareChangeSides-fill : (o m i : I) → X
  squareChangeSides-fill o m i =
    squareCube-fill (λ _ → bA₀) (λ _ → bA₁) (λ k → BCL k) (λ k → BCR k) BG o m i

  squareChangeSides : Square bA₀ bA₁ bL' bR'
  squareChangeSides m i = squareChangeSides-fill i1 m i

module _ {ℓ' ℓ'' : Level} {X : Set ℓ'} {P : X → Set ℓ''}
  {b₀₀ b₀₁ b₁₀ b₁₁ : X}
  {bA₀ : b₀₀ ≡ b₀₁} {bA₁ : b₁₀ ≡ b₁₁}
  {bL bL' : b₀₀ ≡ b₁₀} {bR bR' : b₀₁ ≡ b₁₁}
  {BG : Square bA₀ bA₁ bL bR}
  {BCL : Square bL bL' (λ _ → b₀₀) (λ _ → b₁₀)}
  {BCR : Square bR bR' (λ _ → b₀₁) (λ _ → b₁₁)}
  {f₀₀ : P b₀₀} {f₀₁ : P b₀₁} {f₁₀ : P b₁₀} {f₁₁ : P b₁₁}
  {A₀ : PathP (λ i → P (bA₀ i)) f₀₀ f₀₁}
  {A₁ : PathP (λ i → P (bA₁ i)) f₁₀ f₁₁}
  {gL : PathP (λ m → P (bL m)) f₀₀ f₁₀}
  {gL' : PathP (λ m → P (bL' m)) f₀₀ f₁₀}
  {gR : PathP (λ m → P (bR m)) f₀₁ f₁₁}
  {gR' : PathP (λ m → P (bR' m)) f₀₁ f₁₁}
  where

  squareChangeSidesP :
    (G : SquareP (λ m i → P (BG m i)) A₀ A₁ gL gR)
    (CL : SquareP (λ o m → P (BCL o m)) gL gL' (λ _ → f₀₀) (λ _ → f₁₀))
    (CR : SquareP (λ o m → P (BCR o m)) gR gR' (λ _ → f₀₁) (λ _ → f₁₁))
    → SquareP (λ m i → P (squareChangeSides BG BCL BCR m i)) A₀ A₁ gL' gR'
  squareChangeSidesP G CL CR =
    squareCubeP (λ o m i → P (squareChangeSides-fill BG BCL BCR o m i))
      (λ _ → A₀) (λ _ → A₁) (λ o → CL o) (λ o → CR o) G
```
