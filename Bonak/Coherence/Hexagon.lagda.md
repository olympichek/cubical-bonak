# Three-face coherence

```agda
module Bonak.Coherence.Hexagon where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Pasting
```

A `Hexagon` relates three maps `f1`, `f2` and `f3` into the same type. The paths `p1`, `p2` and `p3` lie in their domains, and the paths `h1`, `h2` and `h3` connect the images of their endpoints. It is stated as a square whose two sides are the composites through `f1` and through `f3`.

```agda
Hexagon : {ℓ1 ℓ2 ℓ3 ℓb : Level}
  {A1 : Set ℓ1} {A2 : Set ℓ2} {A3 : Set ℓ3} {B : Set ℓb}
  (f1 : A1 → B) (f2 : A2 → B) (f3 : A3 → B)
  {x0 x1 : A1} {x2 x3 : A2} {x4 x5 : A3}
  (p1 : x0 ≡ x1) (p2 : x2 ≡ x3) (p3 : x4 ≡ x5)
  (h1 : f1 x1 ≡ f2 x2) (h2 : f1 x0 ≡ f3 x4) (h3 : f3 x5 ≡ f2 x3) → Set ℓb
Hexagon f1 f2 f3 p1 p2 p3 h1 h2 h3 =
  Square h2 (cong f2 p2) (cong f1 p1 ∙ h1) (cong f3 p3 ∙ h3)
```

A `HexagonP` is a hexagon of dependent paths over a hexagon `H`. The paths `q1`, `q2` and `q3` lie over `p1`, `p2` and `p3`, and the dependent maps `F1`, `F2` and `F3` act on them. The paths `k1`, `k2` and `k3` lie over `h1`, `h2` and `h3`.

```agda
HexagonP : {ℓ1 ℓ2 ℓ3 ℓb ℓp₁ ℓp₂ ℓp₃ ℓq : Level}
  {A1 : Set ℓ1} {A2 : Set ℓ2} {A3 : Set ℓ3} {B : Set ℓb}
  {P1 : A1 → Set ℓp₁} {P2 : A2 → Set ℓp₂} {P3 : A3 → Set ℓp₃}
  (Q : B → Set ℓq)
  {f1 : A1 → B} {f2 : A2 → B} {f3 : A3 → B}
  (F1 : (x : A1) → P1 x → Q (f1 x))
  (F2 : (x : A2) → P2 x → Q (f2 x))
  (F3 : (x : A3) → P3 x → Q (f3 x))
  {x0 x1 : A1} {x2 x3 : A2} {x4 x5 : A3}
  {p1 : x0 ≡ x1} {p2 : x2 ≡ x3} {p3 : x4 ≡ x5}
  {h1 : f1 x1 ≡ f2 x2} {h2 : f1 x0 ≡ f3 x4} {h3 : f3 x5 ≡ f2 x3}
  (H : Hexagon f1 f2 f3 p1 p2 p3 h1 h2 h3)
  {u0 : P1 x0} {u1 : P1 x1} {u2 : P2 x2} {u3 : P2 x3}
  {u4 : P3 x4} {u5 : P3 x5}
  (q1 : PathP (λ i → P1 (p1 i)) u0 u1)
  (q2 : PathP (λ i → P2 (p2 i)) u2 u3)
  (q3 : PathP (λ i → P3 (p3 i)) u4 u5)
  (k1 : PathP (λ i → Q (h1 i)) (F1 x1 u1) (F2 x2 u2))
  (k2 : PathP (λ i → Q (h2 i)) (F1 x0 u0) (F3 x4 u4))
  (k3 : PathP (λ i → Q (h3 i)) (F3 x5 u5) (F2 x3 u3)) → Set ℓq
HexagonP Q F1 F2 F3 {p1 = p1} {p2} {p3} H q1 q2 q3 k1 k2 k3 =
  SquareP (λ i j → Q (H i j)) k2 (λ i → F2 (p2 i) (q2 i))
    (compPathP {P = Q} (λ i → F1 (p1 i) (q1 i)) k1)
    (compPathP {P = Q} (λ i → F3 (p3 i) (q3 i)) k3)
```

## The layer square

A side of a layer square has two parts. The first applies `F` along the path from `u` to its transport along `q`. The second transports the result along `r`.

```agda
module _ {ℓa ℓb ℓp : Level} {A : Set ℓa} {B : Set ℓb}
  {S : A → Set ℓp} {P : B → Set ℓp} {f : A → B}
  (F : (x : A) → S x → P (f x))
  {x y : A} (q : x ≡ y) {z : B} (r : f y ≡ z) (u : S x)
  where

  layerSide-fill = compPathP-filler {P = P} (λ i → F (q i) (subst-filler S q u i))
    (subst-filler P r (F y (subst S q u)))

  layerSide : PathP (λ i → P ((cong f q ∙ r) i)) (F x u) (subst P r (F y (subst S q u)))
  layerSide i = layerSide-fill i1 i
```

The layer square lies over a hexagon `sq`. Starting from a dependent path `HCP` over the connecting path `K`, the filler extends along the two sides. Its last face `cohLayerP` relates the two transported elements, and `layerSquare` is the whole filler.

```agda
module _
  {ℓt ℓx ℓp ℓs : Level}
  {T1 : Set ℓt} {T2 T3 : Set ℓs} {X : Set ℓx} {P : X → Set ℓp}
  {S2 : T2 → Set ℓp} {S3 : T3 → Set ℓp}
  {rf0 : T1 → X} {rfF : T2 → X} {rfG : T3 → X}
  {F : (m : T2) → S2 m → P (rfF m)}
  {G : (n : T3) → S3 n → P (rfG n)}
  {d1 d2 : T1} {E1 : d1 ≡ d2}
  {m1 m2 : T2} {C2 : m1 ≡ m2}
  {n1 n2 : T3} {D2 : n1 ≡ n2}
  {C1 : rfF m2 ≡ rf0 d1}
  {D1 : rfG n2 ≡ rf0 d2}
  {K : rfF m1 ≡ rfG n1}
  {aL : S2 m1} {aR : S3 n1}
  (HCP : PathP (λ i → P (K i)) (F m1 aL) (G n1 aR))
  (sq : Hexagon rfF rf0 rfG C2 E1 D2 C1 K D1)
  where

  private
    left = layerSide {P = P} F C2 C1 aL
    right = layerSide {P = P} G D2 D1 aR

    layer-fill : (j i : I) → P (sq j i)
    layer-fill j i =
      fill′ (λ k → P (sq k i))
        (λ k → λ { (i = i0) → left k ; (i = i1) → right k })
        (inS (HCP i)) j

  cohLayerP : PathP (λ i → P (rf0 (E1 i)))
      (subst P C1 (F m2 (subst S2 C2 aL)))
      (subst P D1 (G n2 (subst S3 D2 aR)))
  cohLayerP i = layer-fill i1 i

  layerSquare : SquareP (λ j i → P (sq j i)) HCP cohLayerP left right
  layerSquare j i = layer-fill j i
```
