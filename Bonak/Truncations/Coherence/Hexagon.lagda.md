# Three-face coherence

```agda
module Bonak.Truncations.Coherence.Hexagon where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isProp; isSet; isGroupoid; isGroupoid→isSetPathP)
open import Bonak.Lib.MoorePath
```

The six orders of three face restrictions give the vertices of a hexagon. Each boundary edge interchanges two adjacent restrictions. The two routes between opposite vertices follow `l`, `u`, `z` and `k`, `r`, `v`, respectively.

![Hexagon with upper route a → c → e → f and lower route a → b → d → f. The diagonal m runs from c to d.](/docs/figures/hexagon.svg)

To fill the hexagon we give a diagonal `m` from `c` to `d` and a square on each side of it. Draw `k`, `m` and `z` vertically. The diagonal becomes the right edge of `s₁` and the left edge of `s₂`. In [Astra Kolomatskaia’s cubical description](https://arxiv.org/pdf/2407.10891v2#page=4), these two squares form the $1 \times 2$ rectangle representing $P_3$.

![Two squares side by side. On the left, s₁ runs from k to m with l above and r below. On the right, s₂ runs from m to z with u above and v below.](/docs/figures/hexagon-squares.svg)

The maps `Q`, `R`, `S` send the paths `l`, `r`, `z` from `Y` into `X`, respectively. The diagrams use the source labels for the images. For instance, the left edge goes from `Q a` to `R b`, and the right edge is `cong S z`. The connecting edges `k`, `u`, `v` already lie in `X`.

## Two ways to read the rectangle

[Kolomatskaia’s formula for $P_3$](https://arxiv.org/pdf/2407.10891v2#page=7) reads the rectangle from top to bottom as a unit path of horizontal rows. Each row is a [Moore path of length two](https://arxiv.org/pdf/2407.10891v2#page=6). Its midpoint traces the diagonal `m` as the row moves down.

We read the rectangle from left to right as a [dependent Moore path](/Bonak/Lib/MoorePath.lagda.md) of length two from `k` to `cong S z`. The vertical slices are `s₁ i : Q (l i) ≡ R (r i)` and `s₂ i : u i ≡ v i`. Both `s₁ i1` and `s₂ i0` reduce to `m : Q c ≡ R d`.

In `hexagon s₁ m s₂`, the row at height `t` consists of `λ i → s₁ i t` and `λ i → s₂ i t` with junction `m t`. With unit paths and dependent pairs, switching to rows and back recovers the original filling by the η-laws.

```agda
pattern hexagon s₁ m s₂ = m , s₁ , s₂

module _ {ℓx ℓy : Level} {X : Set ℓx} {Y : Set ℓy} where
  Hexagon : (Q R S : Y → X) {a b c d e f : Y}
    (l : a ≡ c) (r : b ≡ d) (z : e ≡ f)
    (k : Q a ≡ R b) (u : Q c ≡ S e) (v : R d ≡ S f) → Set ℓx
  Hexagon Q R S l r z k u v =
    MoorePathP ((λ i → Q (l i) ≡ R (r i)) ▹ last (λ i → u i ≡ v i)) k (cong S z)
```

The final type is `S e ≡ S f`. If this type is a proposition, as in a set, the path can be closed at `cong S z`. In a groupoid it is a set, so any two hexagons with this boundary agree.

```agda
  module _ {Q R S : Y → X} {a b c d e f : Y}
    {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
    {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f}
    where

    isProp→Hexagon : isProp (S e ≡ S f) → Hexagon Q R S l r z k u v
    isProp→Hexagon h = closeMoorePathP _ k h (cong S z)

    isSet→Hexagon : isSet X → Hexagon Q R S l r z k u v
    isSet→Hexagon h = isProp→Hexagon (h (S e) (S f))

    isGroupoid→isPropHexagon : isGroupoid X → isProp (Hexagon Q R S l r z k u v)
    isGroupoid→isPropHexagon h = isNTypeMoorePathP 0 _ k (cong S z) (h (S e) (S f))
```

The dependent maps `Fq`, `Fr`, `Fs` lie over `Q`, `R`, `S`. They act on the three lifted paths in the same order. The first two lifts start in a common family `T`. Allowing a separate family `U` for `z` lets us fill a hexagon whose right edge already has a lift in the target fibers.

```agda
  HexagonP : {ℓp ℓt ℓs : Level} {T : Y → Set ℓt} {U : Y → Set ℓs} (P : X → Set ℓp)
    {Q R S : Y → X}
    (Fq : (y : Y) → T y → P (Q y)) (Fr : (y : Y) → T y → P (R y))
    (Fs : (y : Y) → U y → P (S y))
    {a b c d e f : Y} {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
    {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f}
    (H : Hexagon Q R S l r z k u v)
    {a' : T a} {b' : T b} {c' : T c} {d' : T d} {e' : U e} {f' : U f}
    (l' : PathP (λ i → T (l i)) a' c') (r' : PathP (λ i → T (r i)) b' d')
    (z' : PathP (λ i → U (z i)) e' f')
    (k' : PathP (λ i → P (k i)) (Fq a a') (Fr b b'))
    (u' : PathP (λ i → P (u i)) (Fq c c') (Fs e e'))
    (v' : PathP (λ i → P (v i)) (Fr d d') (Fs f f')) → Set ℓp
  HexagonP P Fq Fr Fs {l = l} {r} {z} (hexagon s₁ m s₂) l' r' z' k' u' v' =
    MoorePathP
      ((λ i → PathP (λ j → P (s₁ i j)) (Fq (l i) (l' i)) (Fr (r i) (r' i))) ▹
       last (λ i → PathP (λ j → P (s₂ i j)) (u' i) (v' i))) k' (λ i → Fs (z i) (z' i))

open Σ public using () renaming (fst to diagonal; snd to squares)
```

## Hexagons of dependent sums

Given a hexagon and a lift, `ΣHexagon` pairs each map with its dependent map. The diagonal and the two squares pair pointwise. The pair of paths along each side is exactly the image of the corresponding path of pairs.

```agda
module _ {ℓx ℓy ℓt ℓp : Level} {X : Set ℓx} {Y : Set ℓy}
  {T : Y → Set ℓt} {P : X → Set ℓp}
  {Q R S : Y → X} {Fq : (y : Y) → T y → P (Q y)}
  {Fr : (y : Y) → T y → P (R y)} {Fs : (y : Y) → T y → P (S y)}
  {a b c d e f : Y} {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
  {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f}
  {a' : T a} {b' : T b} {c' : T c} {d' : T d} {e' : T e} {f' : T f}
  {l' : PathP (λ i → T (l i)) a' c'} {r' : PathP (λ i → T (r i)) b' d'}
  {z' : PathP (λ i → T (z i)) e' f'}
  {k' : PathP (λ i → P (k i)) (Fq a a') (Fr b b')}
  {u' : PathP (λ i → P (u i)) (Fq c c') (Fs e e')}
  {v' : PathP (λ i → P (v i)) (Fr d d') (Fs f f')}
  where

  ΣHexagon : (H : Hexagon Q R S l r z k u v)
    → HexagonP P Fq Fr Fs H l' r' z' k' u' v'
    → Hexagon {X = Σ X P} {Y = Σ Y T}
        (λ y → Q (fst y) , Fq (fst y) (snd y))
        (λ y → R (fst y) , Fr (fst y) (snd y))
        (λ y → S (fst y) , Fs (fst y) (snd y))
        (λ i → l i , l' i) (λ i → r i , r' i) (λ i → z i , z' i)
        (λ i → k i , k' i) (λ i → u i , u' i) (λ i → v i , v' i)
  ΣHexagon (hexagon s₁ m s₂) (hexagon s₁' m' s₂') =
    hexagon (λ i j → s₁ i j , s₁' i j)
            (λ i → m i , m' i)
            (λ i j → s₂ i j , s₂' i j)
```

For two successive lifts, `ΣHexagonP` pairs the lifts over the original hexagon. The second lift lies over the total hexagon `ΣHexagon H h`, so its type can depend on both components. When each fiber of `P` is a 1-type, the first projection of a paired lift agrees with any prescribed lift `h`. Transport along that equality gives `sndHexagonP`.

```agda
  module _ {ℓu ℓp' : Level} {U : Σ Y T → Set ℓu} {D : Σ X P → Set ℓp'}
    {Gq : (y : Σ Y T) → U y → D (Q (fst y) , Fq (fst y) (snd y))}
    {Gr : (y : Σ Y T) → U y → D (R (fst y) , Fr (fst y) (snd y))}
    {Gs : (y : Σ Y T) → U y → D (S (fst y) , Fs (fst y) (snd y))}
    {a'' : U (a , a')} {b'' : U (b , b')} {c'' : U (c , c')}
    {d'' : U (d , d')} {e'' : U (e , e')} {f'' : U (f , f')}
    {l'' : PathP (λ i → U (l i , l' i)) a'' c''}
    {r'' : PathP (λ i → U (r i , r' i)) b'' d''}
    {z'' : PathP (λ i → U (z i , z' i)) e'' f''}
    {k'' : PathP (λ i → D (k i , k' i)) (Gq _ a'') (Gr _ b'')}
    {u'' : PathP (λ i → D (u i , u' i)) (Gq _ c'') (Gs _ e'')}
    {v'' : PathP (λ i → D (v i , v' i)) (Gr _ d'') (Gs _ f'')}
    {H : Hexagon Q R S l r z k u v}
    where

    ΣHexagonP :
      (h : HexagonP P Fq Fr Fs H l' r' z' k' u' v')
      → HexagonP D Gq Gr Gs (ΣHexagon H h) l'' r'' z'' k'' u'' v''
      → HexagonP {T = λ y → Σ (T y) (λ t → U (y , t))}
          {U = λ y → Σ (T y) (λ t → U (y , t))}
          (λ x → Σ (P x) (λ p → D (x , p)))
          (λ y t → Fq y (fst t) , Gq (y , fst t) (snd t))
          (λ y t → Fr y (fst t) , Gr (y , fst t) (snd t))
          (λ y t → Fs y (fst t) , Gs (y , fst t) (snd t)) H
          (λ i → l' i , l'' i) (λ i → r' i , r'' i) (λ i → z' i , z'' i)
          (λ i → k' i , k'' i) (λ i → u' i , u'' i) (λ i → v' i , v'' i)
    ΣHexagonP (hexagon s₁ m s₂) (hexagon s₁' m' s₂') =
      hexagon (λ i j → s₁ i j , s₁' i j)
              (λ i → m i , m' i)
              (λ i j → s₂ i j , s₂' i j)

    sndHexagonP : ((x : X) → isGroupoid (P x))
      → (h : HexagonP P Fq Fr Fs H l' r' z' k' u' v')
      → HexagonP {T = λ y → Σ (T y) (λ t → U (y , t))}
          {U = λ y → Σ (T y) (λ t → U (y , t))}
          (λ x → Σ (P x) (λ p → D (x , p)))
          (λ y t → Fq y (fst t) , Gq (y , fst t) (snd t))
          (λ y t → Fr y (fst t) , Gr (y , fst t) (snd t))
          (λ y t → Fs y (fst t) , Gs (y , fst t) (snd t)) H
          (λ i → l' i , l'' i) (λ i → r' i , r'' i) (λ i → z' i , z'' i)
          (λ i → k' i , k'' i) (λ i → u' i , u'' i) (λ i → v' i , v'' i)
      → HexagonP D Gq Gr Gs (ΣHexagon H h) l'' r'' z'' k'' u'' v''
    sndHexagonP g h (hexagon u₁ m u₂) =
      subst (λ h′ → HexagonP D Gq Gr Gs (ΣHexagon H h′) l'' r'' z'' k'' u'' v'')
        (isNTypeMoorePathP 0 _ _ _ (isGroupoid→isSetPathP _ (g _) _ _) base h)
        (hexagon (λ i j → snd (u₁ i j)) (λ i → snd (m i)) (λ i j → snd (u₂ i j)))
      where
      base : HexagonP P Fq Fr Fs H l' r' z' k' u' v'
      base = hexagon (λ i j → fst (u₁ i j)) (λ i → fst (m i)) (λ i j → fst (u₂ i j))
```

## Hexagons of dependent products

When the three dependent maps act pointwise, each label gives a hexagon over the same base `H`. Applying `funExtP` to the diagonals and to each vertical slice of the squares gives a lift between functions.

```agda
module _ {ℓx ℓy ℓt ℓp ℓa : Level} {X : Set ℓx} {Y : Set ℓy}
  {A : Set ℓa} {T : Y → A → Set ℓt} {P : X → A → Set ℓp}
  {Q R S : Y → X}
  {Fq : (y : Y) (t : A) → T y t → P (Q y) t}
  {Fr : (y : Y) (t : A) → T y t → P (R y) t}
  {Fs : (y : Y) (t : A) → T y t → P (S y) t}
  {a b c d e f : Y} {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
  {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f}
  {H : Hexagon Q R S l r z k u v}
  {a' : (t : A) → T a t} {b' : (t : A) → T b t} {c' : (t : A) → T c t}
  {d' : (t : A) → T d t} {e' : (t : A) → T e t} {f' : (t : A) → T f t}
  {l' : PathP (λ i → (t : A) → T (l i) t) a' c'}
  {r' : PathP (λ i → (t : A) → T (r i) t) b' d'}
  {z' : PathP (λ i → (t : A) → T (z i) t) e' f'}
  {k' : PathP (λ i → (t : A) → P (k i) t) (λ t → Fq _ t (a' t)) (λ t → Fr _ t (b' t))}
  {u' : PathP (λ i → (t : A) → P (u i) t) (λ t → Fq _ t (c' t)) (λ t → Fs _ t (e' t))}
  {v' : PathP (λ i → (t : A) → P (v i) t) (λ t → Fr _ t (d' t)) (λ t → Fs _ t (f' t))}
  where

  ΠHexagonP : ((t : A) → HexagonP (λ x → P x t)
      (λ y → Fq y t) (λ y → Fr y t) (λ y → Fs y t) H
      (λ i → l' i t) (λ i → r' i t) (λ i → z' i t)
      (λ i → k' i t) (λ i → u' i t) (λ i → v' i t))
    → HexagonP {T = λ y → (t : A) → T y t} {U = λ y → (t : A) → T y t}
        (λ x → (t : A) → P x t)
        (λ y a t → Fq y t (a t)) (λ y b t → Fr y t (b t)) (λ y e t → Fs y t (e t))
        H l' r' z' k' u' v'
  ΠHexagonP h = hexagon
    (λ i → funExtP λ t → h t .squares .fst i)
    (funExtP λ t → h t .diagonal)
    (λ i → funExtP λ t → h t .squares .snd i)
```

## The layer coherence

Starting from the painting coherence `k'`, the first fill reaches the diagonal and the second reaches the right edge `cong S z`. Its lift `cohLayerP` already lies in the family `λ i → P (S (z i))`, so the dependent map over `S` acts by the identity. The two fills together give `cohLayerP-filler`.

```agda
module _
  {ℓx ℓp ℓy : Level}
  {Y : Set ℓy} {X : Set ℓx} {P : X → Set ℓp} {T : Y → Set ℓp}
  {Q R S : Y → X}
  {F : (x : Y) → T x → P (Q x)}
  {G : (x : Y) → T x → P (R x)}
  {a b c d e f : Y} {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
  {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f}
  {a' : T a} {b' : T b}
  (k' : PathP (λ i → P (k i)) (F a a') (G b b'))
  (H : Hexagon Q R S l r z k u v)
  where

  private
    l' = subst-filler T l a'
    r' = subst-filler T r b'
    u' = subst-filler P u (F c (l' i1))
    v' = subst-filler P v (G d (r' i1))

    bottom : (y : Y) → P (S y) → P (S y)
    bottom _ x = x

    fill : Σ[ z' ∈ _ ] HexagonP P {S = S} F G bottom H l' r' z' k' u' v'
    fill = fillMoorePathP _ k'

  cohLayerP : PathP (λ i → P (S (z i)))
      (subst P u (F c (subst T l a')))
      (subst P v (G d (subst T r b')))
  cohLayerP = fst fill

  cohLayerP-filler : HexagonP P {S = S} F G bottom H l' r' cohLayerP k' u' v'
  cohLayerP-filler = snd fill
```
