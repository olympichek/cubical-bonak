# Three-face coherence

```agda
module Bonak.Coherence.Hexagon where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.MoorePath
```

The top edge `k` and the bottom edge `z` are joined by two paths on each side. The pattern `hexagon m s t` names the middle edge `m` and the two squares `s` and `t` that share it. The same pattern works for the lifts of these three components.

The hexagon is a dependent Moore path of length two from `k` to `z`. Its final type is `e ≡ f`. In a set this type is a proposition, so the path can be closed at `z`. In a groupoid it is a set, so any two hexagons with this boundary agree.

```agda
pattern hexagon m s t = m , s , t

Hexagon : {ℓ : Level} {X : Set ℓ} {a b c d e f : X}
  (k : a ≡ b) (l : a ≡ c) (r : b ≡ d) (u : c ≡ e) (v : d ≡ f) (z : e ≡ f)
  → Set ℓ
Hexagon k l r u v z = MoorePathP ((λ i → l i ≡ r i) ▹ last (λ i → u i ≡ v i)) k z

module _ {ℓ : Level} {X : Set ℓ} {a b c d e f : X}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  where

  isSet→Hexagon : isSet X → Hexagon k l r u v z
  isSet→Hexagon h = closeMoorePathP _ k (h e f) z

  isGroupoid→isPropHexagon : isGroupoid X → isProp (Hexagon k l r u v z)
  isGroupoid→isPropHexagon h = isNTypeMoorePathP 0 _ k z (h e f)
```

A dependent hexagon lifts all six edges over a fixed base hexagon. Its Moore line consists of two paths between types of lifts, one for each square in the base.

```agda
  HexagonP : {ℓp : Level} (P : X → Set ℓp) (H : Hexagon k l r u v z)
    {a' : P a} {b' : P b} {c' : P c} {d' : P d} {e' : P e} {f' : P f}
    (k' : PathP (λ i → P (k i)) a' b')
    (l' : PathP (λ i → P (l i)) a' c') (r' : PathP (λ i → P (r i)) b' d')
    (u' : PathP (λ i → P (u i)) c' e') (v' : PathP (λ i → P (v i)) d' f')
    (z' : PathP (λ i → P (z i)) e' f') → Set ℓp
  HexagonP P (hexagon _ f g) k' l' r' u' v' z' =
    MoorePathP ((λ i → PathP (λ j → P (f i j)) (l' i) (r' i)) ▹
      last (λ i → PathP (λ j → P (g i j)) (u' i) (v' i))) k' z'
```

## Function extensionality for hexagons

Let `H` be a hexagon of families `T → Set ℓp`. Evaluating each family at `t` gives the types of a pointwise lift. Taking the dependent product over `T` gives the types of the assembled lift. Both use the same `H`, so `funExtHexagonP` can apply `funExtP` to the middle path and to each row of the two squares.

```agda
module _ {ℓt ℓp : Level} {T : Set ℓt} {a b c d e f : T → Set ℓp}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  where

  funExtHexagonP :
    {H : Hexagon k l r u v z}
    {a' : (t : T) → a t} {b' : (t : T) → b t}
    {c' : (t : T) → c t} {d' : (t : T) → d t}
    {e' : (t : T) → e t} {f' : (t : T) → f t}
    {k' : PathP (λ i → (t : T) → k i t) a' b'}
    {l' : PathP (λ i → (t : T) → l i t) a' c'}
    {r' : PathP (λ i → (t : T) → r i t) b' d'}
    {u' : PathP (λ i → (t : T) → u i t) c' e'}
    {v' : PathP (λ i → (t : T) → v i t) d' f'}
    {z' : PathP (λ i → (t : T) → z i t) e' f'}
    → ((t : T) → HexagonP (λ x → x t) H
        (λ i → k' i t) (λ i → l' i t) (λ i → r' i t)
        (λ i → u' i t) (λ i → v' i t) (λ i → z' i t))
    → HexagonP (λ x → (t : T) → x t) H k' l' r' u' v' z'
  funExtHexagonP h = hexagon (funExtP λ t → h t .fst)
    (λ i → funExtP λ t → h t .snd .fst i)
    (λ i → funExtP λ t → h t .snd .snd i)
```

## The layer coherence

The first fill takes the painting coherence `HCP` to a path over the middle edge. The second fill starts there and yields `cohLayerP`. The two fills together give `cohLayerP-filler`.

```agda
module _
  {ℓx ℓp ℓs : Level}
  {T2 T3 : Set ℓs} {X : Set ℓx} {P : X → Set ℓp}
  {S2 : T2 → Set ℓp} {S3 : T3 → Set ℓp}
  {rfF : T2 → X} {rfG : T3 → X}
  {F : (m : T2) → S2 m → P (rfF m)}
  {G : (n : T3) → S3 n → P (rfG n)}
  {d1 d2 : X} {E1 : d1 ≡ d2}
  {m1 m2 : T2} {C2 : m1 ≡ m2}
  {n1 n2 : T3} {D2 : n1 ≡ n2}
  {C1 : rfF m2 ≡ d1}
  {D1 : rfG n2 ≡ d2}
  {K : rfF m1 ≡ rfG n1}
  {aL : S2 m1} {aR : S3 n1}
  (HCP : PathP (λ i → P (K i)) (F m1 aL) (G n1 aR))
  (H : Hexagon K (cong rfF C2) (cong rfG D2) C1 D1 E1)
  where

  private
    left = congP F (subst-filler S2 C2 aL)
    right = congP G (subst-filler S3 D2 aR)
    left' = subst-filler P C1 (left i1)
    right' = subst-filler P D1 (right i1)

    fill : Σ[ z ∈ _ ] HexagonP P H HCP left right left' right' z
    fill = fillMoorePathP _ HCP

  cohLayerP : PathP (λ i → P (E1 i))
      (subst P C1 (F m2 (subst S2 C2 aL)))
      (subst P D1 (G n2 (subst S3 D2 aR)))
  cohLayerP = fst fill

  cohLayerP-filler : HexagonP P H HCP left right left' right' cohLayerP
  cohLayerP-filler = snd fill
```
