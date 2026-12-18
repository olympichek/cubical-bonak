# Three-face coherence

```agda
module Bonak.Coherence.Hexagon where

open import Bonak.Lib.Prelude
open import Bonak.Lib.MoorePath
```

The top edge `k` and the bottom edge `z` are joined by two paths on each side. The pattern `hexagon s₁ m s₂` lists the two squares in order with their shared edge `m` between them. The same pattern works for the lifts of these three components.

The hexagon is a dependent Moore path of length two from `k` to `z`. Its final type is `e ≡ f`. In a set this type is a proposition, so the path can be closed at `z`. In a groupoid it is a set, so any two hexagons with this boundary agree.

```agda
pattern hexagon s₁ m s₂ = m , s₁ , s₂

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

A dependent hexagon lifts all six edges over a fixed base hexagon. Each square in the base gives one segment of the Moore path between types of lifts.

```agda
  HexagonP : {ℓp : Level} (P : X → Set ℓp) (H : Hexagon k l r u v z)
    {a' : P a} {b' : P b} {c' : P c} {d' : P d} {e' : P e} {f' : P f}
    (k' : PathP (λ i → P (k i)) a' b')
    (l' : PathP (λ i → P (l i)) a' c') (r' : PathP (λ i → P (r i)) b' d')
    (u' : PathP (λ i → P (u i)) c' e') (v' : PathP (λ i → P (v i)) d' f')
    (z' : PathP (λ i → P (z i)) e' f') → Set ℓp
  HexagonP P (hexagon s₁ _ s₂) k' l' r' u' v' z' =
    MoorePathP ((λ i → PathP (λ j → P (s₁ i j)) (l' i) (r' i)) ▹
      last (λ i → PathP (λ j → P (s₂ i j)) (u' i) (v' i))) k' z'
```

For `H = hexagon s₁ m s₂`, the projections `H .diagonal` and `H .squares` give `m` and the pair `s₁ , s₂`. The same projections work for a lift.

```agda
open Σ public using () renaming (fst to diagonal; snd to squares)
```

## Hexagons of dependent sums

Let `H` be a hexagon of types and `G` a hexagon of families over `H`. The first argument `h` of `ΣHexagonP` chooses an element at each point of `H`. Evaluating `G` at these elements gives the types of the second argument. Pairing the two lifts pointwise gives a lift over the hexagon of dependent sums.

```agda
module _ {ℓ ℓ' : Level} {a b c d e f : Set ℓ}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  {H : Hexagon k l r u v z}
  {A : a → Set ℓ'} {B : b → Set ℓ'} {C : c → Set ℓ'}
  {D : d → Set ℓ'} {E : e → Set ℓ'} {F : f → Set ℓ'}
  {K : PathP (λ i → k i → Set ℓ') A B}
  {L : PathP (λ i → l i → Set ℓ') A C} {R : PathP (λ i → r i → Set ℓ') B D}
  {U : PathP (λ i → u i → Set ℓ') C E} {V : PathP (λ i → v i → Set ℓ') D F}
  {Z : PathP (λ i → z i → Set ℓ') E F}
  {G : HexagonP (λ X → X → Set ℓ') H K L R U V Z}
  where

  ΣHexagonP :
    {a' : Σ a A} {b' : Σ b B} {c' : Σ c C}
    {d' : Σ d D} {e' : Σ e E} {f' : Σ f F}
    {k' : PathP (λ i → Σ (k i) (K i)) a' b'}
    {l' : PathP (λ i → Σ (l i) (L i)) a' c'} {r' : PathP (λ i → Σ (r i) (R i)) b' d'}
    {u' : PathP (λ i → Σ (u i) (U i)) c' e'} {v' : PathP (λ i → Σ (v i) (V i)) d' f'}
    {z' : PathP (λ i → Σ (z i) (Z i)) e' f'}
    (h : HexagonP (λ X → X) H
           (λ i → k' i .fst) (λ i → l' i .fst) (λ i → r' i .fst)
           (λ i → u' i .fst) (λ i → v' i .fst) (λ i → z' i .fst))
    → HexagonP (λ X → X)
        (hexagon (λ i j → G .squares .fst i j (h .squares .fst i j))
                 (λ i → G .diagonal i (h .diagonal i))
                 (λ i j → G .squares .snd i j (h .squares .snd i j)))
        (λ i → k' i .snd) (λ i → l' i .snd) (λ i → r' i .snd)
        (λ i → u' i .snd) (λ i → v' i .snd) (λ i → z' i .snd)
    → HexagonP (λ X → X)
        (hexagon (λ i j → Σ (H .squares .fst i j) (G .squares .fst i j))
                 (λ i → Σ (H .diagonal i) (G .diagonal i))
                 (λ i j → Σ (H .squares .snd i j) (G .squares .snd i j)))
        k' l' r' u' v' z'
  ΣHexagonP (hexagon s₁ m s₂) (hexagon s₁' m' s₂') =
    hexagon (λ i j → s₁ i j , s₁' i j)
            (λ i → m i , m' i)
            (λ i j → s₂ i j , s₂' i j)
```

## Hexagons of dependent products

Let `H` be a hexagon of families `T → Set ℓp`. Evaluating each family at `t` gives the types of a pointwise lift. Taking the dependent product over `T` gives the types of the assembled lift. Both use the same `H`, so `ΠHexagonP` can apply `funExtP` to the middle path and to each row of the two squares.

```agda
module _ {ℓt ℓp : Level} {T : Set ℓt} {a b c d e f : T → Set ℓp}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  where

  ΠHexagonP :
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
  ΠHexagonP h = hexagon
    (λ i → funExtP λ t → h t .squares .fst i)
    (funExtP λ t → h t .diagonal)
    (λ i → funExtP λ t → h t .squares .snd i)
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
