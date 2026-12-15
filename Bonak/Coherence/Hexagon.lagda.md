# Three-face coherence

```agda
module Bonak.Coherence.Hexagon where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Chain
```

The top edge `k` and the bottom edge `z` are joined by two paths on each side. The pattern `hexagon m s t` names the middle edge `m` and the two squares `s` and `t` that share it. The same pattern works for the lifts of these three components.

The final type of the chain is `e ≡ f`. In a set this type is a proposition, so the chain can be closed at `z`. In a groupoid it is a set, so any two chains with this boundary agree.

```agda
pattern hexagon m s t = m , s , t

Hexagon : {ℓ : Level} {X : Set ℓ} {a b c d e f : X}
  (k : a ≡ b) (l : a ≡ c) (r : b ≡ d) (u : c ≡ e) (v : d ≡ f) (z : e ≡ f)
  → Set ℓ
Hexagon k l r u v z = Chain ((λ i → l i ≡ r i) ▹ last (λ i → u i ≡ v i)) k z

module _ {ℓ : Level} {X : Set ℓ} {a b c d e f : X}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  where

  private
    sides = (λ i → l i ≡ r i) ▹ last (λ i → u i ≡ v i)

  isSet→Hexagon : isSet X → Hexagon k l r u v z
  isSet→Hexagon h = closeChain sides k (h e f) z

  isGroupoid→isPropHexagon : isGroupoid X → isProp (Hexagon k l r u v z)
  isGroupoid→isPropHexagon h = truncatedChain 0 sides k z (h e f)
```

A dependent hexagon lifts all six edges over a fixed base hexagon. Its two stages are paths between types of lifts, one for each square in the base.

```agda
  HexagonP : {ℓp : Level} (P : X → Set ℓp) (H : Hexagon k l r u v z)
    {a' : P a} {b' : P b} {c' : P c} {d' : P d} {e' : P e} {f' : P f}
    (k' : PathP (λ i → P (k i)) a' b')
    (l' : PathP (λ i → P (l i)) a' c') (r' : PathP (λ i → P (r i)) b' d')
    (u' : PathP (λ i → P (u i)) c' e') (v' : PathP (λ i → P (v i)) d' f')
    (z' : PathP (λ i → P (z i)) e' f') → Set ℓp
  HexagonP P (hexagon _ f g) k' l' r' u' v' z' =
    Chain ((λ i → PathP (λ j → P (f i j)) (l' i) (r' i)) ▹
      last (λ i → PathP (λ j → P (g i j)) (u' i) (v' i))) k' z'
```

## The layer coherence

The first fill takes the painting coherence `HCP` to a path over the middle edge. The second fill starts there and yields `cohLayerP`. The two fills together give `cohLayerP-filler`.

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
  (H : Hexagon K (cong rfF C2) (cong rfG D2) C1 D1 (cong rf0 E1))
  where

  private
    left : (i : I) → P (rfF (C2 i))
    left i = F (C2 i) (subst-filler S2 C2 aL i)
    right : (i : I) → P (rfG (D2 i))
    right i = G (D2 i) (subst-filler S3 D2 aR i)
    left' = subst-filler P C1 (left i1)
    right' = subst-filler P D1 (right i1)

    fill =
      let hexagon _ f g = H
      in fillChain ((λ i → PathP (λ j → P (f i j)) (left i) (right i)) ▹
              last (λ i → PathP (λ j → P (g i j)) (left' i) (right' i))) HCP

  cohLayerP : PathP (λ i → P (rf0 (E1 i)))
      (subst P C1 (F m2 (subst S2 C2 aL)))
      (subst P D1 (G n2 (subst S3 D2 aR)))
  cohLayerP = fst fill

  cohLayerP-filler : HexagonP P H HCP (λ i → left i) (λ i → right i)
                      left' right' cohLayerP
  cohLayerP-filler = snd fill
```
