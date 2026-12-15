# Four-face coherence

```agda
module Bonak.Coherence.Permutahedron where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Chain
open import Bonak.Coherence.Hexagon

open Chain₂
open Chain₃ using (ab; bc; cd)
```

A three-stage chain can end at any prescribed hexagon in a groupoid. Only the final type matters for this step. The expected chain type determines all three stages and both endpoints of `isGroupoid→Permutahedron`.

```agda
module _ {ℓ : Level} {X A B C : Set ℓ} {a b c d e f : X}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  {s₁ : A ≡ B} {s₂ : B ≡ C} {s₃ : C ≡ Hexagon k l r u v z}
  {x : A} {y : Hexagon k l r u v z}
  where

  isGroupoid→Permutahedron : isGroupoid X → Chain₃ s₁ s₂ s₃ x y
  isGroupoid→Permutahedron g = close₃ s₁ s₂ s₃ x (isGroupoid→isPropHexagon g) y
```

The two ends of the permutahedron are hexagons. Its lateral faces are six more hexagons and six naturality squares. Moving between the ends takes three stages. In each stage, all six edges vary together, with adjacent edges sharing their endpoints.

```agda
module _ {ℓx ℓy ℓz : Level} {X : Set ℓx} {Y : Set ℓy} {Z : Set ℓz}
  (w : Y → X)
  {rfq rfr rfs : Y → X} {w⁺ r̂fr r̂fs r̂fsq r̂fsr r̂ss : Z → Y}
  (κqf : (z : Z) → rfq (w⁺ z) ≡ w (r̂fsq z))
  (κrf : (z : Z) → rfr (w⁺ z) ≡ w (r̂fsr z))
  (κsf : (z : Z) → rfs (w⁺ z) ≡ w (r̂ss z))
  -- frame face-commutation coherences
  {Kqr : (z : Z) → rfq (r̂fr z) ≡ rfr (r̂fsq z)}
  {Kqs : (z : Z) → rfq (r̂fs z) ≡ rfs (r̂fsq z)}
  {Krs : (z : Z) → rfr (r̂fs z) ≡ rfs (r̂fsr z)}
  {mSb bK nRb bC nEb bD : Z}
  {dRK dEK dRC dRD dEC dED : Z}
  {κ'  : mSb ≡ bK}
  {κ'C : nRb ≡ bC}
  {κ'E : nEb ≡ bD}
  -- the paths in Z and Y of the six layer hexagons
  {C2f' : dRK ≡ dRC} {D2f' : dEK ≡ dRD} {E1f : dEC ≡ dED}
  {C2K : r̂fr bK ≡ w⁺ dRK} {D2K : r̂fsq bK ≡ w⁺ dEK}
  {sC : r̂fs bC ≡ w⁺ dRC} {sD : r̂fs bD ≡ w⁺ dRD}
  {D2C : r̂fsq bC ≡ w⁺ dEC} {D1E1 : r̂fsr bD ≡ w⁺ dED}
  {KC2 : r̂fr mSb ≡ r̂fs nRb} {KD2 : r̂fsq mSb ≡ r̂fs nEb}
  {KE1 : r̂fsq nRb ≡ r̂fsr nEb}
  {E1K : r̂fsq dRK ≡ r̂fsr dEK}
  {qCb : r̂fsq dRC ≡ r̂ss dEC} {qDb : r̂fsr dRD ≡ r̂ss dED}
  -- the six base hexagons
  (hexK : Hexagon (Kqr bK) (cong rfq C2K) (cong rfr D2K)
           (κqf dRK) (κrf dEK) (cong w E1K))
  (hexE1 : Hexagon KE1 (cong r̂fsq κ'C) (cong r̂fsr κ'E) D2C D1E1 (cong w⁺ E1f))
  (hexC2' : Hexagon KC2 (cong r̂fr κ') (cong r̂fs κ'C) C2K sC (cong w⁺ C2f'))
  (hexD2' : Hexagon KD2 (cong r̂fsq κ') (cong r̂fs κ'E) D2K sD (cong w⁺ D2f'))
  (hexC : Hexagon (Kqs bC) (cong rfq sC) (cong rfs D2C)
           (κqf dRC) (κsf dEC) (cong w qCb))
  (hexD : Hexagon (Krs bD) (cong rfr sD) (cong rfs D1E1)
           (κrf dRD) (κsf dED) (cong w qDb))
  where
```

The three hexagons over `Y` are mapped into `X`. Their two squares occur in stages 1 and 2. The other three hexagons already lie in `X` and contribute their squares in stages 2 and 3. Naturality supplies the remaining three squares in each of stages 1 and 3.

```agda
  private
    stage1 stage2 stage3 : I → Set ℓx
    stage1 i = Hexagon (Kqr (κ' i))
      (λ j → rfq (first hexC2' i j)) (λ j → rfr (first hexD2' i j))
      (Kqs (κ'C i)) (Krs (κ'E i)) (λ j → rfs (first hexE1 i j))
    stage2 i = Hexagon (first hexK i)
      (λ j → rfq (second hexC2' i j)) (λ j → rfr (second hexD2' i j))
      (first hexC i) (first hexD i) (λ j → rfs (second hexE1 i j))
    stage3 i = Hexagon (second hexK i)
      (λ j → κqf (C2f' j) i) (λ j → κrf (D2f' j) i)
      (second hexC i) (second hexD i) (λ j → κsf (E1f j) i)

  Permutahedron : stage1 i0
    → Hexagon E1K (cong r̂fsq C2f') (cong r̂fsr D2f') qCb qDb (cong r̂ss E1f)
    → Set ℓx
  Permutahedron B₀ B =
    Chain₃ (λ i → stage1 i) (λ i → stage2 i) (λ i → stage3 i) B₀ final
    where
    final : stage3 i1
    final = chain₂ (cong w (mid B))
      (λ i j → w (first B i j)) (λ i j → w (second B i j))
```

## Transporting the painting hexagon

The two inputs of `coh2LayerP` share a frame hexagon `B₀`. The painting coherence `σp` lies over `B₀`, and the frame permutahedron `cell` runs from `B₀` to the image of `B` under `w`. Transporting `σp` along the three stages of `cell` gives the layer coherence over `B`.

The six instances of `cohLayerP-filler` supply the lifted squares along the sides, including the middle edges shared by consecutive stages.

```agda
  module LayerCoherence {ℓp : Level} {P : X → Set ℓp} {S : Y → Set ℓp} {T̃ : Z → Set ℓp}
    (B : Hexagon E1K (cong r̂fsq C2f') (cong r̂fsr D2f') qCb qDb (cong r̂ss E1f))
    (Fq : (y : Y) → S y → P (rfq y))
    (Fr : (y : Y) → S y → P (rfr y))
    (Fs : (y : Y) → S y → P (rfs y))
    {F̂r  : (z : Z) → T̃ z → S (r̂fr z)}
    {Ĝs  : (z : Z) → T̃ z → S (r̂fs z)}
    {F̂sq : (z : Z) → T̃ z → S (r̂fsq z)}
    {F̂sr : (z : Z) → T̃ z → S (r̂fsr z)}
    (Hqr : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Kqr z i)) (Fq (r̂fr z) (F̂r z c))
               (Fr (r̂fsq z) (F̂sq z c)))
    (Hqs : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Kqs z i)) (Fq (r̂fs z) (Ĝs z c))
               (Fs (r̂fsq z) (F̂sq z c)))
    (Hrs : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Krs z i)) (Fr (r̂fs z) (Ĝs z c))
               (Fs (r̂fsr z) (F̂sr z c)))
    {cS̃ : T̃ mSb} {c̃C : T̃ nRb} {c̃E : T̃ nEb}
    -- the dependent paths from which the layer hexagons over Y start
    {HCPC2 : PathP (λ i → S (KC2 i)) (F̂r mSb cS̃) (Ĝs nRb c̃C)}
    {HCPD2 : PathP (λ i → S (KD2 i)) (F̂sq mSb cS̃) (Ĝs nEb c̃E)}
    {HCPE1 : PathP (λ i → S (KE1 i)) (F̂sq nRb c̃C) (F̂sr nEb c̃E)}
    where

    private
      upper = cohLayerP-filler {P = S} {rf0 = w⁺} {F = F̂sq} {G = F̂sr} HCPE1 hexE1
      upperC = cohLayerP-filler {P = S} {rf0 = w⁺} {F = F̂r} {G = Ĝs} HCPC2 hexC2'
      upperD = cohLayerP-filler {P = S} {rf0 = w⁺} {F = F̂sq} {G = Ĝs} HCPD2 hexD2'

      lowK = cohLayerP-filler {P = P} {rf0 = w} {F = Fq} {G = Fr}
        (Hqr bK (subst T̃ κ' cS̃)) hexK
      lowC = cohLayerP-filler {P = P} {rf0 = w} {F = Fq} {G = Fs}
        (Hqs bC (subst T̃ κ'C c̃C)) hexC
      lowD = cohLayerP-filler {P = P} {rf0 = w} {F = Fr} {G = Fs}
        (Hrs bD (subst T̃ κ'E c̃E)) hexD

    coh2LayerP : {B₀ : stage1 i0}
      (σp : HexagonP P B₀ (Hqr mSb cS̃)
              (λ i → Fq (KC2 i) (HCPC2 i)) (λ i → Fr (KD2 i) (HCPD2 i))
              (Hqs nRb c̃C) (Hrs nEb c̃E) (λ i → Fs (KE1 i) (HCPE1 i)))
      (cell : Permutahedron B₀ B)
      → HexagonP (λ y → P (w y)) B
          (second lowK i1)
          (λ i → subst P (κqf (C2f' i)) (Fq _ (second upperC i1 i)))
          (λ i → subst P (κrf (D2f' i)) (Fr _ (second upperD i1 i)))
          (second lowC i1) (second lowD i1)
          (λ i → subst P (κsf (E1f i)) (Fs _ (second upper i1 i)))
    coh2LayerP σp cell =
      fst (fill₃ (λ i → over1 i) (λ i → over2 i) (λ i → over3 i) σp)
      where
      over1 over2 over3 : I → Set ℓp
      over1 i = HexagonP P (ab cell i)
        (Hqr _ (subst-filler T̃ κ' cS̃ i))
        (λ j → Fq _ (first upperC i j))
        (λ j → Fr _ (first upperD i j))
        (Hqs _ (subst-filler T̃ κ'C c̃C i))
        (Hrs _ (subst-filler T̃ κ'E c̃E i))
        (λ j → Fs _ (first upper i j))
      over2 i = HexagonP P (bc cell i)
        (first lowK i)
        (λ j → Fq _ (second upperC i j))
        (λ j → Fr _ (second upperD i j))
        (first lowC i)
        (first lowD i)
        (λ j → Fs _ (second upper i j))
      over3 i = HexagonP P (cd cell i)
        (second lowK i)
        (λ j → subst-filler P (κqf (C2f' j)) (Fq _ (second upperC i1 j)) i)
        (λ j → subst-filler P (κrf (D2f' j)) (Fr _ (second upperD i1 j)) i)
        (second lowC i)
        (second lowD i)
        (λ j → subst-filler P (κsf (E1f j)) (Fs _ (second upper i1 j)) i)
```
