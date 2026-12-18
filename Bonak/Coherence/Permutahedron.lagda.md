# Four-face coherence

```agda
module Bonak.Coherence.Permutahedron where

open import Bonak.Lib.Prelude
open import Bonak.Lib.MoorePath
open import Bonak.Coherence.Hexagon
```

A dependent Moore path of length three can end at any prescribed hexagon in a groupoid because the final type is a proposition. The expected type determines the Moore path of types and both endpoints of `isGroupoid→Permutahedron`.

```agda
module _ {ℓ : Level} {X A B C : Set ℓ} {a b c d e f : X}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  {s₁ : A ≡ B} {s₂ : B ≡ C} {s₃ : C ≡ Hexagon k l r u v z}
  {x : A} {y : Hexagon k l r u v z}
  where

  isGroupoid→Permutahedron : isGroupoid X → MoorePathP (s₁ ▹ s₂ ▹ last s₃) x y
  isGroupoid→Permutahedron g =
    closeMoorePathP _ x (isGroupoid→isPropHexagon g) y
```

The pattern `permutahedron p₁ B₁ p₂ B₂ p₃` follows a dependent Moore path from the initial hexagon `B₀` to the final hexagon `B₃`. The two intermediate hexagons are shared endpoints. For example, `p₁ i1` and `p₂ i0` are both `B₁` by definition.

```agda
pattern permutahedron p₁ B₁ p₂ B₂ p₃ = B₁ , p₁ , B₂ , p₂ , p₃
```

The two ends of the permutahedron are hexagons. Its lateral faces are six more hexagons and six naturality squares. The Moore path between the two hexagon types has three segments. In each segment, all six edges vary together, with adjacent edges sharing their endpoints.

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

The three hexagons over `Y` are mapped into `X`. Their two squares occur in segments 1 and 2. The other three hexagons already lie in `X` and contribute their squares in segments 2 and 3. Naturality supplies the remaining three squares in each of segments 1 and 3.

```agda
  private
    segment1 segment2 segment3 : I → Set ℓx
    segment1 i = Hexagon (Kqr (κ' i))
      (cong rfq (hexC2' .snd .fst i)) (cong rfr (hexD2' .snd .fst i))
      (Kqs (κ'C i)) (Krs (κ'E i)) (cong rfs (hexE1 .snd .fst i))
    segment2 i = Hexagon (hexK .snd .fst i)
      (cong rfq (hexC2' .snd .snd i)) (cong rfr (hexD2' .snd .snd i))
      (hexC .snd .fst i) (hexD .snd .fst i) (cong rfs (hexE1 .snd .snd i))
    segment3 i = Hexagon (hexK .snd .snd i)
      (λ j → κqf (C2f' j) i) (λ j → κrf (D2f' j) i)
      (hexC .snd .snd i) (hexD .snd .snd i) (λ j → κsf (E1f j) i)

  Permutahedron : segment1 i0
    → Hexagon E1K (cong r̂fsq C2f') (cong r̂fsr D2f') qCb qDb (cong r̂ss E1f)
    → Set ℓx
  Permutahedron B₀ (hexagon s₁ m s₂) =
    MoorePathP
      ((λ i → segment1 i) ▹ (λ i → segment2 i) ▹ last (λ i → segment3 i)) B₀ final
    where
    final : segment3 i1
    final = hexagon (λ i → cong w (s₁ i)) (cong w m) (λ i → cong w (s₂ i))
```

## Transporting the painting hexagon

The two inputs of `coh2LayerP` share a frame hexagon `B₀`. The painting coherence `σp` lies over `B₀`, and the frame permutahedron `cell` runs from `B₀` to the image of `B` under `w`. Transporting `σp` along the three segments of `cell` gives the layer coherence over `B`.

Each of the six instances of `cohLayerP-filler` supplies a pair of squares along the sides. The pairs `upper`, `upperC` and `upperD` lie over the hexagons in `Y`, and `lowK`, `lowC` and `lowD` lie over the hexagons in `X`. Their shared edges agree by construction.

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
      upper = snd (cohLayerP-filler {P = S} {F = F̂sq} {G = F̂sr} HCPE1 hexE1)
      upperC = snd (cohLayerP-filler {P = S} {F = F̂r} {G = Ĝs} HCPC2 hexC2')
      upperD = snd (cohLayerP-filler {P = S} {F = F̂sq} {G = Ĝs} HCPD2 hexD2')

      lowK = snd (cohLayerP-filler {P = P} {F = Fq} {G = Fr}
        (Hqr bK (subst T̃ κ' cS̃)) hexK)
      lowC = snd (cohLayerP-filler {P = P} {F = Fq} {G = Fs}
        (Hqs bC (subst T̃ κ'C c̃C)) hexC)
      lowD = snd (cohLayerP-filler {P = P} {F = Fr} {G = Fs}
        (Hrs bD (subst T̃ κ'E c̃E)) hexD)

    coh2LayerP : {B₀ : segment1 i0}
      (σp : HexagonP P B₀ (Hqr mSb cS̃)
              (congP Fq HCPC2) (congP Fr HCPD2)
              (Hqs nRb c̃C) (Hrs nEb c̃E) (congP Fs HCPE1))
      (cell : Permutahedron B₀ B)
      → HexagonP (λ y → P (w y)) B
          (lowK .snd i1)
          (λ i → subst P (κqf (C2f' i)) (Fq _ (upperC .snd i1 i)))
          (λ i → subst P (κrf (D2f' i)) (Fr _ (upperD .snd i1 i)))
          (lowC .snd i1) (lowD .snd i1)
          (λ i → subst P (κsf (E1f i)) (Fs _ (upper .snd i1 i)))
    coh2LayerP σp (permutahedron p₁ B₁ p₂ B₂ p₃) =
      fst (fillMoorePathP ((λ i → over1 i) ▹ (λ i → over2 i) ▹ last (λ i → over3 i)) σp)
      where
      over1 over2 over3 : I → Set ℓp
      over1 i = HexagonP P (p₁ i)
        (Hqr _ (subst-filler T̃ κ' cS̃ i))
        (congP Fq (upperC .fst i))
        (congP Fr (upperD .fst i))
        (Hqs _ (subst-filler T̃ κ'C c̃C i))
        (Hrs _ (subst-filler T̃ κ'E c̃E i))
        (congP Fs (upper .fst i))
      over2 i = HexagonP P (p₂ i)
        (lowK .fst i)
        (congP Fq (upperC .snd i))
        (congP Fr (upperD .snd i))
        (lowC .fst i)
        (lowD .fst i)
        (congP Fs (upper .snd i))
      over3 i = HexagonP P (p₃ i)
        (lowK .snd i)
        (λ j → subst-filler P (κqf (C2f' j)) (Fq _ (upperC .snd i1 j)) i)
        (λ j → subst-filler P (κrf (D2f' j)) (Fr _ (upperD .snd i1 j)) i)
        (lowC .snd i)
        (lowD .snd i)
        (λ j → subst-filler P (κsf (E1f j)) (Fs _ (upper .snd i1 j)) i)
```
