------------------------------------------------------------------------
-- Bonak.Coherence.Permutahedron — four-face coherence.
------------------------------------------------------------------------

module Bonak.Coherence.Permutahedron where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Pasting
open import Bonak.Coherence.Hexagon

-- The lateral faces of the layer 2-coherence. NatSquare extends a
-- layer square along a path in its source. MapSquare maps a layer
-- square and transports the result. The two remaining faces each
-- compose one square of each kind.

-- Each side of the naturality square starts with cong f p. The
-- adjoining layer square extends it by cong f q ∙ r. Fill over p ∙ q
-- before applying f, so the final edge is cong f (p ∙ q) ∙ r,
-- exactly the boundary of the mapped layer square.
module _ {ℓa ℓx : Level} {A : Set ℓa} {X : Set ℓx}
  (f : A → X) {x y z : A} (p : x ≡ y) (q : y ≡ z)
  {t : X} (r : f z ≡ t)
  where

  natSide-fill : (k o m : I) → X
  natSide-fill k o m =
    hfill (λ j → λ { (m = i0) → f x
                   ; (m = i1) → compPath-filler (cong f q) r j o
                   ; (o = i0) → f (p m) })
          (inS (f (compPath-filler p q o m))) k

  natSide : PathP (λ o → f x ≡ (cong f q ∙ r) o)
              (cong f p) (cong f (p ∙ q) ∙ r)
  natSide o m = natSide-fill i1 o m

  natSideP : {ℓp : Level} {P : X → Set ℓp} {S : A → Set ℓp}
    (F : (a : A) → S a → P (f a))
    {u : S x} {v : S y} (α : PathP (λ m → S (p m)) u v)
    → SquareP (λ o m → P (natSide o m))
        (λ m → F (p m) (α m))
        (compPathP {P = P}
          (λ m → F ((p ∙ q) m) (compPathP {P = S} α (subst-filler S q v) m))
          (subst-filler P r (F z (subst S q v))))
        refl (layerSide {P = P} F q r v)
  natSideP {P = P} {S = S} F {u} {v} α o m =
    comp′ (λ k → P (natSide-fill k o m))
      (λ j → λ { (m = i0) → F x u
               ; (m = i1) → layerSide-fill {P = P} F q r v j o
               ; (o = i0) → F (p m) (α m) })
      (F (compPath-filler p q o m) (compPathP-filler {P = S} α (subst-filler S q v) o m))

module NatSquare {ℓz ℓt ℓx ℓs : Level} {Z : Set ℓz}
  {T1 : Set ℓt} {T2 T3 : Set ℓs} {X : Set ℓx}
  {rf0 : T1 → X} {rfF : T2 → X} {rfG : T3 → X}
  {u : Z → T2} {v : Z → T3}
  (K : (z : Z) → rfF (u z) ≡ rfG (v z))
  {z₀ z₁ : Z} (κ : z₀ ≡ z₁)
  {d1 d2 : T1} {E1 : d1 ≡ d2}
  {m2 : T2} {C2 : u z₁ ≡ m2} {n2 : T3} {D2 : v z₁ ≡ n2}
  {C1 : rfF m2 ≡ rf0 d1} {D1 : rfG n2 ≡ rf0 d2}
  (sq : Hexagon rfF rf0 rfG C2 E1 D2 C1 (K z₁) D1)
  where

  layerSquareNat-fill : (o m i : I) → X
  layerSquareNat-fill o m i =
    squareCube-fill (λ _ → K z₀) (λ j → sq j)
      (λ j → natSide rfF (cong u κ) C2 C1 j)
      (λ j → natSide rfG (cong v κ) D2 D1 j)
      (λ m i → K (κ m) i) o m i

  layerSquareNat : Hexagon rfF rf0 rfG (cong u κ ∙ C2) E1 (cong v κ ∙ D2) C1 (K z₀) D1
  layerSquareNat m i = layerSquareNat-fill i1 m i

  module _ {ℓc ℓp : Level} {C : Z → Set ℓc} {P : X → Set ℓp}
    {S2 : T2 → Set ℓp} {S3 : T3 → Set ℓp}
    (F : (m : T2) → S2 m → P (rfF m))
    (G : (n : T3) → S3 n → P (rfG n))
    {U : (z : Z) → C z → S2 (u z)} {V : (z : Z) → C z → S3 (v z)}
    (H : (z : Z) (c : C z)
         → PathP (λ i → P (K z i)) (F (u z) (U z c)) (G (v z) (V z c)))
    (c : C z₀)
    where

    private
      ĉ = subst-filler C κ c
      fill = layerSquare {P = P} {rf0 = rf0} {F = F} {G = G} (H z₁ (subst C κ c)) sq
      left  = natSideP rfF (cong u κ) C2 C1 {P = P} F (λ m → U (κ m) (ĉ m))
      right = natSideP rfG (cong v κ) D2 D1 {P = P} G (λ m → V (κ m) (ĉ m))

    layerSquareNatP : SquareP (λ m i → P (layerSquareNat m i))
      (H z₀ c) (λ i → fill i1 i) (λ m → left i1 m) (λ m → right i1 m)
    layerSquareNatP = squareCubeP (λ j m i → P (layerSquareNat-fill j m i))
      (λ _ → H z₀ c) (λ j → fill j) (λ j → left j) (λ j → right j)
      (λ m i → H (κ m) (ĉ m) i)

open NatSquare public using (layerSquareNat; layerSquareNatP)

-- A layer square one storey up, mapped by a painting restriction F and
-- stacked on the transport of its far side along the family κ.
module MapSquare {ℓz ℓy ℓx : Level} {Z : Set ℓz} {Y : Set ℓy} {X : Set ℓx}
  (rf : Y → X) {w⁺ : Z → Y} {g : Z → X}
  (κ : (z : Z) → rf (w⁺ z) ≡ g z)
  {d1 d2 : Z} {E1 : d1 ≡ d2}
  {y₀ y₁ : Y} {top : y₀ ≡ y₁} {c : y₀ ≡ w⁺ d1} {d : y₁ ≡ w⁺ d2}
  (sq : Square top (cong w⁺ E1) c d)
  where

  layerSquareMap : Hexagon rf g rf c E1 d (κ d1) (cong rf top) (κ d2)
  layerSquareMap = (λ m j → rf (sq m j)) ∙v (λ m j → κ (E1 j) m)

  module _ {ℓp ℓs : Level} {P : X → Set ℓp} {S : Y → Set ℓs}
    (F : (y : Y) → S y → P (rf y))
    (fill : (m j : I) → S (sq m j))
    where

    private
      open Over P
      a : (m j : I) → P (rf (sq m j))
      a m j = F (sq m j) (fill m j)
      t : (j : I) → PathP (λ m → P (κ (E1 j) m)) (a i1 j) (subst P (κ (E1 j)) (a i1 j))
      t j = subst-filler P (κ (E1 j)) (a i1 j)

    layerSquareMapP : SquareP (λ m j → P (layerSquareMap m j))
      (λ j → a i0 j) (λ j → t j i1)
      (compPathP {P = P} (λ m → a m i0) (t i0))
      (compPathP {P = P} (λ m → a m i1) (t i1))
    layerSquareMapP = (λ m j → a m j) ∙vP (λ m j → t j m)

open MapSquare public using (layerSquareMap; layerSquareMapP)

-- Paste a mapped square and a naturality square along their shared
-- side. At m = i1 the cube needs the image of the composite in Y.
-- Prescribe that filler directly to keep both corner paths fixed.
module LayerSquareMapNat {ℓx ℓy : Level} {X : Set ℓx} {Y : Set ℓy}
  (w : Y → X) {x y z : Y} (p : x ≡ y) (q : y ≡ z)
  {a b c : X} {u : a ≡ b} {v : b ≡ c}
  {l : a ≡ w x} {mid : b ≡ w y} {r : c ≡ w z}
  (left : Square u (cong w p) l mid)
  (right : Square v (cong w q) mid r)
  where

  private
    paste-fill : (j m i : I) → X
    paste-fill j m i =
      hfill (λ k → λ { (i = i0) → left m i0
                     ; (i = i1) → right m k
                     ; (m = i1) → w (compPath-filler p q k i) })
            (inS (left m i)) j

  layerSquareMapNat : Square (u ∙ v) (cong w (p ∙ q)) l r
  layerSquareMapNat m i = paste-fill i1 m i

  module _ {ℓp : Level} {P : X → Set ℓp}
    {a' : P a} {b' : P b} {c' : P c} {x' : P (w x)} {y' : P (w y)} {z' : P (w z)}
    {u' : PathP (λ i → P (u i)) a' b'} {v' : PathP (λ i → P (v i)) b' c'}
    {p' : PathP (λ i → P (w (p i))) x' y'} {q' : PathP (λ i → P (w (q i))) y' z'}
    {l' : PathP (λ m → P (l m)) a' x'} {mid' : PathP (λ m → P (mid m)) b' y'}
    {r' : PathP (λ m → P (r m)) c' z'}
    (leftP : SquareP (λ m i → P (left m i)) u' p' l' mid')
    (rightP : SquareP (λ m i → P (right m i)) v' q' mid' r')
    where

    layerSquareMapNatP : SquareP (λ m i → P (layerSquareMapNat m i))
      (compPathP {P = P} u' v') (compPathP {P = λ y → P (w y)} p' q') l' r'
    layerSquareMapNatP m i =
      comp′ (λ j → P (paste-fill j m i))
        (λ k → λ { (i = i0) → l' m
                 ; (i = i1) → rightP m k
                 ; (m = i1) → compPathP-filler {P = λ y → P (w y)} p' q' k i })
        (leftP m i)

open LayerSquareMapNat public using (layerSquareMapNat; layerSquareMapNatP)

------------------------------------------------------------------------
-- The layer 2-coherence over abstract families.
--
-- The six intermediate frame hexagons give two single squares and
-- two pairs of squares. Their shared sides agree definitionally.
-- Working over abstract families keeps Kan operations neutral while
-- Agda checks the pasting. At concrete Σ-types the same operations
-- compute componentwise and expand the boundary terms.
--
-- The parameters are one storey of tower data. X, Y, Z are the frame
-- domains of three consecutive dimensions with painting families P, S,
-- T̃. The map w restricts to the zeroth face. The κ-families commute
-- each of the q-, r- and s-face restrictions with that face. The
-- K/H-families commute pairs of faces on frames and paintings.
-- The six base squares are those of the six layer squares in the
-- lateral cells. HCPC2, HCPD2 and HCPE1 are the painting coherences
-- of the three upper ones.
------------------------------------------------------------------------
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
  -- the Z- and Y-level paths of the six filler packs
  {C2f' : dRK ≡ dRC} {D2f' : dEK ≡ dRD} {E1f : dEC ≡ dED}
  {C2K : r̂fr bK ≡ w⁺ dRK} {D2K : r̂fsq bK ≡ w⁺ dEK}
  {sC : r̂fs bC ≡ w⁺ dRC} {sD : r̂fs bD ≡ w⁺ dRD}
  {D2C : r̂fsq bC ≡ w⁺ dEC} {D1E1 : r̂fsr bD ≡ w⁺ dED}
  {KC2 : r̂fr mSb ≡ r̂fs nRb} {KD2 : r̂fsq mSb ≡ r̂fs nEb}
  {KE1 : r̂fsq nRb ≡ r̂fsr nEb}
  {E1K : r̂fsq dRK ≡ r̂fsr dEK}
  {qCb : r̂fsq dRC ≡ r̂ss dEC} {qDb : r̂fsr dRD ≡ r̂ss dED}
  -- the six base squares
  (sqK : Hexagon rfq w rfr C2K E1K D2K (κqf dRK) (Kqr bK) (κrf dEK))
  (sqE1 : Hexagon r̂fsq w⁺ r̂fsr κ'C E1f κ'E D2C KE1 D1E1)
  (sqC2' : Hexagon r̂fr w⁺ r̂fs κ' C2f' κ'C C2K KC2 sC)
  (sqD2' : Hexagon r̂fsq w⁺ r̂fs κ' D2f' κ'E D2K KD2 sD)
  (sqC : Hexagon rfq w rfs sC qCb D2C (κqf dRC) (Kqs bC) (κsf dEC))
  (sqD : Hexagon rfr w rfs sD qDb D1E1 (κrf dRD) (Krs bD) (κsf dED))
  where

  private
    module M = MapSquare rfs κsf sqE1
    module N = NatSquare {rf0 = w} {rfF = rfq} {rfG = rfr} Kqr κ' sqK

    module MC = MapSquare rfq κqf sqC2'
    module NC = NatSquare {rf0 = w} {rfF = rfq} {rfG = rfs} Kqs κ'C sqC
    module C = LayerSquareMapNat w (cong r̂fsq C2f') qCb
      MC.layerSquareMap NC.layerSquareNat

    module MD = MapSquare rfr κrf sqD2'
    module ND = NatSquare {rf0 = w} {rfF = rfr} {rfG = rfs} Krs κ'E sqD
    module D = LayerSquareMapNat w (cong r̂fsr D2f') qDb
      MD.layerSquareMap ND.layerSquareNat

  module FrameHexagons
    (B₀ : Hexagon rfq rfs rfr KC2 KE1 KD2 (Kqs nRb) (Kqr mSb) (Krs nEb))
    (B : Hexagon r̂fsq r̂ss r̂fsr C2f' E1f D2f' qCb E1K qDb)
    where

    -- The four lateral squares paste the six intermediate hexagons
    -- with the naturality squares of the frame maps.
    Permutahedron : Set ℓx
    Permutahedron = Cube
      (λ m → N.layerSquareNat m)
      (λ m → M.layerSquareMap m)
      (λ m → C.layerSquareMapNat m)
      (λ m → D.layerSquareMapNat m) B₀ (λ i j → w (B i j))

    -- Specialize the filler over abstract frames. Inferring the
    -- lateral faces at concrete tower types expands the term checked
    -- in the recursive painting coherence.
    fillPermutahedron : CubeFiller X → Permutahedron
    fillPermutahedron fillCube = fillCube B₀ (λ i j → w (B i j))

  open FrameHexagons public using (Permutahedron)

  module LayerCoherence {ℓp : Level} {P : X → Set ℓp} {S : Y → Set ℓp} {T̃ : Z → Set ℓp}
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
    -- the mid-level painting-coherence premises of the upper fillers
    {HCPC2 : PathP (λ i → S (KC2 i)) (F̂r mSb cS̃) (Ĝs nRb c̃C)}
    {HCPD2 : PathP (λ i → S (KD2 i)) (F̂sq mSb cS̃) (Ĝs nEb c̃E)}
    {HCPE1 : PathP (λ i → S (KE1 i)) (F̂sq nRb c̃C) (F̂sr nEb c̃E)}
    -- The painting 2-coherence at the restricted point.
    {B₀ : Hexagon rfq rfs rfr KC2 KE1 KD2 (Kqs nRb) (Kqr mSb) (Krs nEb)}
    (σp : HexagonP P Fq Fs Fr B₀ HCPC2 HCPE1 HCPD2
            (Hqs nRb c̃C) (Hqr mSb cS̃) (Hrs nEb c̃E))
    (B : Hexagon r̂fsq r̂ss r̂fsr C2f' E1f D2f' qCb E1K qDb)
    where

    open FrameHexagons B₀ B public using (fillPermutahedron)

    private
      upper = layerSquare {P = S} {rf0 = w⁺} {F = F̂sq} {G = F̂sr} HCPE1 sqE1
      upperC = layerSquare {P = S} {rf0 = w⁺} {F = F̂r} {G = Ĝs} HCPC2 sqC2'
      upperD = layerSquare {P = S} {rf0 = w⁺} {F = F̂sq} {G = Ĝs} HCPD2 sqD2'

    coh2LayerP : Permutahedron B₀ B → HexagonP (λ y → P (w y))
      (λ z u → subst P (κqf z) (Fq (w⁺ z) u))
      (λ z u → subst P (κsf z) (Fs (w⁺ z) u))
      (λ z u → subst P (κrf z) (Fr (w⁺ z) u)) B
      (upperC i1) (upper i1) (upperD i1)
      (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fs} (Hqs bC (subst T̃ κ'C c̃C)) sqC)
      (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fr} (Hqr bK (subst T̃ κ' cS̃)) sqK)
      (cohLayerP {P = P} {rf0 = w} {F = Fr} {G = Fs} (Hrs bD (subst T̃ κ'E c̃E)) sqD)
    coh2LayerP cell = squareCubeP (λ m i j → P (cell m i j))
      (λ m → N.layerSquareNatP {P = P} Fq Fr Hqr cS̃ m)
      (λ m → M.layerSquareMapP {P = P} Fs (λ j i → upper j i) m)
      (λ m → C.layerSquareMapNatP {P = P}
        (MC.layerSquareMapP {P = P} Fq (λ j i → upperC j i))
        (NC.layerSquareNatP {P = P} Fq Fs Hqs c̃C) m)
      (λ m → D.layerSquareMapNatP {P = P}
        (MD.layerSquareMapP {P = P} Fr (λ j i → upperD j i))
        (ND.layerSquareNatP {P = P} Fr Fs Hrs c̃E) m) σp

  open LayerCoherence public using (coh2LayerP)
