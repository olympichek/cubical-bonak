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
  {segment₁ : A ≡ B} {segment₂ : B ≡ C} {segment₃ : C ≡ Hexagon k l r u v z}
  {x : A} {y : Hexagon k l r u v z}
  where

  isGroupoid→Permutahedron : isGroupoid X →
    MoorePathP (segment₁ ▹ segment₂ ▹ last segment₃) x y
  isGroupoid→Permutahedron g =
    closeMoorePathP _ x (isGroupoid→isPropHexagon g) y
```

The pattern `permutahedron p₁ B₁ p₂ B₂ p₃` follows a dependent Moore path from the initial hexagon `B₀` to the final hexagon `B₃`. The two intermediate hexagons are shared endpoints. For example, `p₁ i1` and `p₂ i0` are both `B₁` by definition.

```agda
pattern permutahedron p₁ B₁ p₂ B₂ p₃ = B₁ , p₁ , B₂ , p₂ , p₃
```

## The boundary

The 24 vertices represent the orders of four face restrictions `q`, `r`, `s` and `w`. Each edge swaps two neighbors. Group the vertices by the position of `w`. For each of its four positions, the six orders of `q`, `r` and `s` give the vertices of a hexagonal section.

The orders ending in `w` form the initial face `B₀`. Those beginning with `w` form the opposite face `B₃`. Between them lie six lateral hexagons and six squares. Draw a diagonal across each lateral hexagon. Three diagonals join three existing edges to form the first intermediate section `B₁`. The other three do the same for `B₂`.

The two squares of each lateral hexagon lie on consecutive prisms. Within each section, the diagonal from `c` to `d` splits the section into two squares. Following that diagonal through a prism divides it into two cubical cells.

The six lateral hexagons are named after the edges of the sections they meet. For example, the diagonal of `hex-l` becomes the edge `l` of `B₁`. Its two squares lie on the first and second prisms.

```agda
module _ {ℓx ℓy ℓz : Level} {X : Set ℓx} {Y : Set ℓy} {Z : Set ℓz}
  (w : Y → X)
  {rfq rfr rfs : Y → X} {w⁺ rfr⁺ rfs⁺ rfq↑ rfr↑ rfs↑ : Z → Y}
  (Kqw : (z : Z) → rfq (w⁺ z) ≡ w (rfq↑ z))
  (Krw : (z : Z) → rfr (w⁺ z) ≡ w (rfr↑ z))
  (Ksw : (z : Z) → rfs (w⁺ z) ≡ w (rfs↑ z))
  {Kqr : (z : Z) → rfq (rfr⁺ z) ≡ rfr (rfq↑ z)}
  {Kqs : (z : Z) → rfq (rfs⁺ z) ≡ rfs (rfq↑ z)}
  {Krs : (z : Z) → rfr (rfs⁺ z) ≡ rfs (rfr↑ z)}
  {sw ws rw wr qw wq : Z}
  {rs qs sr sq qr rq : Z}
  {sw≡ws : sw ≡ ws} {rw≡wr : rw ≡ wr} {qw≡wq : qw ≡ wq}
  {rs≡sr : rs ≡ sr} {qs≡sq : qs ≡ sq} {qr≡rq : qr ≡ rq}
  {rws≡wrs : rfr⁺ ws ≡ w⁺ rs} {qws≡wqs : rfq↑ ws ≡ w⁺ qs}
  {swr≡wsr : rfs⁺ wr ≡ w⁺ sr} {swq≡wsq : rfs⁺ wq ≡ w⁺ sq}
  {qwr≡wqr : rfq↑ wr ≡ w⁺ qr} {rwq≡wrq : rfr↑ wq ≡ w⁺ rq}
  {rsw≡srw : rfr⁺ sw ≡ rfs⁺ rw}
  {qsw≡sqw : rfq↑ sw ≡ rfs⁺ qw}
  {qrw≡rqw : rfq↑ rw ≡ rfr↑ qw}
  {qrs≡rqs : rfq↑ rs ≡ rfr↑ qs}
  {qsr≡sqr : rfq↑ sr ≡ rfs↑ qr}
  {rsq≡srq : rfr↑ sq ≡ rfs↑ rq}
  (hex-l : Hexagon rsw≡srw (cong rfr⁺ sw≡ws) (cong rfs⁺ rw≡wr)
             rws≡wrs swr≡wsr (cong w⁺ rs≡sr))
  (hex-r : Hexagon qsw≡sqw (cong rfq↑ sw≡ws) (cong rfs⁺ qw≡wq)
             qws≡wqs swq≡wsq (cong w⁺ qs≡sq))
  (hex-z : Hexagon qrw≡rqw (cong rfq↑ rw≡wr) (cong rfr↑ qw≡wq)
             qwr≡wqr rwq≡wrq (cong w⁺ qr≡rq))
  (hex-k : Hexagon (Kqr ws) (cong rfq rws≡wrs) (cong rfr qws≡wqs)
             (Kqw rs) (Krw qs) (cong w qrs≡rqs))
  (hex-u : Hexagon (Kqs wr) (cong rfq swr≡wsr) (cong rfs qwr≡wqr)
             (Kqw sr) (Ksw qr) (cong w qsr≡sqr))
  (hex-v : Hexagon (Krs wq) (cong rfr swq≡wsq) (cong rfs rwq≡wrq)
             (Krw sq) (Ksw rq) (cong w rsq≡srq))
  where
```

The two squares of `hex-l`, `hex-r` and `hex-z` map from `Y` into `X` in segments 1 and 2. The squares of `hex-k`, `hex-u` and `hex-v` already lie in `X` and occur in segments 2 and 3. Naturality supplies the other three squares in each of segments 1 and 3.

```agda
  private
    segment₁ segment₂ segment₃ : I → Set ℓx
    segment₁ i = Hexagon (Kqr (sw≡ws i))
      (cong rfq (hex-l .squares .fst i)) (cong rfr (hex-r .squares .fst i))
      (Kqs (rw≡wr i)) (Krs (qw≡wq i)) (cong rfs (hex-z .squares .fst i))
    segment₂ i = Hexagon (hex-k .squares .fst i)
      (cong rfq (hex-l .squares .snd i)) (cong rfr (hex-r .squares .snd i))
      (hex-u .squares .fst i) (hex-v .squares .fst i) (cong rfs (hex-z .squares .snd i))
    segment₃ i = Hexagon (hex-k .squares .snd i)
      (λ j → Kqw (rs≡sr j) i) (λ j → Krw (qs≡sq j) i)
      (hex-u .squares .snd i) (hex-v .squares .snd i) (λ j → Ksw (qr≡rq j) i)

  Permutahedron : segment₁ i0
    → Hexagon qrs≡rqs (cong rfq↑ rs≡sr) (cong rfr↑ qs≡sq)
        qsr≡sqr rsq≡srq (cong rfs↑ qr≡rq)
    → Set ℓx
  Permutahedron B₀ (hexagon s₁ m s₂) =
    MoorePathP
      ((λ i → segment₁ i) ▹ (λ i → segment₂ i) ▹ last (λ i → segment₃ i)) B₀ B₃
    where
    B₃ : segment₃ i1
    B₃ = hexagon (λ i → cong w (s₁ i)) (cong w m) (λ i → cong w (s₂ i))
```

## Transporting the painting hexagon

The painting coherence `σp` lies over `B₀`. The frame permutahedron runs from `B₀` to `B₃`, the image of `B` under `w`. Transporting `σp` along `p₁`, `p₂` and `p₃` gives the layer coherence over `B`.

Each instance of `cohLayerP-filler` lifts one lateral hexagon. For example, the two squares of `lift-l` lie over the squares of `hex-l` and share the lift of its diagonal.

```agda
  module LayerCoherence {ℓp : Level} {P : X → Set ℓp} {S : Y → Set ℓp} {T̃ : Z → Set ℓp}
    (B : Hexagon qrs≡rqs (cong rfq↑ rs≡sr) (cong rfr↑ qs≡sq)
           qsr≡sqr rsq≡srq (cong rfs↑ qr≡rq))
    (Fq : (y : Y) → S y → P (rfq y))
    (Fr : (y : Y) → S y → P (rfr y))
    (Fs : (y : Y) → S y → P (rfs y))
    {Fr⁺ : (z : Z) → T̃ z → S (rfr⁺ z)}
    {Fs⁺ : (z : Z) → T̃ z → S (rfs⁺ z)}
    {Fq↑ : (z : Z) → T̃ z → S (rfq↑ z)}
    {Fr↑ : (z : Z) → T̃ z → S (rfr↑ z)}
    (Hqr : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Kqr z i)) (Fq (rfr⁺ z) (Fr⁺ z c))
               (Fr (rfq↑ z) (Fq↑ z c)))
    (Hqs : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Kqs z i)) (Fq (rfs⁺ z) (Fs⁺ z c))
               (Fs (rfq↑ z) (Fq↑ z c)))
    (Hrs : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Krs z i)) (Fr (rfs⁺ z) (Fs⁺ z c))
               (Fs (rfr↑ z) (Fr↑ z c)))
    {sw′ : T̃ sw} {rw′ : T̃ rw} {qw′ : T̃ qw}
    -- the dependent paths from which the layer hexagons over Y start
    {rsw≡srw′ : PathP (λ i → S (rsw≡srw i)) (Fr⁺ sw sw′) (Fs⁺ rw rw′)}
    {qsw≡sqw′ : PathP (λ i → S (qsw≡sqw i)) (Fq↑ sw sw′) (Fs⁺ qw qw′)}
    {qrw≡rqw′ : PathP (λ i → S (qrw≡rqw i)) (Fq↑ rw rw′) (Fr↑ qw qw′)}
    where

    private
      lift-l = cohLayerP-filler {P = S} {F = Fr⁺} {G = Fs⁺} rsw≡srw′ hex-l
      lift-r = cohLayerP-filler {P = S} {F = Fq↑} {G = Fs⁺} qsw≡sqw′ hex-r
      lift-z = cohLayerP-filler {P = S} {F = Fq↑} {G = Fr↑} qrw≡rqw′ hex-z

      lift-k = cohLayerP-filler {P = P} {F = Fq} {G = Fr}
        (Hqr ws (subst T̃ sw≡ws sw′)) hex-k
      lift-u = cohLayerP-filler {P = P} {F = Fq} {G = Fs}
        (Hqs wr (subst T̃ rw≡wr rw′)) hex-u
      lift-v = cohLayerP-filler {P = P} {F = Fr} {G = Fs}
        (Hrs wq (subst T̃ qw≡wq qw′)) hex-v

    coh2LayerP : {B₀ : segment₁ i0}
      (σp : HexagonP P B₀ (Hqr sw sw′)
              (congP Fq rsw≡srw′) (congP Fr qsw≡sqw′)
              (Hqs rw rw′) (Hrs qw qw′) (congP Fs qrw≡rqw′))
      (cell : Permutahedron B₀ B)
      → HexagonP (λ y → P (w y)) B
          (lift-k .squares .snd i1)
          (λ i → subst P (Kqw (rs≡sr i)) (Fq _ (lift-l .squares .snd i1 i)))
          (λ i → subst P (Krw (qs≡sq i)) (Fr _ (lift-r .squares .snd i1 i)))
          (lift-u .squares .snd i1) (lift-v .squares .snd i1)
          (λ i → subst P (Ksw (qr≡rq i)) (Fs _ (lift-z .squares .snd i1 i)))
    coh2LayerP σp (permutahedron p₁ B₁ p₂ B₂ p₃) =
      fst (fillMoorePathP ((λ i → over₁ i) ▹ (λ i → over₂ i) ▹ last (λ i → over₃ i)) σp)
      where
      over₁ over₂ over₃ : I → Set ℓp
      over₁ i = HexagonP P (p₁ i)
        (Hqr _ (subst-filler T̃ sw≡ws sw′ i))
        (congP Fq (lift-l .squares .fst i))
        (congP Fr (lift-r .squares .fst i))
        (Hqs _ (subst-filler T̃ rw≡wr rw′ i))
        (Hrs _ (subst-filler T̃ qw≡wq qw′ i))
        (congP Fs (lift-z .squares .fst i))
      over₂ i = HexagonP P (p₂ i)
        (lift-k .squares .fst i)
        (congP Fq (lift-l .squares .snd i))
        (congP Fr (lift-r .squares .snd i))
        (lift-u .squares .fst i)
        (lift-v .squares .fst i)
        (congP Fs (lift-z .squares .snd i))
      over₃ i = HexagonP P (p₃ i)
        (lift-k .squares .snd i)
        (λ j → subst-filler P (Kqw (rs≡sr j)) (Fq _ (lift-l .squares .snd i1 j)) i)
        (λ j → subst-filler P (Krw (qs≡sq j)) (Fr _ (lift-r .squares .snd i1 j)) i)
        (lift-u .squares .snd i)
        (lift-v .squares .snd i)
        (λ j → subst-filler P (Ksw (qr≡rq j)) (Fs _ (lift-z .squares .snd i1 j)) i)
```
