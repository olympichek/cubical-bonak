# Four-face coherence

```agda
module Bonak.Truncations.Coherence.Permutahedron where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isGroupoid)
open import Bonak.Lib.MoorePath
open import Bonak.Truncations.Coherence.Hexagon
```

A permutahedron is a dependent Moore path of length three between [hexagons](/Bonak/Truncations/Coherence/Hexagon.lagda.md). In each segment all six edges vary together. At each point of the segment the type of the section is a `Hexagon`.

The pattern `permutahedron p₁ B₁ p₂ B₂ p₃` follows the path from the initial hexagon `B₀` to the final hexagon `B₃`. The intermediate hexagons are shared endpoints. For example, `p₁ i1` and `p₂ i0` are both `B₁` by definition.

```agda
pattern permutahedron p₁ B₁ p₂ B₂ p₃ = B₁ , p₁ , B₂ , p₂ , p₃
```

## The boundary

The 24 vertices represent the orders of four face restrictions `q`, `r`, `s` and `w`. Each edge swaps two neighbors. Group the vertices by the position of `w`. For each of its four positions, the six orders of `q`, `r` and `s` give the vertices of a hexagonal section.

The orders ending in `w` form the initial face `B₀`. Those beginning with `w` form the opposite face `B₃`. Between them lie six lateral hexagons and six squares. Draw a diagonal across each lateral hexagon. Three diagonals join three existing edges to form the first intermediate section `B₁`. The other three do the same for `B₂`.

Aligning corresponding vertices gives three stacked prisms, one for each of `p₁`, `p₂` and `p₃`. Within each section, the diagonal from `c` to `d` splits the hexagon into two squares. Following that diagonal through each prism divides it into two cubes. The three pairs form the $1 \times 2 \times 3$ cube representing $P_4$ in [Astra Kolomatskaia’s construction](https://arxiv.org/pdf/2407.10891v2#page=5).

[![The permutahedron, three stacked hexagonal prisms and six cubes. Each prism splits into two cubes. The blue and gold sections separate the three layers.](/docs/figures/permutahedron.svg)][interactive-diagram]

[Open the interactive permutahedron][interactive-diagram] to follow the two routes around a face, inspect the restriction maps and highlight the intermediate sections.

### Reading the cube

[Kolomatskaia’s formula for $P_4$](https://arxiv.org/pdf/2407.10891v2#page=9) nests paths of lengths 1, 2 and 3, from outermost to innermost. Each point of the top rectangle traces a length-three path down the cube. Together, the first junctions form `B₁` and the second junctions form `B₂`.

Here the nesting order is 3, 2, 1. The outer path runs from `B₀` to `B₃` through `B₁` and `B₂`. Each section is a [hexagon](/Bonak/Truncations/Coherence/Hexagon.lagda.md#two-ways-to-read-the-rectangle), represented by a length-two path of unit paths.

### Reversing four restrictions

Each step down moves `w` one place to the left and preserves the relative order of the other three restrictions. To reverse all four, we also need to reverse `qrs` within a hexagon. We can do this at either end of the stack.

- **Move `w` first.** Follow `qrsw → qrws → qwrs → wqrs` down the three prisms. Then follow either route around `B₃` from `wqrs` to `wsrq`.
- **Reverse `qrs` first.** Follow either route around `B₀` from `qrsw` to `srqw`. Then follow `srqw → srwq → swrq → wsrq` down the three prisms.

Each route around an end hexagon takes three swaps. The filling of that hexagon proves that its two routes agree. Each segment of the Moore path carries the entire filled hexagon, so the proof of agreement varies along with the six vertices. Thus `qrsw` and `wsrq` are the endpoints of the routes along edges, while `B₀` and `B₃` are the endpoints of the Moore path.

### The sides of the prisms

The two squares of each lateral hexagon lie on consecutive prisms. The six lateral hexagons are named after the edges of the sections they meet. For example, the diagonal of `hex-l` becomes the edge `l` of `B₁`. Its two squares lie on the first and second prisms.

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
  (hex-l : Hexagon rfr⁺ rfs⁺ w⁺ sw≡ws rw≡wr rs≡sr rsw≡srw rws≡wrs swr≡wsr)
  (hex-r : Hexagon rfq↑ rfs⁺ w⁺ sw≡ws qw≡wq qs≡sq qsw≡sqw qws≡wqs swq≡wsq)
  (hex-z : Hexagon rfq↑ rfr↑ w⁺ rw≡wr qw≡wq qr≡rq qrw≡rqw qwr≡wqr rwq≡wrq)
  (hex-k : Hexagon rfq rfr w rws≡wrs qws≡wqs qrs≡rqs (Kqr ws) (Kqw rs) (Krw qs))
  (hex-u : Hexagon rfq rfs w swr≡wsr qwr≡wqr qsr≡sqr (Kqs wr) (Kqw sr) (Ksw qr))
  (hex-v : Hexagon rfr rfs w swq≡wsq rwq≡wrq rsq≡srq (Krs wq) (Krw sq) (Ksw rq))
  where
```

The three boundary paths of `Permutahedron` each sweep out the six sides of a prism. The middle prism takes one square from each of the six lateral hexagons. Each outer prism takes three squares from lateral hexagons and three from naturality.

```agda
  private
    segment₁ segment₂ segment₃ : I → Set ℓx
    segment₁ i = Hexagon rfq rfr rfs
      (hex-l .squares .fst i) (hex-r .squares .fst i) (hex-z .squares .fst i)
      (Kqr (sw≡ws i)) (Kqs (rw≡wr i)) (Krs (qw≡wq i))
    segment₂ i = Hexagon rfq rfr rfs
      (hex-l .squares .snd i) (hex-r .squares .snd i) (hex-z .squares .snd i)
      (hex-k .squares .fst i) (hex-u .squares .fst i) (hex-v .squares .fst i)
    segment₃ i = Hexagon (λ z → Kqw z i) (λ z → Krw z i) (λ z → Ksw z i)
      rs≡sr qs≡sq qr≡rq
      (hex-k .squares .snd i) (hex-u .squares .snd i) (hex-v .squares .snd i)
```

The first argument of `Permutahedron` fills the initial boundary in `X`. The second is a hexagon in `Y`. Mapping its diagonal and both squares by `w` gives the final hexagon `B₃` in `X`.

```agda
  Permutahedron : segment₁ i0
    → Hexagon rfq↑ rfr↑ rfs↑ rs≡sr qs≡sq qr≡rq qrs≡rqs qsr≡sqr rsq≡srq
    → Set ℓx
  Permutahedron B₀ (hexagon s₁ m s₂) =
    MoorePathP ((λ i → segment₁ i) ▹ (λ i → segment₂ i) ▹ last (λ i → segment₃ i)) B₀ B₃
    where
    B₃ : segment₃ i1
    B₃ = hexagon (λ i → cong w (s₁ i)) (cong w m) (λ i → cong w (s₂ i))
```

## Transporting the painting hexagon

The painting coherence `σp` lies over `B₀`. The frame permutahedron runs from `B₀` to `B₃`, the image of `B` under `w`. Transporting `σp` along `p₁`, `p₂` and `p₃` gives the layer coherence over `B`.

The families `over₁`, `over₂` and `over₃` use `HexagonP` in the same order as the base segments. Each instance of `cohLayerP-filler` lifts one lateral hexagon. For example, the two squares of `lift-l` lie over the squares of `hex-l` and share the lift of its diagonal.

```agda
  module LayerCoherence {ℓp : Level} {P : X → Set ℓp} {S : Y → Set ℓp} {T̃ : Z → Set ℓp}
    (B : Hexagon rfq↑ rfr↑ rfs↑ rs≡sr qs≡sq qr≡rq qrs≡rqs qsr≡sqr rsq≡srq)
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
    where
```

Each of the three maps `at-q`, `at-r`, `at-s` first restricts a painting and then transports it to the final frame. They are the pointwise maps at the end of the last segment. To close the frame permutahedron we use the fact that its final hexagon type is a proposition in a groupoid.

```agda
    at-q : (z : Z) → S (w⁺ z) → P (w (rfq↑ z))
    at-q z c = subst P (Kqw z) (Fq _ c)

    at-r : (z : Z) → S (w⁺ z) → P (w (rfr↑ z))
    at-r z c = subst P (Krw z) (Fr _ c)

    at-s : (z : Z) → S (w⁺ z) → P (w (rfs↑ z))
    at-s z c = subst P (Ksw z) (Fs _ c)

    isGroupoid→Permutahedron : {B₀ : segment₁ i0} → isGroupoid X → Permutahedron B₀ B
    isGroupoid→Permutahedron {B₀} g =
      closeMoorePathP _ B₀
        (isGroupoid→isPropHexagon
          {Q = λ z → w (rfq↑ z)} {R = λ z → w (rfr↑ z)} {S = λ z → w (rfs↑ z)}
          {l = rs≡sr} {r = qs≡sq} {z = qr≡rq} g) _
```

The layer hexagons over `Y` start from the dependent paths `rsw≡srw′`, `qsw≡sqw′` and `qrw≡rqw′`.

```agda
    module _
      {sw′ : T̃ sw} {rw′ : T̃ rw} {qw′ : T̃ qw}
      {rsw≡srw′ : PathP (λ i → S (rsw≡srw i)) (Fr⁺ sw sw′) (Fs⁺ rw rw′)}
      {qsw≡sqw′ : PathP (λ i → S (qsw≡sqw i)) (Fq↑ sw sw′) (Fs⁺ qw qw′)}
      {qrw≡rqw′ : PathP (λ i → S (qrw≡rqw i)) (Fq↑ rw rw′) (Fr↑ qw qw′)}
      where

      private
        lift-l = cohLayerP-filler {P = S} {S = w⁺} {F = Fr⁺} {G = Fs⁺} rsw≡srw′ hex-l
        lift-r = cohLayerP-filler {P = S} {S = w⁺} {F = Fq↑} {G = Fs⁺} qsw≡sqw′ hex-r
        lift-z = cohLayerP-filler {P = S} {S = w⁺} {F = Fq↑} {G = Fr↑} qrw≡rqw′ hex-z

        lift-k = cohLayerP-filler {P = P} {S = w} {F = Fq} {G = Fr}
          (Hqr ws (subst T̃ sw≡ws sw′)) hex-k
        lift-u = cohLayerP-filler {P = P} {S = w} {F = Fq} {G = Fs}
          (Hqs wr (subst T̃ rw≡wr rw′)) hex-u
        lift-v = cohLayerP-filler {P = P} {S = w} {F = Fr} {G = Fs}
          (Hrs wq (subst T̃ qw≡wq qw′)) hex-v

      coh2LayerP : {B₀ : segment₁ i0}
        (σp : HexagonP P Fq Fr Fs B₀ rsw≡srw′ qsw≡sqw′ qrw≡rqw′
                (Hqr sw sw′) (Hqs rw rw′) (Hrs qw qw′))
        (cell : Permutahedron B₀ B)
        → HexagonP (λ y → P (w y)) at-q at-r at-s
            B
            (lift-l .squares .snd i1) (lift-r .squares .snd i1) (lift-z .squares .snd i1)
            (lift-k .squares .snd i1) (lift-u .squares .snd i1) (lift-v .squares .snd i1)
      coh2LayerP σp (permutahedron p₁ B₁ p₂ B₂ p₃) =
        fst (fillMoorePathP
          ((λ i → over₁ i) ▹ (λ i → over₂ i) ▹ last (λ i → over₃ i)) σp)
        where
        over₁ over₂ over₃ : I → Set ℓp
        over₁ i = HexagonP P Fq Fr Fs (p₁ i)
          (lift-l .squares .fst i) (lift-r .squares .fst i) (lift-z .squares .fst i)
          (Hqr _ (subst-filler T̃ sw≡ws sw′ i))
          (Hqs _ (subst-filler T̃ rw≡wr rw′ i))
          (Hrs _ (subst-filler T̃ qw≡wq qw′ i))
        over₂ i = HexagonP P Fq Fr Fs (p₂ i)
          (lift-l .squares .snd i) (lift-r .squares .snd i) (lift-z .squares .snd i)
          (lift-k .squares .fst i) (lift-u .squares .fst i) (lift-v .squares .fst i)
        over₃ i = HexagonP P
          (λ z c → subst-filler P (Kqw z) (Fq _ c) i)
          (λ z c → subst-filler P (Krw z) (Fr _ c) i)
          (λ z c → subst-filler P (Ksw z) (Fs _ c) i)
          (p₃ i)
          (lift-l .squares .snd i1) (lift-r .squares .snd i1) (lift-z .squares .snd i1)
          (lift-k .squares .snd i) (lift-u .squares .snd i) (lift-v .squares .snd i)
```

[interactive-diagram]: https://olympichek.github.io/cubical-bonak/permutahedron.html
