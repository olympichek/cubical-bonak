# Cubical Bonak

Cubical Bonak constructs indexed semi-simplicial and semi-cubical sets and groupoids in Cubical Agda. The arity specifies the labels available at each face index. A single label gives the augmented semi-simplicial construction, and two labels give the semi-cubical construction. [Documentation](https://olympichek.github.io/cubical-bonak/)

This port of [Bonak](https://github.com/artagnon/bonak) investigates how the coherences of the indexed construction relate to Astra Kolomatskaia’s permutahedral analysis of semi-simplicial types. It builds on three lines of work.

- The original Bonak, implemented in Rocq by Hugo Herbelin and Ramkumar Ramachandra, and its papers [*A Parametricity-Based Formalization of Semi-Simplicial and Semi-Cubical Sets*](https://arxiv.org/abs/2401.00512) and [*The Very Dependent Recursive Structure of Iterated Parametricity in Indexed Form*](https://arxiv.org/abs/2602.12689).
- [Alice Laroche's Agda port](https://github.com/alicelaroche/bonak-agda) of the construction.
- Astra Kolomatskaia's work on displayed type theory and on the permutahedral coherences of semi-simplicial types, including [*Displayed Type Theory and Semi-Simplicial Types*](https://arxiv.org/abs/2311.18781) (with Michael Shulman), [*You Wouldn't Permutahedron*](https://arxiv.org/abs/2407.10891), and her [perm](https://github.com/FrozenWinters/perm) repository.

## Typechecking and documentation

Install [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0). The project uses Agda’s built-in cubical primitives and requires no external libraries. To check the library and both examples from the repository root, run

```sh
agda Everything.agda
```

With Python 3 and Pandoc on your path, build the highlighted documentation with

```sh
python3 docs/build.py
```

Open `_build/html/index.html` to read it offline. [Documentation guide](/docs/README.md)

The [set example](/examples/Examples.lagda.md) checks [`νSet`](/Bonak/νSet.lagda.md), and the [groupoid example](/examples/ExamplesGpd.lagda.md) checks [`νGpd`](/Bonak/νGpd.lagda.md). Each example uses `refl` to check the first layer, restriction to face zero and the shape of the full frame over terminal fillers. The frame checks reach level 4 for sets and level 5 for groupoids. Each example also checks the recursive equations for frames, layers, paintings and frame coherence at variable indices. All these reductions hold for arbitrary arity.

## The construction

A tower stores only its filler families. The prefix `PreAt n` contains the first `n` families, each defined on the full frames of its own dimension. The conversion `toPre` extends each family by the terminal family at other dimensions to obtain an internal prefix of type `Pre n`.

A frame of dimension $p + k$ contains its first `p` layers, and a painting supplies the remaining `k` layers and the final filler. The recursive operations take `p` and `k` explicitly. Agda infers the length `n` from the prefix. Moving a layer from the painting to the frame changes both indices while keeping the same prefix. The tower uses `frame n 0` for the full frame over a prefix of length `n`.

A layer contains one painting for each label. Restriction to face zero at label `t` selects the corresponding painting by function application. Restrictions to later faces must also transport the result along a path between frames.

### Coherence of restrictions

A frame coherence pairs the preceding frame coherence with a layer coherence. A painting coherence pairs a layer coherence with the remaining painting coherence. Paths in a Σ-type pair definitionally.

We use [dependent Moore paths](/Bonak/Lib/MoorePath.lagda.md) to represent the integer lengths in [Kolomatskaia’s construction](https://arxiv.org/pdf/2407.10891v2#page=6). For types `A` and `B`, a Moore path `ps : MoorePath n A B` consists of `n` composable paths of types. The type `MoorePathP ps a b` records a dependent path on each segment and the points where they meet. Agda infers the length from `ps`. This representation covers positive lengths and leaves concatenation and its laws outside the construction.

The layer coherence uses a [hexagon](/Bonak/Coherence/Hexagon.lagda.md) expressing the commutation of three face restrictions. A hexagon is a dependent Moore path of length two between edges. The intermediate edge belongs to both squares. A dependent hexagon uses the same two segments in the family of lifts. The middle edges and both squares pair definitionally. The types `Hexagon` and `HexagonP` take three maps, three paths on which the maps act and three paths connecting their images.

In `νSet`, set truncation fills the hexagon. In `νGpd`, the recursive proof `coh2-frame` supplies it. The endpoint of the lifted path is the layer coherence `cohLayerP`. The whole path `cohLayerP-filler` supplies the painting 2-coherence when the last face index is zero.

Four restrictions give a [permutahedron](/Bonak/Coherence/Permutahedron.lagda.md). The type `Permutahedron` is a dependent Moore path of length three between hexagons. The restriction maps and the six lateral hexagons determine its three segments. Groupoid truncation makes the final hexagon type a proposition, so `isGroupoid→Permutahedron` can close the path at the prescribed end. At each label, `coh2LayerP` transports a painting hexagon along the three segments of this path. `ΠHexagonP` assembles the resulting hexagons into the layer 2-coherence.

The [boundary diagram](/Bonak/Coherence/Permutahedron.lagda.md#the-boundary) shows how the two intermediate hexagons divide the permutahedron into three prisms. In the [interactive permutahedron](https://olympichek.github.io/cubical-bonak/permutahedron.html), select `hex-l` and switch between the permutahedron and the hexagonal prism to see its diagonal in both views.

The six recursive steps correspond to the following proofs in Rocq and Agda.

| coherence | Rocq | this port |
|---|---|---|
| coh-frame | [`eq_existT_curried`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/Lib/SigT.v#L20) | definitional pairing |
| coh-painting | [`eq_existT_curried_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/Lib/SigT.v#L35) | definitional pairing |
| coh-layer | [`rew_cohLayer_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDSet/Lemmas.v#L128) | [`cohLayerP`](/Bonak/Coherence/Hexagon.lagda.md?plain=1#L207) |
| coh2-frame | [`eq_existT_curried_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L12) | definitional pairing |
| coh2-painting | [`eq_existT_curried_hex_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L45) | definitional pairing |
| coh2-layer | [`rew_coh2Layer_perm4`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L203) | [`coh2LayerP`](/Bonak/Coherence/Permutahedron.lagda.md?plain=1#L172) |

### Agda features

- `--cubical` supplies dependent paths (`PathP`), transport and composition. The coherences of layers and paintings are dependent paths or dependent hexagons over frame coherences.
- `--no-require-unique-meta-solutions` lets Agda infer the numbers in a bound such as `Hr ↕ ↑ Hq` from the types of the proofs. The order [`_≤_`](/Bonak/Lib/LeProp.lagda.md) is a recursive function, marked `INJECTIVE_FOR_INFERENCE` for this purpose.
- `--guardedness` checks the coinductive records `νSet→` and `νGpd→` that extend a prefix one filler family at a time.
- `--termination-depth` accounts for bounded increases in the implicit prefix length in recursive calls. The set tower checks at depth 2 and the groupoid tower at depth 3.
