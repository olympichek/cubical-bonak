# Cubical Bonak

Cubical Bonak implements [ν-sets](/Bonak/Truncations/νSet.lagda.md) and [ν-groupoids](/Bonak/Truncations/νGpd.lagda.md) in Cubical Agda. Both constructions take a type of face labels. One label gives augmented semi-simplicial objects and two give semi-cubical objects. See the [set examples](/Bonak/Truncations/Examples/νSet.lagda.md), [groupoid examples](/Bonak/Truncations/Examples/νGpd.lagda.md) and [documentation](https://olympichek.github.io/cubical-bonak/).

The implementation draws on three lines of work.

- Hugo Herbelin and Ramkumar Ramachandra’s [Bonak](https://github.com/artagnon/bonak) supplies the indexed construction and the decomposition of restriction coherences used in the Rocq proofs. See [*A Parametricity-Based Formalization of Semi-Simplicial and Semi-Cubical Sets*](https://arxiv.org/abs/2401.00512) and [*The Very Dependent Recursive Structure of Iterated Parametricity in Indexed Form*](https://arxiv.org/abs/2602.12689).
- Following [Alice Laroche’s Agda port](https://github.com/alicelaroche/bonak-agda), the towers store only filler families and compute the rest of the structure by mutual recursion.
- Astra Kolomatskaia’s [*You Wouldn’t Permutahedron*](https://arxiv.org/abs/2407.10891) and [perm](https://github.com/FrozenWinters/perm) give the geometric description of higher coherences used here. See also [*Displayed Type Theory and Semi-Simplicial Types*](https://arxiv.org/abs/2311.18781) with Michael Shulman.

## The construction

A tower specifies which cells can fill each boundary, one dimension at a time. In dimension $p + k$, a *frame* records the first $p$ layers of the boundary. A *painting* supplies the remaining $k$ layers and a filler for the completed frame.

Each layer contains one painting per face label. Restriction to face zero selects a painting by its label. Restrictions to later faces also transport the result along a path between frames.

### Coherence of restrictions

A path witnesses that two face restrictions commute after adjusting their indices. For three restrictions, the six orders form a [hexagon](/Bonak/Truncations/Coherence/Hexagon.lagda.md). Its filling shows that the two routes between opposite vertices agree.

In the set tower, truncation fills the hexagon. The groupoid tower constructs this filling recursively and uses truncation one level higher to fill the [permutahedron](/Bonak/Truncations/Coherence/Permutahedron.lagda.md) for four restrictions.

We use Kolomatskaia’s cubical decomposition with the [Moore paths](/Bonak/Lib/MoorePath.lagda.md) nested in [reverse order](/Bonak/Truncations/Coherence/Hexagon.lagda.md#two-ways-to-read-the-rectangle). The outer path has two segments for the hexagon and three for the permutahedron. See the [boundary diagram](/Bonak/Truncations/Coherence/Permutahedron.lagda.md#the-boundary) and [interactive viewer](https://olympichek.github.io/cubical-bonak/permutahedron.html).

The table compares the six steps of Bonak’s coherence decomposition. In Cubical Agda, frame and painting coherences pair their components definitionally. The layer steps use the hexagon and permutahedron fillings.

| Coherence | Rocq | Cubical Agda |
|---|---|---|
| coh-frame | [`eq_existT_curried`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/Lib/SigT.v#L20) | definitional pairing |
| coh-painting | [`eq_existT_curried_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/Lib/SigT.v#L35) | definitional pairing |
| coh-layer | [`rew_cohLayer_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDSet/Lemmas.v#L128) | [`cohLayerP`](/Bonak/Truncations/Coherence/Hexagon.lagda.md?plain=1#L212) |
| coh2-frame | [`eq_existT_curried_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L12) | definitional pairing |
| coh2-painting | [`eq_existT_curried_hex_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L45) | definitional pairing |
| coh2-layer | [`rew_coh2Layer_perm4`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L203) | [`coh2LayerP`](/Bonak/Truncations/Coherence/Permutahedron.lagda.md?plain=1#L179) |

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

### Agda features

The construction uses the following Agda options:

- `--cubical` supplies dependent paths (`PathP`), transport and composition. The coherences of layers and paintings are dependent paths or dependent hexagons over frame coherences.
- `--no-require-unique-meta-solutions` lets Agda infer the numbers in a bound such as `Hr ↕ ↑ Hq` from the types of the proofs. The order [`_≤_`](/Bonak/Lib/LeProp.lagda.md) is a recursive function, marked `INJECTIVE_FOR_INFERENCE` for this purpose.
- `--guardedness` checks the coinductive records `νSet→` and `νGpd→` that extend a prefix one filler family at a time.
- `--termination-depth` accounts for bounded increases in the implicit prefix length in recursive calls. The set tower checks at depth 2 and the groupoid tower at depth 3.
