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

Open `_build/html/index.html` to read it offline. [Documentation guide](docs/README.md)

The [set example](examples/Examples.lagda.md) checks [`νSet`](Bonak/νSet.lagda.md), and the [groupoid example](examples/ExamplesGpd.lagda.md) checks [`νGpd`](Bonak/νGpd.lagda.md). Each example uses `refl` to check the first layer, restriction to face zero and the shape of the full frame over terminal fillers. The frame checks reach level 4 for sets and level 5 for groupoids. All these reductions hold for arbitrary arity.

## The construction

A tower stores only its filler families. The prefix `Pre n` contains the first `n` families. The two indices `p` and `k` satisfy `n = p + k`. Extending a frame by one layer increases `p` and decreases `k`, so the prefix stays the same. A painting supplies the remaining layers and the final filler.

A layer contains one painting for each label. Restriction to face zero at label `t` selects the corresponding painting by function application. Restrictions to later faces must also transport the result along a path between frames.

### Coherence of restrictions

A frame coherence pairs the preceding frame coherence with a layer coherence. A painting coherence pairs a layer coherence with the remaining painting coherence. Paths in a Σ-type pair definitionally. For squares, the two composite sides also require a comparison between composing pairs and pairing composites.

The layer coherence uses a hexagon expressing the commutation of three face restrictions. In `νSet`, set truncation fills that hexagon. In `νGpd`, the recursive proof `coh2-frame` supplies it. The next coherence uses a permutahedron, which groupoid truncation fills via `isGroupoid→Cube`.

For each label `t`, `coh2LayerP` transports a painting hexagon across this permutahedron. On the two composite sides, `ΠappCompose` relates composition after evaluation to evaluation after composition. The lemma `ΠappSquare` uses these comparisons to assemble the layer 2-coherence while keeping the frame hexagon fixed.

The six recursive steps correspond to the following proofs in Rocq and Agda.

| coherence | Rocq | this port |
|---|---|---|
| coh-frame | [`eq_existT_curried`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/Lib/SigT.v#L20) | definitional pairing |
| coh-painting | [`eq_existT_curried_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/Lib/SigT.v#L35) | definitional pairing |
| coh-layer | [`rew_cohLayer_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDSet/Lemmas.v#L128) | [`cohLayerP`](Bonak/Coherence/Hexagon.lagda.md?plain=1#L101) |
| coh2-frame | [`eq_existT_curried_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L12) | [`Σ≡hex.hex`](Bonak/Coherence/Pairing.lagda.md?plain=1#L132) |
| coh2-painting | [`eq_existT_curried_hex_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L45) | [`Σ≡hex.Dep.hexP`](Bonak/Coherence/Pairing.lagda.md?plain=1#L166) |
| coh2-layer | [`rew_coh2Layer_perm4`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L203) | [`coh2LayerP`](Bonak/Coherence/Permutahedron.lagda.md?plain=1#L292) and [`ΠappSquare`](Bonak/Coherence/Application.lagda.md?plain=1#L33) |

### Agda features

- `--cubical` supplies dependent paths (`PathP`), transport and composition. The coherences of layers and paintings are dependent paths or squares over frame coherences.
- `--rewriting` lets [`NatRew`](Bonak/Lib/NatRew.lagda.md) register the proofs of `p + zero ≡ p` and `p + suc k ≡ suc (p + k)` as rewrite rules. These rules let the same prefix typecheck at different splits of its length.
- `--no-require-unique-meta-solutions` lets Agda infer the numbers in a bound such as `Hr ↕ ↑ Hq` from the types of the proofs. The order [`_≤_`](Bonak/Lib/LeProp.lagda.md) is a recursive function, marked `INJECTIVE_FOR_INFERENCE` for this purpose.
- `--guardedness` checks the coinductive records `νSet→` and `νGpd→` that extend a prefix one filler family at a time.
- `--termination-depth` accounts for bounded increases in the dimension argument of recursive calls. The set tower checks at depth 2 and the groupoid tower at depth 3.
