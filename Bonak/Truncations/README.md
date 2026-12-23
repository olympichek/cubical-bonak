# Truncations in Cubical Bonak

Cubical Bonak implements [ν-sets](/Bonak/Truncations/νSet.lagda.md) and [ν-groupoids](/Bonak/Truncations/νGpd.lagda.md) in Cubical Agda. Both constructions take a type of face labels. One label gives augmented semi-simplicial objects and two give semi-cubical objects. See the [set examples](/Bonak/Truncations/Examples/νSet.lagda.md), [groupoid examples](/Bonak/Truncations/Examples/νGpd.lagda.md) and [documentation](https://olympichek.github.io/cubical-bonak/).

The [parametricity development](/Bonak/Parametricity/README.md) compares these towers with the general construction at truncation heights zero and one. The set and groupoid constructions below require no parametricity assumption.

The [comparison with presheaves](/Bonak/Truncations/Presheaf/README.md) identifies ν-sets with presheaves on a category of shapes and ν-groupoids with pseudofunctors into 1-types.

The implementation draws on three lines of work.

- Hugo Herbelin and Ramkumar Ramachandra’s [Bonak](https://github.com/artagnon/bonak) supplies the indexed construction and the decomposition of restriction coherences used in the Rocq proofs. See [*A Parametricity-Based Formalization of Semi-Simplicial and Semi-Cubical Sets*](https://arxiv.org/abs/2401.00512) and [*The Very Dependent Recursive Structure of Iterated Parametricity in Indexed Form*](https://arxiv.org/abs/2602.12689).
- Following [Alice Laroche’s Agda port](https://github.com/alicelaroche/bonak-agda), the set and groupoid towers store only filler families and compute the rest of the structure by mutual recursion. Alice is also the author of the first proof of the equivalence between indexed ν-sets and presheaves.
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
| coh-layer | [`rew_cohLayer_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDSet/Lemmas.v#L128) | [`cohLayerP`](/Bonak/Truncations/Coherence/Hexagon.lagda.md?plain=1#L234) |
| coh2-frame | [`eq_existT_curried_hex`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L12) | definitional pairing |
| coh2-painting | [`eq_existT_curried_hex_dep`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L45) | definitional pairing |
| coh2-layer | [`rew_coh2Layer_perm4`](https://github.com/artagnon/bonak/blob/dacf471a53454e365cc3f2be6dfb13060d20a14a/theories/%CE%BDGpd/Lemmas.v#L203) | [`coh2LayerP`](/Bonak/Truncations/Coherence/Permutahedron.lagda.md?plain=1#L179) |

## Equivalence with presheaves

For a set of face labels, the towers are equivalent to functors on a category of shapes. The [ν-semi-shape category](/Bonak/Truncations/Presheaf/Shape.lagda.md) has natural numbers as objects, and an arrow is a word of labels and kept positions. [`presheaf≃νSets`](/Bonak/Truncations/Presheaf/νSet.lagda.md) identifies presheaves of sets on this category with ν-sets. [`νGpds≃Pseudofunctor`](/Bonak/Truncations/Presheaf/νGpd.lagda.md) identifies ν-groupoids with pseudofunctors from its opposite, regarded as a locally discrete bicategory, to the [bicategory of 1-types](/Bonak/Lib/Bicategory.lagda.md#the-bicategory-of-1-types). The [presheaf guide](/Bonak/Truncations/Presheaf/README.md) shows the structure of the development.

The proof passes through a [*presentation*](/Bonak/Truncations/Presheaf/Set/Presentation.lagda.md): a set of cells in each dimension, a face map for each position and label, and the exchange law for two faces. A presheaf restricts to a presentation along the words that insert one label. Every word is a composite of such insertions, so the presentation determines the presheaf.

A ν-set also gives a presentation. Its cells are the paintings over the empty frame, its faces are their restrictions, and the exchange law is the coherence of two restrictions. The converse is proved one dimension at a time. A painting consists of a shell, formed by its remaining layers, and a filler. The [matching equivalence](/Bonak/Truncations/Presheaf/Set/Matching.lagda.md) identifies the shells over a partial frame with compatible tuples of faces. Stating this compatibility for the next dimension needs only the [last two levels](/Bonak/Truncations/Presheaf/Set/Window.lagda.md#a-two-level-window) of cells and the face maps between them.

A family of sets over a set is equivalent to a set with a map to that base. Hence a [filler family](/Bonak/Truncations/Presheaf/Set/Window.lagda.md#classifying-a-new-filler-family) over the frames of the next dimension is equivalent to a set of cells with a boundary map into the compatible tuples. The fibers of this equivalence are contractible, so a presentation determines each filler family, and guarded corecursion [assembles the tower](/Bonak/Truncations/Presheaf/Set/Tower.lagda.md). When the presentation comes from a tower, each original filler is one of the admissible choices, which gives the round trip.

For groupoids, a [presentation](/Bonak/Truncations/Presheaf/Gpd/Presentation.lagda.md) also keeps a path for each exchange of two faces and a hexagon comparing the two ways to exchange three faces. Both enter the [matching object](/Bonak/Truncations/Presheaf/Gpd/Boundary.lagda.md). [Interpreting words](/Bonak/Truncations/Presheaf/Gpd/Roundtrip.lagda.md) extends a presentation to a diagram of 1-types with a comparison path for each identity and each composite, and [reversing these paths](/Bonak/Truncations/Presheaf/Gpd/Pseudofunctors.lagda.md) gives the unit and the compositor of a pseudofunctor.

## Agda features

- `--cubical` supplies dependent paths (`PathP`), transport and composition. The coherences of layers and paintings are dependent paths or dependent hexagons over frame coherences.
- `--no-require-unique-meta-solutions` lets Agda infer the numbers in a bound such as `Hr ↕ ↑ Hq` from the types of the proofs. The order [`_≤_`](/Bonak/Lib/LeProp.lagda.md) is a recursive function, marked `INJECTIVE_FOR_INFERENCE` for this purpose.
- `--guardedness` checks the coinductive records `νSet→` and `νGpd→` that extend a prefix one filler family at a time.
- `--termination-depth` accounts for bounded increases in the implicit prefix length in recursive calls. The set tower checks at depth 2 and the groupoid tower at depth 3.
- `--lossy-unification` lets Agda compare two applications of the same function by comparing their arguments first, and unfold the function only if that fails. [`Presheaf/Gpd/Window`](/Bonak/Truncations/Presheaf/Gpd/Window.lagda.md) and [`Presheaf/Gpd/Tower`](/Bonak/Truncations/Presheaf/Gpd/Tower.lagda.md) set it. Without it, the equivalence `classify` and the types of `laws` and `bridge₃`, which compare windows at a variable dimension, take most of the checking time of the presheaf comparison. The flag can make Agda choose a different solution for an implicit argument, so the other files leave it off.
