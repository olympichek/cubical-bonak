# Reading and maintaining the coherence diagrams

Keep self-contained SVGs next to the exposition and a
[separate viewer](../../docs/permutahedron.html) for inspection. The
[three-face](../../Bonak/Truncations/Coherence/Hexagon.lagda.md) and
[four-face](../../Bonak/Truncations/Coherence/Permutahedron.lagda.md) modules still
explain the construction when viewed as Markdown.

## What must survive a change of view

The [vertex table](permutahedron-indexing.md) fixes the identity
of each element. For example, the diagonal of `hex-l` runs from
`a₁ = qrws` to `c₁ = qswr`. It is also the edge `l₁` of the first
intermediate section. In the prism view the two squares share that edge.
The maps, endpoints and Agda expression are unchanged.

Following a single vertex down the prisms takes `qrsw` to `wqrs`.
Reversing all four letters takes it to `wsrq`.
The [worked example](../../Bonak/Truncations/Coherence/Permutahedron.lagda.md#reversing-four-restrictions)
follows both orders of reversal.

Green and violet trace the two routes. With sections enabled, the shared
diagonal takes the blue or gold of its section. The
[static overview][svg] reserves color for those sections. The inspector
shows expressions as text and links named declarations in the overview.

## When changing the viewer

The [renderer](../../docs/permutahedron.js) uses the permutation
coordinates of the [earlier Bonak viewer][original]. Check a lateral
face in both views, with and without sections and diagonals. The dashed
edge should join the same two vertices in both diagrams. The end
hexagons remain hexagons. Keep `·` for path composition and `=` for a
vertex and its permutation.

Build the site and follow the preview in both directions. The
[link filter](../../docs/source-links.lua) rewrites the published viewer
URL to a local page. The [builder](../../docs/build.py) resolves Agda
anchors from highlighted declarations because adding prose moves their
character offsets. See the [build guide](../../docs/README.md) for the
source link conventions.

[History of the diagram choices](../history/diagrams.md)

[svg]: ../../docs/figures/permutahedron.svg
[original]: https://github.com/olympichek/bonak-higher-cohs/tree/53a891d7f9532789501d19534990f5d0ba4b0763/permutahedron
