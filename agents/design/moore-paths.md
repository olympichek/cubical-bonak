# Dependent Moore paths and their junctions

A [Moore path](../../Bonak/Lib/MoorePath.lagda.md) is a positive number
of composable paths. When the path runs between types, `MoorePathP`
records a dependent path over each segment. Each junction is shared
by the two segments that meet there.

## What must reduce

For one segment, `MoorePathP (last p) a b` reduces to
`PathP (λ i → p i) a b`. Each earlier segment contributes a junction
and an incoming path. Filling computes the junction by transport.
Closing a path at a prescribed endpoint uses propositionality of the
final type only in the last segment. The earlier junctions remain the
ones computed by filling. [MoorePaths](../probes/MoorePaths.agda)
checks the one- and four-segment cases.

## How the tower uses the segments

- [Three restrictions](../../Bonak/Truncations/Coherence/Hexagon.lagda.md) give
  `hexagon s₁ m s₂`. The shared edge `m` is the diagonal. The pattern
  puts it between the squares even though the dependent pair stores
  it first.
- [Four restrictions](../../Bonak/Truncations/Coherence/Permutahedron.lagda.md)
  give `permutahedron p₁ B₁ p₂ B₂ p₃`. Each segment carries a filled
  hexagon. The junctions are themselves filled hexagons. For instance,
  `p₁ i1` and `p₂ i0` both reduce to `B₁`.

In a set, a path type is a proposition, so the final edge of a
hexagon can be prescribed. In a groupoid, a path type is a set.
The truncation bound for `MoorePathP` then makes the type of hexagons
with a fixed boundary a proposition, so the final hexagon of a
permutahedron can be prescribed.

See [the three-map interface](hexagon-maps.md) for pairing and evaluation
and [the experiments](../history/moore-paths.md) for alternatives to
the positive-length representation.
