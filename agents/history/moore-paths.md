# From composite squares to Moore paths

The [current representation](../design/moore-paths.md) keeps the diagonal
and both squares as data. The experiments below tested which parts of
that representation preserve computation on variable inputs.

## Where the composite square became expensive to use

[Dependent paths][pathp] let a base path and a lift pair pointwise.
Projection recovers the two inputs by reduction. The
[earlier hexagon][square] compressed two sides by path composition.
That made it convenient to apply a single square filler. It also made
pairing two hexagons depend on a comparison between composing pairs
and pairing composites.

[SigmaComposition](../probes/SigmaComposition.agda) isolates the issue.
Record composition introduces a transport even in the first component.
On an abstract type that transport can remain stuck. The probe gives an
explicit filler for the equality and records the failed `refl` attempt.
The [pasting implementation][pasting] supplied such comparisons for
pairing and evaluation.

The [split construction][split] keeps the paths on either side of the
junction separate. The diagonal is another component to carry, but
pairing now acts on the two squares and the diagonal independently.
[FrameHexagon](../probes/FrameHexagon.agda) checks four projections and
[FunExtHexagon](../probes/FunExtHexagon.agda) checks pointwise assembly.
Those tests concern computation in the split presentation. They establish
no equivalence between the two complete towers.

## Which parts to generalize

The first version had separate operations for lengths two and three.
[Recursion on the segments][chain] lets filling, closing and the
truncation proof share one definition. In particular, closing a path to
a prescribed endpoint uses propositionality only in the last segment.
Each earlier junction and its incoming path still compute by transport
and its filler. [MoorePaths](../probes/MoorePaths.agda) checks this at
lengths one and four.

The [base path][general] can live in any type. For a dependent path in
the tower it lives in a universe of types. This keeps the length inferred
in both uses. The [hexagon interface](../design/hexagon-maps.md) handles the
restriction maps and the special geometry of the boundary.

Two December 2026 experiments help locate that boundary.

- **Length zero.** A separate `empty` alongside `last` worked with
  `MoorePathP empty a b = a ≡ b`. Some calls then needed the shape of the
  segment list explicitly. With
  [uniform list recursion](../probes/EmptyMoorePath.agda) ending in
  `empty`, a single step expanded to
  `Σ[ m ∈ B ] (PathP (λ i → p i) a m × (m ≡ b))`. The extra junction
  breaks the one-step `refl` check. A use for empty paths would also
  need to specify which loops at length zero are allowed.
- **Generic pairing.** A prototype paired arbitrary positive lengths by
  following both dependent paths together. It passed the frame and
  painting projection checks. Specializing it back to a hexagon still
  required the boundary maps and the family over the first path.
  The two direct pairing lemmas keep that information at their use
  sites. A second consumer at another length would be a reason to
  revisit the generic operation.

## What remains open

A separate five-operation prototype assembled two four-operation
end faces and the lateral pieces for the cuts of sizes 1+3, 2+2 and
3+1. Its checks covered the boundary pieces and restriction to a face.
In the 3+1 case a variable Boolean selecting half a hexagon blocked
reduction, so the two cases were written separately. Making the number
of ambient coordinates variable still leaves the coherence order fixed
at five. A construction for arbitrary order and a complete next tower
remain separate questions.

[pathp]: https://github.com/olympichek/cubical-bonak/commit/1f7f774cdbca551fab72f6ff87188255c42d1aed
[square]: https://github.com/olympichek/cubical-bonak/blob/0eb41a4ba48471cf5f537a9679a8047b1852b16a/Bonak/Coherence/Hexagon.lagda.md
[pasting]: https://github.com/olympichek/cubical-bonak/commit/4de5c6d3ae8238dec849f805ede02afd3296a1ea
[split]: https://github.com/olympichek/cubical-bonak/commit/01c16f74af9c0c12ab2691da95a22561be0ac04c
[chain]: https://github.com/olympichek/cubical-bonak/commit/6870a6b722cc7807b410121776a3e0d72cca3ef4
[general]: https://github.com/olympichek/cubical-bonak/commit/7cb945f76dab05c03c8747e23b7de0c6bccd7eb1
