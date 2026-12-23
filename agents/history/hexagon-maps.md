# Comparing six edges with three maps

All the alternatives below used [two squares](../design/moore-paths.md).
The question was where to apply the restriction maps.

## The comparison that mattered

With the [six-edge interface][edges] a caller wrote

```agda
Hexagon k (cong Q l) (cong R r) u v (cong S z)
```

With the [three-map interface][maps] the same boundary reads

```agda
Hexagon Q R S l r z k u v
```

The second spelling also groups the three mapped paths in each prism
segment. The [middle segment](../design/hexagon-maps.md) illustrates
the effect on both the boundary and its lift.

## Alternatives tried in December 2026

- **Six edges.** Arbitrary edges in one type make a short interface for
  generic geometry. The restriction maps then appear inside repeated
  `cong` and `congP` applications. This remains a useful presentation
  for a client that starts with six unrelated edges.
- **Six edges plus mapped helpers.** Both towers checked with this version.
  The helpers gave the same compact call sites while preserving the
  generic lemmas. Every prism segment and its lift used the mapped
  form. Keeping both interfaces meant explaining where to switch
  between them. We also considered packaging the six edges in a
  boundary record. Its projections would name the inputs, but they
  would still leave the repeated choice of maps to the caller.
- **Three independent source types.** This also checked and admitted
  unrelated maps. The dependent version needed three source families
  and their levels. At generic sites, supplying identity lifts alone
  left implicit base maps unsolved. Explicit identities or six-edge
  aliases solved that particular inference problem.
- **Three maps with a common source.** The restriction maps in each
  segment already share a domain. Generalizing the pairing and
  function lemmas over those maps removed the need to reduce the
  whole API to identity maps. The cost is longer signatures and some
  explicit map and family arguments in [the groupoid tower][tower].

## Why two pairing lemmas?

The [single-lemma version][pairing] expressed both pairings over a
hexagon of types. It projected the six paths of pairs to recover the
two sets of arguments. That worked for both recursive clauses. With
maps in the boundary, the two clauses produce different kinds of
results. The frame clause builds a hexagon in a total space with three
paired maps. The painting clause builds a lift over the original
hexagon. Naming the first construction `ΣHexagon` also lets the second
one, `ΣHexagonP`, refer to it in the type of its second argument.

## How to evaluate a proposed simplification

The three second-coherence signatures in `νGpd` contain three explicit
calls to `cong` and six to `congP` at `645f870`. At `02e4c3c` they
contain none. Across the Agda blocks of `Hexagon`, `Permutahedron` and
`νGpd`, the respective counts went from 38 and 17 to 6 and 0, while
nonblank code lines grew from 500 to 541. These are source counts,
excluding comment lines. They measure where the work is written.
The prototypes changed several parameters at once, so their individual
build times cannot isolate the effect of this choice.

[edges]: https://github.com/olympichek/cubical-bonak/commit/645f8705484fcc2d42ce10d298d6e3922bd0dd31
[maps]: https://github.com/olympichek/cubical-bonak/commit/02e4c3c3f570c81215ba30f2b5b28988b02f8ecc
[pairing]: https://github.com/olympichek/cubical-bonak/commit/7278fd0421760ba8f72dfe828b8b2f1bc5197af6
[tower]: ../../Bonak/Truncations/νGpd.lagda.md
