# Permutahedron indexing

The [Agda boundary](/Bonak/Truncations/Coherence/Permutahedron.lagda.md#the-boundary)
and the [viewer](/docs/permutahedron.js) use the same vertex labels.
Each column follows one vertex of the
[hexagon](/Bonak/Truncations/Coherence/Hexagon.lagda.md) through the four sections.

| Section | a | b | c | d | e | f |
|---|---|---|---|---|---|---|
| B₀ | qrsw | rqsw | qsrw | rsqw | sqrw | srqw |
| B₁ | qrws | rqws | qswr | rswq | sqwr | srwq |
| B₂ | qwrs | rwqs | qwsr | rwsq | swqr | swrq |
| B₃ | wqrs | wrqs | wqsr | wrsq | wsqr | wsrq |

The words use composition order, with the rightmost restriction applied
first. They omit shifts of face indices. Each step moves `w` one place
to the left, preserving the relative order of `q`, `r` and `s`.

Two-letter words name points of `Z`. The path `sw≡ws` interchanges the
two restrictions in `sw`. Three-letter words describe points of `Y`.
The path `rsw≡srw` interchanges the first two restrictions with `w` fixed
on the right. Mapping it by `rfq` gives the edge `l` of `B₀`.
On maps from `Z` to `Y`, `⁺` marks an unchanged index and `↑` marks
an index raised by one.

The viewer traverses each section in cyclic order `a b d f e c`.
The corresponding edges are `k r v z u l`, with the last three oriented
against the traversal. The Agda arguments and the inspector use
`l r z` followed by `k u v`. The first triple gives the diagonals in
`B₁` and the second gives those in `B₂`. For example, the edge `l` of
`B₁` is `cong rfq (hex-l .diagonal)`, from `qrws` to `qswr`.
