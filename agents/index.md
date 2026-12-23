# Cubical Bonak design and history

Start with **design** for the current construction and the reductions
that must survive a change. Use **history** to see why a choice was made,
what else was tried and which results depend on a particular revision.

| Topic | Current design | History |
|---|---|---|
| Tower indices | [Prefixes and bounds](design/prefixes.md) | [Dimension arguments and casts](history/prefixes.md) |
| Higher coherences | [Moore paths and junctions](design/moore-paths.md) | [Composite squares, empty paths and generic pairing](history/moore-paths.md) |
| Hexagon boundaries | [Maps and lifts](design/hexagon-maps.md) | [Six edges or three maps](history/hexagon-maps.md) |
| Diagrams | [Viewer](design/diagrams.md) and [vertex table](design/permutahedron-indexing.md) | [Presentation choices](history/diagrams.md) |

The [writing guide](design/writing.md) covers comments, literate pages
and change descriptions. The [history index](history/index.md) covers
the first ports, termination experiments, compiler performance and
toolchain changes.

## Checking a change

See [verification](../AGENTS.md#verification) for the full checks.
To check just one tower, use `agda Bonak/Truncations/Examples/νSet.lagda.md` or
`agda Bonak/Truncations/Examples/νGpd.lagda.md`. The [probe index](probes/index.md)
lists the individual reduction checks and the assumptions of older
experiments.

## Adding a note

Use a short lowercase topic name with words separated by hyphens.
When a topic has both a design note and a history, give them the same
filename in their respective directories and link them here.

- In `design/`, describe the invariant, show where the code relies on
  it and link the relevant probes.
- In `history/`, give the date or revision, alternatives tried, results
  and reasons to revisit the choice. Distinguish a failed check from a
  successful prototype with a higher cost. For measurements include
  the compiler version and cache conditions. Add the note to the
  [history index](history/index.md).
