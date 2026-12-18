# Branches used in the experiments

These are historical snapshots. Use `git show <revision>:<path>` to
inspect a file without changing the current checkout. Branch tips can
move, and a local experiment may be absent from another clone.

## Tower representations

| Branch | Revision | What to compare |
|---|---|---|
| `globular` | `0d3dd18` | V1 stored operations and proofs in records. See the [initial port](initial-port.md). |
| `pathp` | `0f4032e` | V2 kept V1 storage and expressed coherence using dependent paths. See `DESIGN-V2.md` at this revision. |
| `rew` | `00b42aa` | V3 compared transported inhabitants pointwise. See `DESIGN-V3.md` and the [record eta measurements](record-eta.md). |
| `fillers-only` | `08cd3ce` | V4 computed operations from fillers and used an explicit dimension. See the [dimension experiments](dimension-column.md). |
| `main` | `0eb41a4` | The [combined tower](tower-integration.md) used V4 storage and dependent paths. This revision still represented a hexagon by a square with composite sides. |
| `split-hexagon` | `226209a` | The [split construction](moore-paths.md) used two squares and a diagonal. The [prefix length](prefixes.md) was inferred independently of the frame indices. |

## Other experiments

- `conv-cost` at `e9f5c38` contains the groupoid construction used as
  the starting point for the [conversion measurements](conversion-cost.md).
  See [interface generation](interface-generation.md) for the separate
  cost of writing interfaces.
- `unindexed-prefix` at `25e0a91` removed the length index from the set
  tower. See `NOREWRITE-REPORT.md` there. The later
  [prefix design](../design/prefixes.md) retains a constructor index.
- `display-internalization` at `12e4672` explores how to express the
  statement of higher coherence internally. Start with
  `probes/CohStep.agda` at that revision.

The [history index](index.md) groups the reports by question.
