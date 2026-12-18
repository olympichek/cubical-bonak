# History of the Cubical Bonak construction

The reports use the names, branches and tools of their time. Earlier
entries sometimes state hypotheses that later checks overturned.
The [branch guide](branches.md) identifies snapshots for comparison.
For the current implementation see the [design guide](../index.md).

## The first ports and the set tower

1. [Initial port](initial-port.md) records the V1 translation and the
   plan for groupoids. [Record eta](record-eta.md) compares V1, V2
   and V3 and revises the initial performance diagnosis.
2. [Fillers-only design](fillers-only-design.md) follows the V4 proposal
   and review. The [first build](fillers-only-build.md) showed which
   descent machinery could be removed. Its August 15 review corrects
   the count of termination pragmas.
3. [The dimension column](dimension-column.md) follows the rejected
   variants through the successful depth experiment on August 17.
   [The Rocq backport](rocq-backport.md) explains why the corresponding
   guard check failed.
4. [Tower integration](tower-integration.md) combines V4 storage with
   V2 dependent paths. [Prefix lengths](prefixes.md) traces the later
   removal of the dimension equation and addition rewrite rules in
   `ebf7441`.

## Groupoids and higher coherence

- [Groupoid coherence](groupoid-coherence.md) covers the first groupoid
  tower built with dependent paths and the cost of its cube filler.
- [Coherence inference](coherence-inference.md) records the September
  experiments with implicit arguments, interval lambdas and local
  definitions. [Pasting proofs](pasting-kit.md) covers the December
  reorganization of the square and cube construction.
- [Moore paths](moore-paths.md) explains the split representation and
  the experiments with empty paths, generic pairing and five operations.
  [Hexagon maps](hexagon-maps.md) compares the interfaces for the
  same split boundary. Compare `645f870` with `02e4c3c` to isolate the
  three-map change.
- [Diagrams](diagrams.md) records the choices behind the static figures
  and interactive viewer.
- At `226209a` the public examples end at
  `SemiSimplicial4` and `SemiSimplicial5`. The open-term checks live in
  [the probes](../probes/index.md).

## Compiler and build experiments

- [Checking cost](checking-cost.md) connects the investigations.
  [Conversion cost](conversion-cost.md) and
  [interface generation](interface-generation.md) isolate two expenses
  of the same large module. Staging parameters helped typechecking.
  The interface traversal required a separate investigation.
- [Parallel builds](parallel-builds.md) reports a comparison on an older
  dependency graph. [Nightly toolchain](nightly-toolchain.md) records
  Cabal installation attempts and the change to interval fixities.
  See the [project guide](../../README.md) for the supported toolchain.
