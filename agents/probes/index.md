# Probe index

The [design guide](../index.md) explains why these questions matter.
Run the commands below from the repository root with Agda 2.9.0.

Name each probe after the question it tests. Use PascalCase for the
filename and the final module component, as in `BoundTransport.agda`
and `agents.probes.BoundTransport`.

## Current computation checks

```sh
agda -Werror agents/probes/Checks.agda
```

[Checks.agda](Checks.agda) imports the following ten modules. The checks
use `refl` on open terms so a change in definitional equality is visible
even when the public examples still typecheck.

| Probe | What must compute |
|---|---|
| [SetComputation](SetComputation.agda) and [GpdComputation](GpdComputation.agda) | A two-filler prefix, first layer, restriction at zero, full frame over unit fillers at dimension 4 or 5, and recursive equations at variable indices. |
| [Presheaf](Presheaf.agda) | Word substitution, the first coface, the first filler, the zeroth face of a tower and both cases of boundary reconstruction. The two label examples also instantiate the type equality. |
| [GroupoidPresheaf](GroupoidPresheaf.agda) | The pseudofunctor signature for arbitrary labels, the two standard instances, the zeroth face and composition with a leading label. |
| [MoorePaths](MoorePaths.agda) | One segment reduces to `PathP`. Filling four segments computes their junctions. Closing the path preserves the first three segments. |
| [HexagonMaps](HexagonMaps.agda) | The three-map boundary and its lift unfold to the expected mapped paths. Reassembling the two squares and diagonal recovers the hexagon. |
| [FrameHexagon](FrameHexagon.agda) | Projecting a paired frame or painting hexagon recovers both recursive components for variable fillers. |
| [FunExtHexagon](FunExtHexagon.agda) | Assembling a family of lifts by `ΠHexagonP` evaluates the diagonal and each square pointwise. |
| [Parametricity](Parametricity.agda) | `HType` and `isNType` agree at every height, and full frames of a truncated tower have the height of its fillers. A stored coherence choice, the frame pair and restriction at zero compute for a general universe. Both `ParamL` and `UPA` give `decode` as the chosen inverse. The comparison with computed face identities works for an arbitrary universe and type of labels, and its path reduces to univalence applied to the equivalence. |
| [TypeComputation](TypeComputation.agda) | The boundaries in the first four type-valued expressions agree by `refl` with the full frames of the computed tower over the corresponding codes, using the regularised forms at lengths three and four. At length five the fourth triangle has the three expected edges by conversion. |
| [TwoLevel](TwoLevel.agda) | The two-level comparison holds at a variable external length for unrestricted and truncated fillers. The curried prefix of length three is the type of colours, vertices and edges by `refl`, for a variable default choice of identities. If the type of ranks is cofibrant, both kinds of tower are equivalent to the limit of their strict prefixes. |

## Isolated experiments

Run individual Agda files with the same command, substituting their path.
A successful check covers the active clauses. Several files keep rejected
terms in comments, and two explicitly bypass termination for a model.
These experiments stay outside both `Checks.agda` and `Everything.agda`.

- [SigmaComposition](SigmaComposition.agda) compares composition of pairs
  with pairing the composites. The explicit filler checks. The commented
  `refl` records where conversion stopped.
- [EmptyMoorePath](EmptyMoorePath.agda) shows the extra junction in the
  uniform list encoding. Compare `expanded` with `one-segment` in
  [MoorePaths](MoorePaths.agda).
- [FlagCompatibility](FlagCompatibility.agda) checks flag compatibility.
  [BoundTransport](BoundTransport.agda) adds the indexed match that makes
  transport of a `Prop` bound problematic. Its first case is commented
  out. Compare the irrelevant `Set` bound in cases 3 and 4.

### Regularised normal forms

The [ν-set examples](../../Bonak/Truncations/Examples/νSet.lagda.md) use the
[regularise macro](../../Bonak/Truncations/Examples/Regularise.lagda.md) for edges
and triangles. Two further checks run separately.

- [RegulariseControls](RegulariseControls.agda) checks with `refl`
  that the macro removes constant transports and compositions and
  preserves examples with a varying family or varying sides.
- [RegulariseGpd](RegulariseGpd.agda) checks the generated type of
  the first five groupoid fillers in `Set₁`. Computing the original
  normal form can take several minutes. Load the probe in Agda mode
  and use `C-c C-n` on `SemiSimplicial5′` to see the result.

### The V4 dimension experiments

Read these with the [first V4 build](../history/fillers-only-build.md)
and the [dimension experiments](../history/dimension-column.md). Each uses
[AdditionRewriting](AdditionRewriting.agda) for the addition rules of that design.

1. [PrefixTermination](PrefixTermination.agda) compares a recursively defined
   prefix with an indexed inductive family. `FunPre` uses `TERMINATING`
   to retain the rejected cycle alongside the accepted one.
2. [ExplicitDimension](ExplicitDimension.agda) tests a separate decreasing
   argument on a reduced call graph.
3. [OutputDimension](OutputDimension.agda) isolates a conversion
   failure. It uses postulates and `TERMINATING`. The comments identify
   the replacements that expose the failing terms.
4. [TerminationDepth](TerminationDepth.agda) adds calls from the signatures to that
   model. Its depth setting belongs to the model. The current towers
   use their own settings.

The [Rocq backport report](../history/rocq-backport.md) explains the
separate guard check and links to the original experiment.
