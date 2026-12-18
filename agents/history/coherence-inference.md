# Argument inference in the two towers

These September 2026 comparisons use the square and cube construction.
The [toolchain note](nightly-toolchain.md) records the interval syntax
change for that compiler. See also [checking cost](checking-cost.md).

## Mechanical νGpd cleanup on main (2026-09-25)

The successor type/helper are inlined with lambda-bound interval
arguments. The other coherence clauses use interval lambdas too.
The native composition proofs are retained. Of 178 named implicit
applications, 137 are removed; the retained hints include the painting
families and restriction functions, and `B`/`M` for the dependent Sigma
assembly. Unused aliases, eta-expansions, and two single-use arity
wrappers are removed. The remaining local aliases use `let` bindings.

All twelve core signatures are unchanged, and termination checks at
depth 3. Both example gates pass; explicit `frame5` normalization is
byte-identical to baseline. The source is 660 lines, down from 896.

With imported interfaces cached, νGpd checks in 7.80, 7.70, 7.90 s
(mean 7.80 s), versus 270.71 s before. Cold project builds of the
library and both example gates take 315.87 → 52.74 s. All runs are
sequential and memory-capped at 16 GiB; experimental probes are excluded.

These measurements use the unmodified installed Agda nightly 2.9.0.
The extra local-alias cleanup lowered the intermediate check from
22.31 s to 7.81 s. Broader family omission either leaves unsolved metas
or exceeds the bounded trial, so those inference hints are retained.

See the [successor clause changes][807a0db].

## Coherence argument inference (2026-09-25)

The cube assembly infers 46 previously explicit parameters. The Sigma
assembly infers its boundary paths while keeping both decomposition
components explicit: frame and layer squares for `Σ≡hex.hex`, layer
and painting squares for `Σ≡hex.Dep.hexᵈ`. The dependent assembly
infers its base square. On record-hcomp, the frame coherence pairs its
components directly. `∙Πapp` infers its two base paths. `BG` and the
existing family hints remain explicit. Local value bindings in
`coh2-layer` decrease from 80 to 36, with two expanded transports
replaced by the existing layer restrictions.

All twelve tower signatures are unchanged. Termination at depth 3,
both example gates, and byte-identical `frame5` normalization pass.
With unmodified nightly Agda 2.9.0, marginal νGpd means are
7.91 → 7.35 s (three samples each). Cold project builds,
including the library and both example gates but excluding probes,
take 59.73 → 58.78 s (one sample each). Baseline samples are retained
from the preceding comparison. External dependencies remain cached;
all runs are sequential under a 16 GiB cap.

See the [boundary inference changes][e3ebe39].

## GpdLemmas argument and abbreviation cleanup (2026-09-25)

Redundant boundary arguments in the pasting kit are inferred. Seven
private assembly aliases are removed; existing transported-value aliases
are reused in the filler types. The four lateral signatures, staged
telescope, and explicit decomposition components are retained. Named
implicit applications decrease from 381 to 165; the file shrinks from
1251 to 1138 lines.

With nightly source 9c1bd18, the kit takes 53.95 → 49.59 s with imports
cached (two alternating samples), νGpd takes 7.80 → 8.00 s, and the
library plus both examples takes 61.90 → 60.60 s with cold project
interfaces. The full-build figure averages two samples per variant; the
νGpd figure has one. Checks run sequentially with a 16 GiB cap; probes
are excluded. Both gates and identical frame5 normalization pass.

Dropping the lateral signatures timed out at 180 s on main's nightly.
Broader family inference either raises a metavariable-scope error or
exceeds 90 s, so those hints remain. See the
[changes to the pasting lemmas][d42b4cf].

## Direct νSet coherence cleanup (2026-09-26)

The successor coherences use interval lambdas. The `coh-layer` clause
has six local bindings and nine named implicit arguments: four
family/map hints and five frame paths. The closing `isSet→Square`
application infers all four boundaries, including their congruences and
compositions. Relative to the published source, named implicit
applications decrease from 20 to 9 and local bindings from eight to
six. No component wrapper is introduced. The nine core signatures are
unchanged, and νSet checks at termination depth 2.

Both gates and byte-identical frame4/frame5 normalization pass. With
nightly Agda 2.9.0 source 9c1bd18, imports-cached νSet
checks average 0.33 → 0.30 s (three runs per variant), comparing the
preceding explicit-square draft with the five-path form. Cold library
and both example builds take 75.49 → 61.55 s (single samples; the
whole-project difference is too noisy to attribute to this small edit).
Checks run sequentially under a 16 GiB cap, excluding probes.

The named terminal frame coherence experiment was rolled back in both
towers because the concrete four-face νGpd statement increased checking
cost. See the [retained set tower changes][79ed001].

[807a0db]: https://github.com/olympichek/cubical-bonak/commit/807a0dbcd8ea3b0720ca886bf67c5116b1cf791d
[e3ebe39]: https://github.com/olympichek/cubical-bonak/commit/e3ebe39d1e8115a64e8ce2d10a76702152223e1e
[d42b4cf]: https://github.com/olympichek/cubical-bonak/commit/d42b4cf13454bf2de0ee5a3e51b667015d5d8ec0
[79ed001]: https://github.com/olympichek/cubical-bonak/commit/79ed001004d6a4e0b57484f33057bfa02b2782f1
