# Where to look when a coherence proof checks slowly

A slow check of `coh2-layer` has had several different causes. These
examples come from the earlier square and cube construction. The
measurements in the linked reports belong to those revisions.

## Which terms does Agda have to reduce?

In the August groupoid construction, composing directly in the tower
exposed nested dependent sums and products to cubical composition.
Reduction expanded their components before the proof was complete.
Moving the pasting to a lemma over abstract families kept the fillers
neutral until the final application. See the [groupoid account][log].

The tradeoff was a module with a long telescope. Even a small private
definition in its scope acquired the parameters of the entire section.
Flattening an individual pasting did little for this cost. The
[staged telescope][stage] introduced parameters only once a definition
needed them. The [conversion report][typing] compares the alternatives.

## Which compiler phase is slow?

The same refactoring left the cost of writing interfaces largely intact.
The [interface investigation][interface] tried memoizing nodes and
interning terms. A high cache hit rate still left the cost of visiting
the argument lists. The useful distinction was between terms visited
during reachability analysis and terms actually written to the file.
The experiment that skipped discarded judgement types of solved metas
compared the resulting interfaces byte for byte.

When investigating a fresh slowdown, record the compiler version,
project revision and cache state. Time the affected module with imports
cached and the complete project with cold project interfaces separately.
A profile dominated by termination, boundary checking or serialization
calls for different experiments. The old [parallel build][parallel]
also illustrates why to check the dependency graph before adding workers.

## Where should a helper live?

Two experiments gave different answers because they changed different
parts of the mutual block.

- In September 2026, moving interval variables into lambdas and then
  [inlining the successor helper][inline] let the groupoid block check
  at depth 3. A separate trial added a named `coh3-frame` inside the
  tower, specializing the whole four-face boundary. The example
  reductions survived, but that version needed depth 4 in the trial
  and took longer to check. It was reverted. The
  [inference measurements](coherence-inference.md) cover the adopted
  cleanup.
- In December, [specializing a filler over abstract frames][abstract]
  kept the large boundary inference outside the recursive tower.
  The effect was visible in the caller `coh2-painting`, where the
  elaborated `coh2-layer` term recurred. The commit reports both term
  size and checking time.

The useful experiment is to hold the proof obligation fixed and vary
where its boundary is inferred. Check the downstream caller too. For
the split construction, [the current probes](../probes/index.md)
also check the projection and evaluation rules that a change in proof
shape could invalidate.

[log]: groupoid-coherence.md
[typing]: conversion-cost.md
[interface]: interface-generation.md
[parallel]: parallel-builds.md
[stage]: https://github.com/olympichek/cubical-bonak/commit/ae82c52cd96f231be80583baf18cecfbb7f49d38
[inline]: https://github.com/olympichek/cubical-bonak/commit/807a0dbcd8ea3b0720ca886bf67c5116b1cf791d
[abstract]: https://github.com/olympichek/cubical-bonak/commit/097cefacf56eac70c4be6cdd4af6afc0162d53c5
