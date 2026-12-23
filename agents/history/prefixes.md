# Prefix lengths, casts and bounds

The [current design](../design/prefixes.md) separates the length of the
prefix from the two indices that divide a frame into layers. This note
traces the reasons for that separation.

## Three different jobs for an index

**Storing the prefix.** The first port stored records of operations and
compatibility proofs. The [fillers-only design][v4] computes frames,
paintings and restrictions from the fillers. This removes the need to
project each operation separately when descending to a shorter prefix.
The price is a larger mutual definition whose termination must be checked
as a whole.

**Splitting the frame.** Tying the prefix type to `p + k` makes the
painting step compare `p + suc k` with `suc p + k`. Built-in addition
recurses on the first argument. With variable `p` the first expression
gets stuck. The [addition rules](../probes/AdditionRewriting.agda) made the
two expressions convertible. The later dimension argument also carried
an irrelevant equation `EqN`. Both supported a working tower.

**Showing descent.** Simply erasing the length loses information that
the termination checker can use. The [reduced cycle][cycle] isolates the
difference between computing a prefix type by recursion and matching an
indexed constructor. The [depth experiment][depth] also explains why an
initial rejection with a shallow depth did not settle the question.
Some calls in signatures increase an index by a bounded amount.

The [independent-length change][length] separated the last two jobs.
It kept `D` fixed when changing the split and used an indexed datatype
to expose the smaller prefix by matching on `D ∷ E`.

The towers now compute `Pre` by recursion on the independent length
and store each extension in a `Snoc` record. The public construction
determines which combinations of indices are used. The
[set tower](../../Bonak/Truncations/νSet.lagda.md) uses termination depth 2 and the
[groupoid tower](../../Bonak/Truncations/νGpd.lagda.md) uses 3. Neither tower imports
the rewrite rules.

Passing one extended prefix limits the argument relationships Agda
tracks when completing the termination graph of the groupoid tower.

Both towers define the painting coherence before the layer coherence.
The signatures are already in scope, so checking the painting clauses
does not require traversing the layer body during the occurs check.
This matters most for `coh2-painting` and `coh2-layer` in the groupoid
tower.

## Finite prefixes

The [finite prefix experiment][finite] used nested dependent pairs and
built the internal prefix through projections. With a known length,
`toPre` could expose the constructors before it knew the fillers.
Matching on an unknown record in the earlier representation could block
this reduction. The original conversion used a cast along the dimension
equation. The independent-length version supplies a terminal family
at other indices instead.

## Why do bounds live in Set?

The [flag experiment](../probes/FlagCompatibility.agda) permits cubical paths,
`Prop` and guardedness together. The [indexed match](../probes/BoundTransport.agda)
is the more precise test. In the first case Agda must transport a
`Prop` argument while generating clauses for an indexed family.

A December 2026 trial with `Prop` bounds succeeded on an earlier tower
whose prefix was computed by recursion. The independent-length change
then introduced indexed matches, which the recursive `Snoc` version
avoids. [LeProp](../../Bonak/Lib/LeProp.lagda.md) uses a recursive
`Set`-valued bound and marks proof arguments irrelevant. This gives
conversion at irrelevant argument positions.

See also the [dimension experiments](dimension-column.md) and the
[original storage proposal](fillers-only-design.md).

[cycle]: ../probes/PrefixTermination.agda
[depth]: ../probes/TerminationDepth.agda
[v4]: https://github.com/olympichek/cubical-bonak/commit/e751123400fffffdd4134ce49533e32161d66930
[finite]: https://github.com/olympichek/cubical-bonak/commit/ba23975adcfae86548c7c4deaa47f5406c814ad2
[length]: https://github.com/olympichek/cubical-bonak/commit/ebf7441747bc2237b9e47a9736e370e27000bac5
