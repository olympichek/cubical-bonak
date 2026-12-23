# Writing about Cubical Bonak

## Comments and literate pages

Explain the invariant or proof dependency a reader needs to understand
the next definition. State it once, close to the code that uses it.
Use the mathematical names already present in the construction and
reserve headings for actual sections.

For example, the important fact about `toPre` is that a numeral length
exposes the prefix constructors even with variable fillers. The
[set tower](../../Bonak/Truncations/νSet.lagda.md) explains this at the definition.
The [prefix history](../history/prefixes.md) is the place to compare
representations that were tried.

Keep public explanations self-contained. Describe how the current code
works and why. Leave comparisons with other implementations and accounts
of earlier attempts to the history or change description. Distinguish
a result established by a checked proof from a consequence argued in
prose. Check technical claims against the implementation or a source,
and cite non-obvious metatheory when it helps the reader.

Use plain English and established terminology. Keep Markdown paragraphs
in literate pages, the README, issues and pull requests unwrapped.
Hard-wrap internal notes in `agents/design/` and `agents/history/`.
See the [documentation guide](../../docs/README.md) for Agda names,
source links and mathematical notation.

## Commits and pull requests

Explain the problem, what changed and why it matters. For a proof change,
lead with the mathematical result and the main proof idea. Include
axiom dependencies, computation rules or tradeoffs when they affect how
the result should be understood. Mention preserved behavior when it is
important or surprising, such as a projection still computing by `refl`
after a change of representation.

Keep the detail proportional to the change. Omit inventories of helpers,
unaffected code and routine CI commands. Credit the authors of work
adapted from another project and link the relevant source. Pin links to
a revision when the claim depends on that revision. Keep local checkout
paths and private notes out of public descriptions.

For performance claims, report the measured task, compiler version,
source revisions, cache state and relevant machine conditions. Explain
what the comparison establishes. The [checking-cost history](../history/checking-cost.md)
gives examples where timing a different phase changed the diagnosis.
