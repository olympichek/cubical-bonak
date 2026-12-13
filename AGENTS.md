# Agent guide

Orientation and working conventions for AI agents (and anyone else)
contributing to this repository. The construction itself and the
toolchain are described in `README.md`; this file covers layout,
branches, build discipline, and writing preferences.

## Layout

- `Bonak/` — the library, in literate Agda (`.lagda.md`), including
  the arity-parametric towers `νSet` and `νGpd`.
- `Bonak/Lib/` — `Prelude` collects the cubical primitives and the
  h-level lemmas, `LeProp` defines the recursive order and equality
  on ℕ, and `NatRew` registers the rewrite rules for addition.
- `Bonak/Coherence/` — both towers use `Pasting` for general cubical
  operations and `Hexagon` for three-face coherence. `νGpd` also uses
  `Pairing` for Σ-types, `Application` for Π-types and `Permutahedron`
  for four-face coherence.
- `examples/` — the computation checks. `Examples` checks
  `frame4-shape` for νSet and `ExamplesGpd` checks `frame5-shape` for
  νGpd. Both use `refl` to check the first layer, restriction to face
  zero and the full frame over terminal fillers for arbitrary arity.
- `Everything.agda` — imports both examples, and through them every
  module of the library. It is the entry point of the typecheck and
  of the documentation build.
- `docs/` — the documentation build: `build.py` runs Agda and Pandoc
  and writes the site to `_build/html`. `docs/README.md` describes the
  conventions of the literate pages.
- `agents/probes/` — feasibility probes: small self-contained files
  that isolate one design question each (flag coexistence, `≤`
  transport, the V4 termination and dimension-column experiments).
  Add new probes here rather than experimenting inside `Bonak/`.
- `agents/notes/` — working notes and status reports.
  `PORTING-NOTES.md` is the running record and resume kit — read it
  before touching `Bonak/`, and record durable findings there.
  `V4-REPORT.md` narrates the fillers-only design, `CONV-COST.md` the
  pasting kit's conversion profile, `DEADCODE-COST.md` the Agda
  interface-pass overhead, `PARALLEL-BUILD.md` the `--parallel`/`-j`
  measurement, `NIGHTLY-TOOLCHAIN.md` the cabal mechanisms that
  cannot drive the nightly compiler build (why there is no
  `cabal.project`).

## Branches and worktrees

- Each worktree's directory name must match its checked-out branch. Keep `main/` on `main` and each experiment's worktree on its matching branch.
- Do not switch an established worktree to another branch to start a task: use or create the matching worktree with `git worktree add`, specifying the intended base explicitly when creating a branch.
- Before editing, check `git branch --show-current` and `git worktree list`. Report and resolve any mismatch before development, preserving uncommitted and ignored working files; do not use a mismatched checkout's `HEAD` as the implicit base for new work.

Alternative designs are kept on branches, usually checked out as
sibling worktrees (`git worktree list` shows them):

- `main` — the canonical tower: fillers-only storage (V4), the
  dimension-column termination argument, PathP-shaped coherences, the
  νGpd storey.
- `globular` — V1, direct mirror of the Rocq construction: Deps*
  records, Extension data types, Id-shaped coherences.
- `fillers-only` — the V4 build line `main` is based on: same storage
  and dimension discipline, Id-shaped coherences.
- `pathp` — V2, PathP-native on V1's storage (no PathOver kit, no glue
  lemmas); design note `DESIGN-V2.md` in its root.
- `rew` — V3, groupoid-rew on V1's storage: coherences stated
  pointwise on transported inhabitants; design note `DESIGN-V3.md`.
- `conv-cost` — the kit-cost experiment line off `main`; findings are
  adopted on `main`, the branch keeps the probes and raw numbers
  (`CONV-EXP-NOTES.md`).
- `unindexed-prefix` — the prefix loses its index and the file loses
  `--rewriting`.
- `display-internalization` — further experiment line off `main`.

Work intended for `main` should not be developed on the experiment
branches; port findings back via `agents/notes/PORTING-NOTES.md`.

## Building and babysitting

- Gates: `agda Everything.agda` checks the library and both examples,
  and `python3 docs/build.py` also renders the documentation, as CI
  does. `agda examples/Examples.lagda.md` (νSet) and
  `agda examples/ExamplesGpd.lagda.md` (νGpd) check one tower. Use
  Agda 2.9.0 as documented in the README.
- Heavy files legitimately spend minutes inside a single definition
  (`mkCohPainting` and the νGpd kit are conversion-bound), with no
  output in between. Do not conclude a check is wedged from silence;
  time it and compare against the numbers in `agents/notes/`.
- Interfaces are cached per Agda version under `_build/<version>/`.
  A rerun that finishes instantly is replaying interfaces; for timing
  claims, state whether the measurement is cold or hot and which Agda
  checked it.
- `UnsupportedIndexedMatch` warnings from the Extension inductives are
  expected and benign here (all scrutinees are literal constructors).
- Some proof terms are consumed definitionally downstream (see the
  load-bearing design decisions in PORTING-NOTES): do not reshape such
  proofs, reorder their clauses, or change how they are abstracted,
  even when a shorter proof checks.

## Code style

- Code lines may run to ~90 columns; comments inside code blocks
  stay wrapped at ~72. The prose of a literate page is not
  hard-wrapped.
  Keep the final arguments of an application on the same line as the
  rest of the call rather than dangling on a short continuation line;
  when an expression must break, break before a subexpression (an
  opening parenthesis starts its own line, as with `(compPathP` in
  νGpd's coh-layer), never after one.
- Iterated successors are written with the postfix pattern synonyms
  `_+1` … `_+4` from Bonak.Lib.Prelude: `(n +3)`, `(p + k +2)`. They must
  stay pattern synonyms — a defined function in their place hides the
  constructors from the termination checker's call matrices and the
  mutual blocks stop checking.
- Bounds are combined with the operators `_↕_`, `↑_` and `↓_` of
  Bonak.Lib.LeProp, as in `Hr ↕ ↑ Hq`. Agda infers their implicit
  numbers from the types of the proofs because `_≤_` carries the
  pragma `INJECTIVE_FOR_INFERENCE`. A module that uses the operators
  must set `--no-require-unique-meta-solutions`; without it the
  numbers stay unsolved.

## Writing preferences

For code comments, PR descriptions, and durable documentation:

- Check every technical claim against the code or a cited source.
  Cite non-obvious metatheoretic claims when a reference is useful.
  Support measurable claims, especially performance claims, with
  concrete evidence and enough context to interpret the comparison.
- Explain genuine insights — invariants, rationale, proof
  dependencies, design constraints. Do not restate what names, types,
  or the surrounding implementation already say.
- State an idea once, at the narrowest scope that serves every
  relevant reader; remove nearby restatements.
- Use heading markup only for a genuine section.
- Declarative documentation, especially code comments, describes the
  code as it exists and uses terminology consistent with the
  mathematical abstraction and surrounding development. Keep it
  self-contained: explain the current invariants and design directly,
  without requiring familiarity with earlier versions, other
  repositories, or anticipated refactors.
  Comparisons with another implementation do not belong in code
  comments because that implementation can evolve independently and
  make the comparison stale.
- Temporal documentation, including commit messages and pull request
  descriptions, records how and why the code changed. When work is
  ported from or inspired by another project, name that project, cite
  the relevant source, and credit its authors. Write from the positive
  perspective of what the change introduces; mention behavior that
  remains unchanged only when its preservation is important or
  particularly non-obvious.
- Plain English or established terminology; no unusual metaphors or
  ambiguous shorthand; avoid rhetorical "not X, but Y" contrasts
  unless the distinction is itself technical.
- Avoid excessive qualifications when a supported high-level claim is
  accurate enough. Distinguish mechanized results from mathematical
  consequences when necessary, without foregrounding irrelevant
  caveats.
- Do not reference files under `agents/` from code comments or
  `README.md`; they are working artifacts, not reader-facing support
  for the code or project overview.
- PR descriptions: focus on what the change introduces, match length
  to scope, and omit unaffected behavior and routine compilation or
  test commands that CI verifies. Explain the problem or context, the
  change, and its impact. Include axiom dependencies, computation
  behavior, and performance tradeoffs when they affect how the result
  should be understood. Focus on the high-level result and central
  proof architecture rather than inventories of supporting symbols.
  Discuss future work only when it adds useful context, and state its
  modality accurately. Pin remote links to a commit when a claim
  depends on an exact revision. Do not reference local checkouts or
  machine-specific paths.
- Anything going to GitHub and viewed from it — PR descriptions,
  issue descriptions, `README.md` and other Markdown GitHub renders —
  is not hard-wrapped; GitHub handles the wrapping. Local notes
  (everything under `agents/notes/`) are hard-wrapped.
