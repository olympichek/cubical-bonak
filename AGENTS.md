# Cubical Bonak

[README.md](README.md) introduces the construction and toolchain. The
library and examples are literate Cubical Agda under `Bonak/`.

## Before editing

- Check `git branch --show-current` and `git worktree list`. Each worktree
  directory must match its branch. Report and resolve mismatches first,
  preserving uncommitted and ignored files.
- Keep established worktrees on their branches. Use the matching worktree
  or create one with `git worktree add` and an explicit base. Never use a
  mismatched checkout’s `HEAD` as the implicit base. Keep work for `main`
  separate from [experiments](agents/history/branches.md).
- Commit only with explicit user authorization.

## Agda changes

- Before editing `Bonak/`, read the relevant [design note](agents/index.md).
  General operations live in `Bonak/Lib/`. The ν-type
  construction and its comparisons live in `Bonak/Parametricity/`,
  with the two-level comparison in `TwoLTT/`.
  The set and groupoid towers live in `Bonak/Truncations/`, with their
  coherence proofs in `Coherence/`, examples in `Examples/` and
  comparisons with presheaves and pseudofunctors in `Presheaf/`.
- Preserve definitional reductions used downstream. Keep `_+1` through
  `_+4` as postfix patterns so termination checking sees the constructors.
  For implicit bounds such as `Hr ↕ ↑ Hq`, use the operators from
  `Bonak.Lib.LeProp` with `--no-require-unique-meta-solutions`.
- Name an equivalence or an equality of types by its two sides, as in
  `PreAt≃Stage` and `νhTypes₀≡νSets`. Add `-β` for its computation rule
  and `-forget` for its compatibility with truncating a prefix. Name an
  `Iso` with the suffix `Iso`. Theorems that assume `Leibniz` belong to a
  module `Compare`.
- Aim for 90 columns in code and 72 in comments. Break applications
  before a subexpression and keep the last arguments together.
- Put experimental checks in [agents/probes/](agents/probes/index.md).

## Verification

Run the relevant checks from the repository root with Agda 2.9.0.
Use the local build supervisor when configured.

| Change | Check |
|---|---|
| Library or examples | `agda -Werror Everything.agda` checks both towers and examples. |
| Proofs or computation rules | Also run `agda -Werror agents/probes/Checks.agda` for reductions on variable inputs. |
| Literate pages, links or viewer | `python3 docs/build.py` typechecks the library and renders `_build/html/`. Check the affected pages and links. |

The groupoid tower can be quiet for minutes. Check progress before
assuming a stall. For timing comparisons record the compiler version,
revision and whether Agda reused interfaces from `_build/`.

## Documentation

Use the [writing guide](agents/design/writing.md) for comments, prose
and change descriptions. Follow [docs/README.md](docs/README.md) for
source links and previews. Keep the public README and code comments
independent of `agents/`. File design and experiment notes according to
[the note guide](agents/index.md#adding-a-note).
