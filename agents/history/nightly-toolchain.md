# Agda nightly builds and interval syntax

For the supported Agda version see the [project guide](../../README.md).

## Installing a nightly build (2026-08-28)

Verified 2026-08-28 with cabal 3.16.1.0 and 3.18.1.0, GHC 9.12.2.
The [working sequence][8e39ebc] was to unpack the `nightly` source
archive outside the repository and run `cabal install` from the
unpacked directory. The repository deliberately carries no `cabal.project`;
each mechanism for driving the compiler build from the repository
root fails:

- `packages: https://github.com/agda/agda/archive/refs/tags/nightly.tar.gz`
  in a `cabal.project`: cabal rejects tarballs whose top-level
  directory differs from the package id (error Cabal-7125), and
  GitHub names archive directories after the ref (`agda-nightly/`,
  or `agda-<sha>/` for a pinned commit), never `Agda-2.9.0/`. Both
  `cabal install` and in-place `cabal build` fail, on 3.16 and 3.18
  alike; the dependencies build first, so the failure surfaces late.
- `source-repository-package` with `type: git, tag: nightly`: cabal
  unconditionally syncs the checkout's submodules, and the nightly
  tag can pin a `std-lib` commit that a rebase of agda-stdlib's
  `experimental` branch has discarded, making the fetch fail with
  `upload-pack: not our ref`. This was the live state on the
  verification date and can recur at any nightly.
- Unpacking the archive inside the repository and listing it as an
  `optional-packages` entry: cabal is satisfied, but
  `agda --build-library` sweeps every Agda file under the library
  root (`include: .`), including the compiler's own test and
  benchmark files, and fails on them. Dot-directories are swept too,
  so hiding the unpacked tree does not help.

Two shell-level traps in the install command itself: `~` is not
expanded in `--installdir=~/...` (neither by bash mid-word nor by
cabal — it creates a literal `./~` directory), so the installation command used
`$HOME`; and `cabal install exe:agda` also installs `agda-mode` and
`agda-tests` symlinks, which is cabal's package-level behavior.

## Interval operator fixities (2026-09-25)

Agda removed the fixity declarations for its named cubical primitives in
[commit 9f2e184](https://github.com/agda/agda/commit/9f2e1843e6ca266a694e3681a8d64c1975249ae4).
Renaming those primitives without explicit fixities leaves both `∨`
and `~` at precedence 20, so `i ∨ ~ j` no longer parses. Prelude now
assigns `infixr 20` to `∧` and `∨`, and `infix 30` to `~`, in the
renaming clause. These are the fixities the older compiler supplied.

`make install` successfully installed nightly source revision
`9c1bd18a31ae1f5168055735424aa2881e7747ca`. With that compiler, an isolated
probe reproduces the original parse error. After the fix, `make clean`
followed by `make build` checks both example roots and their dependencies
in 64.38 s, with a peak RSS of 7,703,152 KiB, under a 16 GiB cap.
Project interfaces were cold. See the [Prelude fix][5a1803e].

[8e39ebc]: https://github.com/olympichek/cubical-bonak/commit/8e39ebc85b9ba3849a7eaabd4006f21237c67793
[5a1803e]: https://github.com/olympichek/cubical-bonak/commit/5a1803e6020707569617d23852917e26889cf0c7
