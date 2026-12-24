# Documentation

The [project README](/README.md) is the site homepage. It links to the guides for [Truncations](/Bonak/Truncations/README.md) and its comparison with [presheaves](/Bonak/Truncations/Presheaf/README.md), for [Parametricity](/Bonak/Parametricity/README.md) and its comparison with [two-level type theory](/Bonak/Parametricity/TwoLTT/README.md), and for the [support library](/Bonak/Lib/README.md). The build starts from the [`Everything` module](/Everything.agda), whose imports reach all examples and every module of the library. Agda checks the code blocks and links identifiers to their definitions. Pandoc renders each module’s prose and checked code on one page. The site also includes an alphabetical module index and pages for Agda’s built-in modules.

## Literate Agda pages

Each `.lagda.md` file follows a construction through its definitions and proofs. Agda reads the fenced `agda` blocks in order. A module can span several blocks because the code keeps its indentation across the intervening prose.

Start links to repository files at the repository root, as in `/Bonak/Truncations/Coherence/Hexagon.lagda.md` and `/docs/figures/hexagon.svg`. GitHub resolves these paths on the current branch. The build converts them to links relative to the rendered page so the site also works under a URL prefix and offline.

Write Agda identifiers in backticks. The site links each name to the declaration that the checked code on the same page identifies. A qualified use such as `Layer.coh2LayerP` also supplies a target for the short name `coh2LayerP`. A link to a line of a source file, such as ``[`cohLayerP`](/Bonak/Truncations/Coherence/Hexagon.lagda.md?plain=1#L234)``, becomes a link to the declaration on that line, and must be updated when the line moves. Mathematical notation uses LaTeX between single dollar signs, which Pandoc renders as MathML.

## Interactive diagram

The [four-face coherence page](/Bonak/Truncations/Coherence/Permutahedron.lagda.md#the-boundary) uses the permutation coordinates of the [Bonak higher coherences viewer](https://github.com/olympichek/bonak-higher-cohs/tree/53a891d7f9532789501d19534990f5d0ba4b0763/permutahedron). The site icon adapts [that viewer’s favicon](https://github.com/olympichek/bonak-higher-cohs/blob/53a891d7f9532789501d19534990f5d0ba4b0763/permutahedron/favicon.svg) to the documentation palette. The [interactive permutahedron](https://olympichek.github.io/cubical-bonak/permutahedron.html) has a dedicated page. Its links to Agda declarations are generated from the highlighted source at build time. The static diagram in the module links to the local viewer in the built site and to GitHub Pages on GitHub.

## Local preview

From the repository root, the first command builds the site in `_build/html`. The second serves it at `http://localhost:8000/`.

```sh
python3 docs/build.py
python3 -m http.server --bind 127.0.0.1 --directory _build/html 8000
```

To use an alternate Agda library registry, pass `--library-file PATH` to the build script.

## GitHub Pages

GitHub Actions checks the library and builds the site on pushes and pull requests. Successful builds on `main` publish the documentation to [GitHub Pages](https://olympichek.github.io/cubical-bonak/).
