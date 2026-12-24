# Cubical Bonak

Cubical Bonak formalizes **ν-types** in Cubical Agda. A ν-type generalizes augmented semi-simplicial and semi-cubical types by allowing an arbitrary type of face labels. One label gives the semi-simplicial case and two labels give the semi-cubical case.

- [Truncations](/Bonak/Truncations/README.md) constructs ν-sets and ν-groupoids. It also identifies ν-sets with [presheaves](/Bonak/Truncations/Presheaf/README.md) on a category of shapes and ν-groupoids with pseudofunctors into 1-types.
- [Parametricity](/Bonak/Parametricity/README.md) constructs ν-types without imposing any truncation bound on the fillers. Under the Leibniz principle, restricting the fillers to sets or groupoids recovers the corresponding towers. It also compares ν-types and their finite prefixes with strict ones defined in [two-level type theory](/Bonak/Parametricity/TwoLTT/README.md).

Both developments share a [support library](/Bonak/Lib/README.md) of general definitions about paths, truncation levels, equivalences and categories.

## Typechecking and documentation

Install [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0). The project uses Agda’s built-in cubical primitives and requires no external libraries. To check the library and all examples from the repository root, run

```sh
agda Everything.agda
```

With Python 3 and Pandoc on your path, build the highlighted documentation with

```sh
python3 docs/build.py
```

Open `_build/html/index.html` to read it offline.

## AI disclosure

This project is developed with LLM assistance, under direction and review by the author.
