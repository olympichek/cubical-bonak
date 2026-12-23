# The support library of Cubical Bonak

The modules in this directory provide the general type theory used by the constructions. They build on Agda’s built-in cubical primitives and require no external library. The list below groups them in layers. Each module imports only modules of its own layer or of an earlier one.

## Prelude and paths

- [Prelude](/Bonak/Lib/Prelude.lagda.md) re-exports the cubical primitives and defines the basic data types, transport, composition and dependent paths.
- [Path](/Bonak/Lib/Path.lagda.md) proves the groupoid laws of path composition and relates squares to the composites of their edges.

## Truncation and equivalences

- [Truncation](/Bonak/Lib/Truncation.lagda.md) defines propositions, sets and groupoids, with their closure under dependent sums and products.
- [Equiv](/Bonak/Lib/Equiv.lagda.md) turns an isomorphism into an equivalence and an equivalence into a path of types by univalence.
- [Sigma](/Bonak/Lib/Sigma.lagda.md) builds equivalences of dependent sums from equivalences of the bases or of the fibers.
- [Identity](/Bonak/Lib/Identity.lagda.md) relates inductive identities, whose transport computes on reflexivity, to cubical paths.

## Order and prefixes

- [LeProp](/Bonak/Lib/LeProp.lagda.md) defines the order on natural numbers by recursion, so that bounds on successors reduce.
- [Prefix](/Bonak/Lib/Prefix.lagda.md) defines the record that extends a prefix by one filler and the extension of a family given at one index.
- [MoorePath](/Bonak/Lib/MoorePath.lagda.md) defines dependent paths made of several composable segments.

## Sequences and relations

- [Limits](/Bonak/Lib/Limits.lagda.md) defines limits of inverse sequences and the isomorphism induced by a map of sequences.
- [Coinduction](/Bonak/Lib/Coinduction.lagda.md) defines dependent streams and compares the runs of coinductive systems.
- [Relations](/Bonak/Lib/Relations.lagda.md) studies relations that present equivalences and the uniqueness of their witnesses at rigid sections.

## Categories

- [Category](/Bonak/Lib/Category.lagda.md) defines categories, functors and presheaves of sets.
- [Bicategory](/Bonak/Lib/Bicategory.lagda.md) defines bicategories, pseudofunctors and the bicategory of 1-types.
