# Presheaves in Cubical Bonak

This directory compares the indexed towers of the [set and groupoid constructions](/Bonak/Truncations/README.md) with functors on a category of shapes. For a set of labels `A`, a ν-set is a presheaf of sets and a ν-groupoid is a pseudofunctor into 1-types. Both results use univalence only to turn an equivalence into a path of types.

## Sets

For any set of labels `A` with sethood proof `s`, [`presheaf≡νSets`](/Bonak/Truncations/Presheaf/νSet.lagda.md) proves the type equality `Presheaf (νSemiShape A s) lzero ≡ νSets`. Here [`Presheaf`](/Bonak/Lib/Category.lagda.md) is the type of functors from the opposite category to sets.

The [ν-semi-shape category](/Bonak/Truncations/Presheaf/Shape.lagda.md) has natural numbers as objects. Arrows are words of labels and kept positions. The [face presentation](/Bonak/Truncations/Presheaf/Set/Presentation.lagda.md) records the action on single insertions and the exchange law. The [matching equivalence](/Bonak/Truncations/Presheaf/Set/Matching.lagda.md) identifies shells over any partial frame with compatible tuples of faces, one layer at a time.

The [two-level window](/Bonak/Truncations/Presheaf/Set/Window.lagda.md#a-two-level-window) retains the cell sets and face maps needed to check the next exchange law. A [filler family](/Bonak/Truncations/Presheaf/Set/Window.lagda.md#classifying-a-new-filler-family) is equivalent to a set of cells equipped with a boundary map into this window’s matching object. The [tower construction](/Bonak/Truncations/Presheaf/Set/Tower.lagda.md) uses the contractible fibers of this equivalence to reconstruct a ν-set.

## Groupoids

For groupoids the same category gives [`νGpds≃Pseudofunctor`](/Bonak/Truncations/Presheaf/νGpd.lagda.md). The domain is the locally discrete bicategory of the opposite ν-semi-shape category. The codomain is the [bicategory of 1-types](/Bonak/Lib/Bicategory.lagda.md#the-bicategory-of-1-types), whose 1-cells are functions and whose 2-cells are pointwise paths between functions.

The [groupoid presentation](/Bonak/Truncations/Presheaf/Gpd/Presentation.lagda.md) retains the exchange paths and a hexagon comparing the two orders of exchanging three faces. These paths are part of the [matching object](/Bonak/Truncations/Presheaf/Gpd/Boundary.lagda.md) that classifies the next filler family. [Interpreting words](/Bonak/Truncations/Presheaf/Gpd/Roundtrip.lagda.md) extends a presentation to a diagram of 1-types with a comparison path for each identity and each composite, and [reversing these paths](/Bonak/Truncations/Presheaf/Gpd/Pseudofunctors.lagda.md) gives the unit and compositor of a pseudofunctor.
