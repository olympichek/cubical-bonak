# Parametricity in Cubical Bonak

This directory extends the [ν-set and ν-groupoid towers](/Bonak/Truncations/README.md) to types without a truncation bound. The construction is defined over a [universe](/Bonak/Parametricity/Universe.lagda.md) of small types, closed under unit, dependent sums, dependent products and paths and containing all sets. The universe of all small types gives unrestricted fillers, and the universe of types of height `h` gives truncated ones. The definition requires no parametricity assumption. The comparison theorems assume the Leibniz principle.

## ν-types as coinductive towers

[ν-types](/Bonak/Parametricity/νType.lagda.md#the-coinductive-tower) follow the construction of ν-sets and ν-groupoids. All three use Bonak’s decomposition of boundaries into frames, layers and paintings. A *frame* records the layers already supplied. A *painting* supplies the remaining layers and a filler for the completed boundary.

The original towers store only filler families and use truncation to compute the required coherences. The general ν-type tower defines its operations by the same mutual recursion and stores the face identities explicitly. At each step, `this` gives the filler family over complete frames, `coh` supplies the face identities needed to compute restrictions, and `next` continues the tower over the extended prefix.

The type `T` of face labels determines the shapes. One label (`⊤`) gives augmented semi-simplicial types and two labels (`Bool`) give semi-cubical types. The labels are taken from the same universe as the fillers. The instance `νTypes T` takes any small type `T` and imposes no truncation bound. The instance `νhTypes h T` takes fillers of truncation height `h`, where height zero means sets and height one means groupoids. It requires `T` to have height `h` as well, so the labels form a set at height zero. In both instances the tower extends through all dimensions.

Frames, layers and paintings are built from unit, dependent sums and dependent products of the universe, so all [boundaries belong to it](/Bonak/Parametricity/νType.lagda.md#definitions) by construction. Closure under paths and the presence of all sets are used in the comparison proofs.

## Role of parametricity

A path from `x` to `y` in `A` transports elements of `P x` to `P y` for every small family `P` over `A`. The [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md) states that the canonical map from paths to such polymorphic transport operations is an equivalence.

Under this assumption, after any finite prefix the type of choices for the next [stream of face identities](/Bonak/Parametricity/ContractibleCoherence.lagda.md#the-comparison-theorem) is contractible. The proof constructs a canonical choice and a path from it to every other choice. This allows the comparison proofs to replace stored coherences with computed ones.

## Comparison theorems

The following equalities are obtained from equivalences by univalence.

The [finite prefix comparisons](/Bonak/Parametricity/Examples/νType.lagda.md#equalities-of-finite-prefixes) identify `νTypes.PreAt ⊤ n` with the explicit expressions `SemiSimplicial1′` through `SemiSimplicial5′` for $n = 1, \ldots, 5$. These prefixes add colours, vertices, edges, triangles and tetrahedra in turn. The first four expressions come from the [ν-set examples](/Bonak/Truncations/Examples/νSet.lagda.md#finite-prefixes) and the fifth from the [ν-groupoid example](/Bonak/Truncations/Examples/νGpd.lagda.md?plain=1#L49), with untruncated types as fillers.

For a type of face labels `T`, [matching the successive filler families](/Bonak/Parametricity/Truncations.lagda.md#matching-observations) gives the comparisons at heights zero and one.

- [`νhTypes 0 T ≡ νSets T`](/Bonak/Parametricity/Truncations.lagda.md?plain=1#L516) — For a set `T`, set-valued fillers recover the [ν-set tower](/Bonak/Truncations/νSet.lagda.md).
- [`νhTypes 1 T ≡ νGpds T`](/Bonak/Parametricity/Truncations.lagda.md?plain=1#L519) — For a groupoid `T`, groupoid-valued fillers recover the [ν-groupoid tower](/Bonak/Truncations/νGpd.lagda.md).

## Comparison in two-level type theory

In two-level type theory, the faces of a prefix can commute strictly, so prefixes can be defined by their filler families alone. The [two-level comparison](/Bonak/Parametricity/TwoLTT/README.md) proves that such prefixes are equivalent to those of the ν-type tower under the Leibniz principle. With one face label, it also identifies them with the usual curried form of augmented semi-simplicial types. If the type of external natural numbers is cofibrant, the whole tower is equivalent to the limit of the strict prefixes.

## Agda features

The modules of this directory use the flags described in the [Truncations guide](/Bonak/Truncations/README.md#agda-features). The construction of [`νType`](/Bonak/Parametricity/νType.lagda.md) checks at `--termination-depth=2`, as the ν-set tower does. The modules [`ContractibleCoherence`](/Bonak/Parametricity/ContractibleCoherence.lagda.md) and [`Truncations`](/Bonak/Parametricity/Truncations.lagda.md) check at `--termination-depth=4`. The last one also sets `--lossy-unification`, which shortens the check of the composite equivalence `νhTypes₁≃νGpds`.
