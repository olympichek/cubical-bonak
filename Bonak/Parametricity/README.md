# Parametricity in Cubical Bonak

This directory contains two constructions of augmented semi-simplicial types, both with and without a truncation bound on the fillers. The definitions require no parametricity assumption. The comparison theorems assume the Leibniz principle.

## Semi-simplicial types as histories

[`SST`](/Bonak/Parametricity/SST.lagda.md#finite-histories) is the inverse limit of finite histories. Rank zero consists of a type of colours, the augmentation. Rank one adds a type of vertices for each colour. Rank two adds a type of edges for each ordered pair of vertices of the same colour. Each subsequent rank adds a family of fillers indexed by the boundaries determined by the preceding ranks.

Each extension also records a [naturality square](/Bonak/Parametricity/SST.lagda.md#prefixes-and-boundaries) witnessing that applying a map commutes with forgetting the added labels. The operation `truncate` removes the last step of a finite history. An element of `SST` gives a history at every rank and a proof at each rank that `truncate` recovers the preceding history.

In `SST`, the colour type and fillers can be any small types, including untruncated types. In [`SST≤ h`](/Bonak/Parametricity/SST.lagda.md#truncation-level), they are truncated at height `h`. Height zero gives sets and height one gives groupoids. In both cases the history extends through all dimensions.

## ν-types as coinductive towers

[ν-types](/Bonak/Parametricity/νType.lagda.md#the-coinductive-tower) give an alternative construction that follows the original [ν-set and ν-groupoid development](/Bonak/Truncations/README.md) more closely. All three use Bonak’s decomposition of boundaries into frames, layers and paintings. A *frame* records the layers already supplied. A *painting* supplies the remaining layers and a filler for the completed boundary.

The original towers store only filler families and use truncation to compute the required coherences. The general ν-type tower defines its operations by the same mutual recursion and stores the face identities explicitly. At each step, `this` gives the filler family over complete frames, `coh` supplies the face identities needed to compute restrictions, and `next` continues the tower over the extended prefix.

The type `T` of face labels determines the shapes. One label (`⊤`) gives augmented semi-simplicial types and two labels (`Bool`) give semi-cubical types. The same tower is parameterized by a [universe of fillers](/Bonak/Parametricity/Universe.lagda.md). The instance `νTypes T` imposes no truncation bound, while `νhTypes T h` uses the same height convention as `SST≤ h`.

The [boundary formation proof](/Bonak/Parametricity/νType.lagda.md#closure-of-the-boundaries) uses closure under dependent sums, unit and products indexed by the face labels. For one or two labels, unit and dependent sums suffice.

## Role of parametricity

A path from `x` to `y` in `A` transports elements of `P x` to `P y` for every small family `P` over `A`. The [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md) states that the canonical map from paths to such polymorphic transport operations is an equivalence.

Under this assumption, after any finite prefix the type of choices for the next [naturality square](/Bonak/Parametricity/Proofs/HistorySquares.lagda.md#contractibility-after-every-finite-history) or [stream of face identities](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md#the-comparison-theorem) is contractible. Each proof constructs a canonical choice and a path from it to every other choice. This allows the comparison proofs to replace stored coherences with computed ones.

## Comparison theorems

The ν-type tower serves as an intermediate construction between semi-simplicial histories and the original ν-set and ν-groupoid towers. The following equalities are obtained from equivalences by univalence.

The [finite prefix comparisons](/Bonak/Parametricity/Examples/νType.lagda.md#equalities-of-finite-prefixes) identify `νTypes.PreAt ⊤ n` with the explicit expressions `SemiSimplicial1′` through `SemiSimplicial5′` for $n = 1, \ldots, 5$. These prefixes add colours, vertices, edges, triangles and tetrahedra in turn. The first four expressions come from the [ν-set examples](/Bonak/Truncations/Examples/νSet.lagda.md#finite-prefixes) and the fifth from the [ν-groupoid example](/Bonak/Truncations/Examples/νGpd.lagda.md?plain=1#L49), with untruncated types as fillers.

With one face label, a history of rank `n` corresponds to a ν-type prefix of length `suc n`, since rank zero already contains the colours. The [finite comparisons](/Bonak/Parametricity/SSTEquiv.lagda.md#the-comparison-square) commute with forgetting the last step and therefore induce equivalences on the inverse limits.

- [`νTypes ⊤ ≡ SST`](/Bonak/Parametricity/SSTEquiv.lagda.md?plain=1#L895) — The two constructions agree without any truncation bound.
- [`νhTypes ⊤ h ≡ SST≤ h`](/Bonak/Parametricity/SSTEquiv.lagda.md?plain=1#L904) — They also agree at every truncation height `h`.

For any type of face labels `T`, [matching the successive filler families](/Bonak/Parametricity/νTypeTruncations.lagda.md#matching-observations) gives the comparisons at heights zero and one.

- [`νhTypes T 0 ≡ S.νSets`](/Bonak/Parametricity/νTypeTruncations.lagda.md?plain=1#L512) — Set-valued fillers recover the [ν-set tower](/Bonak/Truncations/νSet.lagda.md).
- [`νhTypes T 1 ≡ G.νGpds`](/Bonak/Parametricity/νTypeTruncations.lagda.md?plain=1#L515) — Groupoid-valued fillers recover the [ν-groupoid tower](/Bonak/Truncations/νGpd.lagda.md).

## Agda features

The modules of this directory use the flags described in the [Truncations guide](/Bonak/Truncations/README.md#agda-features). The construction of [`νType`](/Bonak/Parametricity/νType.lagda.md) checks at `--termination-depth=2`, as the ν-set tower does. The modules [`SSTEquiv`](/Bonak/Parametricity/SSTEquiv.lagda.md), [`Proofs/FaceIdentities`](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md) and [`νTypeTruncations`](/Bonak/Parametricity/νTypeTruncations.lagda.md) check at `--termination-depth=4`. The last one also sets `--lossy-unification`, which shortens the check of the composite equivalence `νhTypes₁≃νGpds`.
