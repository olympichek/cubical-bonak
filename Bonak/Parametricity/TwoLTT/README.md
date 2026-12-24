# ν-types in two-level type theory

This directory compares the [ν-type tower](/Bonak/Parametricity/README.md) and its prefixes with prefixes defined in two-level type theory. The tower stores face identities at every step. The two-level prefixes store only filler families, because their faces commute strictly. The comparison shows that both descriptions agree under the [Leibniz principle](/Bonak/Parametricity/README.md#role-of-parametricity).

## Two levels

Two-level type theory adds an outer level of strict types to the inner theory, where the ν-types live. The outer level has a [strict equality](/Bonak/Parametricity/TwoLTT/Strict.lagda.md#strict-equality) `_==_` with unique proofs and its own natural numbers, called [ranks](/Bonak/Parametricity/TwoLTT/Strict.lagda.md#ranks). Every rank `n` has an inner numeral `num n`. An inner number cannot be converted to a rank, so a construction by recursion on ranks is available at each numeral but not directly at a variable inner number.

## Strict prefixes

The [external sequence](/Bonak/Parametricity/TwoLTT/Prefixes.lagda.md#the-external-sequence) `Stage` is defined by recursion on ranks. A prefix of length `s n` consists of a prefix of length `n` and a filler family over its complete frames.

To form these frames, we read the prefix as a prefix of the tower, which requires a choice of face identities. The [strict equations](/Bonak/Parametricity/TwoLTT/StrictFaces.lagda.md#the-strict-equations) show that the faces commute strictly if the identities stored at the preceding lengths are reflexivity. They therefore supply the [next stream of identities](/Bonak/Parametricity/TwoLTT/StrictFaces.lagda.md#the-next-stream), and the construction can continue.

The strict equations are available only at ranks, whereas a stream has an identity at every inner index. The boundary over a prefix of a given length uses the identities at [finitely many positions](/Bonak/Parametricity/TwoLTT/StrictFaces.lagda.md#positions), so recursion on a rank suffices to make them reflexivity there. At all other indices the stream contains an arbitrary default choice of identities, which the Leibniz principle provides.

## Comparison theorems

- [`PreAt≃Stage`](/Bonak/Parametricity/TwoLTT/Prefixes.lagda.md#the-comparison) — For every rank `n`, `PreAt (num n)` is equivalent to `Stage n`. This holds for every [universe](/Bonak/Parametricity/Universe.lagda.md) of fillers and every type of face labels in it.
- [`PreAt≃Curried`](/Bonak/Parametricity/TwoLTT/Curried.lagda.md#the-curried-sequence) — With one face label, `PreAt (num n)` is equivalent to `Curried n`, where each filler family is a [function of the individual faces](/Bonak/Parametricity/TwoLTT/Curried.lagda.md#the-faces-of-a-boundary) in the boundary of a simplex. For instance, the edges form a family `(c : C) → V c → V c → Type` over the colours `C` and the vertices `V`.
- [`νTypes≃Limit`](/Bonak/Parametricity/TwoLTT/Tower.lagda.md#the-limit-of-the-strict-prefixes) — If the type of ranks is cofibrant, the whole tower `νTypes` is equivalent to the limit of the sequence `Stage`. With one face label, `νTypes≃CurriedLimit` gives the same result for the sequence `Curried`.

The equivalences of prefixes commute with the maps that forget the last filler family, and these squares hold by `refl`. The equivalence with the limit sends a tower to the sequence of its prefixes in strict form.

The main step uses the Leibniz principle. After any prefix, the type of choices for the next stream of face identities is [contractible](/Bonak/Parametricity/ContractibleCoherence.lagda.md#the-comparison-theorem), so the stored identities can be replaced by the strict ones.

## The whole tower

The first two theorems are separate statements for each rank. To combine them, we need an inner type of sequences indexed by ranks. The type of ranks is [cofibrant](/Bonak/Parametricity/TwoLTT/Cofibrant.lagda.md#cofibrancy) if the dependent functions from it into inner types form an inner type, which is contractible whenever all values are. An element of the [limit](/Bonak/Parametricity/TwoLTT/Cofibrant.lagda.md#limits) then consists of a strict prefix at every rank and an inner identity between consecutive prefixes.

The proof has two parts. The tower is equivalent to the [limit of its own prefixes](/Bonak/Parametricity/TwoLTT/Tower.lagda.md#the-limit-of-the-stored-prefixes), indexed by the inner numbers. Cofibrancy shows that a function on the inner numbers is determined by its values [at the numerals](/Bonak/Parametricity/TwoLTT/Cofibrant.lagda.md#from-ranks-to-inner-numbers), so the comparison of prefixes at every rank gives an equivalence of the limits.

Cofibrancy is weaker than the assumption that ranks are isomorphic to the inner natural numbers. [Uskuplu](https://arxiv.org/abs/2309.09395) constructs models in which it holds although the isomorphism fails.

## Assumptions

- The comparison theorems assume the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md). The strict prefixes take a default choice of face identities as a parameter, and `PreAt≃Stage` and `PreAt≃Curried` hold for any such choice.
- The strict equations assume [function extensionality for strict equality](/Bonak/Parametricity/TwoLTT/Strict.lagda.md#outer-function-extensionality), which is part of two-level type theory but not provided by Agda. All definitions of strict prefixes take the same hypothesis.
- Only `νTypes≃Limit` and `νTypes≃CurriedLimit` assume that the type of ranks is cofibrant. The comparison of finite prefixes needs no assumption about ranks.

## Agda features

The modules set `--two-level`, which enables the strict universes `SSet`. Every module that imports them must set this flag as well. [`Curried`](/Bonak/Parametricity/TwoLTT/Curried.lagda.md) checks at `--termination-depth=2`, and [`StrictFaces`](/Bonak/Parametricity/TwoLTT/StrictFaces.lagda.md) sets `--no-require-unique-meta-solutions`. Both flags are described in the [Truncations guide](/Bonak/Truncations/README.md#agda-features).
