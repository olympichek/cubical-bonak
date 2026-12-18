# Restructuring the pasting proofs

This is the square and cube implementation after
[the inference experiments](coherence-inference.md). The
[Moore path experiments](moore-paths.md) explain the next change of
representation.

## Changes to the layer proof (2026-12-08)

Branch `pasting-kit`, off main at ba23975. Three changes to
`Bonak/GpdLemmas.agda` and its call site in `coh2-layer`.

The layer 2-coherence lemma builds its six layer squares itself. Its
six base squares and the three upper painting coherences are explicit
parameters; the six filler parameters with their stated types are
gone. The upper restriction maps are now passed by name at the call
site, since the filler types no longer determine them.

The Π step is a separate lemma applied first. `ΠappSquare` takes the
Π-valued factors of the two composite faces and the goal base, and
exports `base` (pointwise composite side edges) and `closeP`. The
pasting lemma `coh2LayerP` is stated over `base`, and
`squareRevertSidesP` is the former closing composition.

The six lateral cells are two named lemmas over abstract families,
`layerSquareNatP` (three uses) and `layerSquareMapP` (three uses),
with base squares `layerSquareNat` and `layerSquareMap`. The middle
nested module had no parameters left and is merged into the outer
one; the four lateral signatures are kept.

Renames: a base cell `foo` has the dependent version `fooP`, and
`foo-fill` is its filler.

    ∙-pairΣ, ∙-pairΣᵈ          pairΣCompose, pairΣComposeP
    compPathPᵈ                 compPathPP
    compPathP-pairΣ            pairΣCompPathP
    Σ≡hex.Dep.hexᵈ             Σ≡hex.Dep.hexP
    ∙Πapp                      ΠappCompose
    ∙v, ∙vP                    squareStack, squareStackP
    ∙slice, ∙sliceP            squareCompose, squareComposeP
    pad, padP                  squareChangeSides, squareChangeSidesP
    junctionP.base, .cell      mapComposeTail, mapComposeTailP
    squarePOverCube            squareCubeP
    cohLayer-fillP             layerSquare
    cohLayer-squareP           cohLayerP
    coh2Layer-cubeP            ΠappSquare.closeP of coh2LayerP

Infix forms: `_∙v_`/`_∙h_` for `squareStack`/`squareCompose`, defined
right after them. The dependent `_∙vP_`/`_∙hP_` live with their
lemmas in `module Over P`, which takes the family explicitly: with P
implicit, an infix use leaves it unsolved.

Removed as unused: `∙congF`, `cong²Funct`, `∙r`/`∙rP` and
`assocSq`/`assocP`.

Inference notes. The base lateral lemmas are stated over generic
edges: with the layer square's `cong rf0 E1` edge in their type, `rf0`
is not inferable at a use site and the whole section fails with
unsolved constraints after about three minutes. `layerSquareNatP`
needs `{rf0 = …}` pinned for the same reason, and `layerSquareMapP`
takes the two upper restriction maps explicitly.

Call-site inference in `coh2-layer`, timed on νGpd alone with
imports cached (Agda 2.9.0, 16 GiB cap, load average about 1.2,
five samples unless noted). The clause has 21 local bindings, from
40. The upper restriction maps `w⁺`, `F̂r`, `Ĝs`, `F̂sq`, `F̂sr` are
inferred from the types of the painting-coherence families; `rfq`,
`rfr`, `rfs` and the three upper painting coherences are implicit in
`coh2LayerP`; the restricted points are inferred. The first two steps
are free, 5.29 s (three samples) → 5.20 s. The implicit painting
coherences and the inferred points cost about 5% together, 5.44 s;
the cost was accepted for the shorter clause.

Statements. `Hexagon` (RewLemmas) and `HexagonP` (GpdLemmas) state a
hexagon in Square form from its three maps, three mapped paths and
three connecting paths, in the argument order of the Rocq
`hexagonal_coherence` and `hexagonal_coherence_dep`. The three coh2
signatures use them and name the bound proofs with a `let`; the kit's
hexagon-shaped squares and its premise use them too. νGpd is 463
lines, from 545 on main. Timings: tower signatures only 5.41 s, with
the kit's statements 5.33 s and the kit itself 19.3 s from 21.2 s,
with the `let` 5.34 s.

The level-1 statements name their bound proofs with a `let` as well;
νGpd alone 5.26 s.

Private bindings of `coh2LayerP`: 12, from 57. `layerSquareMapNatP`
states the composite lateral cell once, with its three junction cells
and its base square, and both composite faces are instances of it.
The stated types of the four laterals, their base squares and the
junction bases are gone from `coh2LayerP`; the lemma's own stated
type takes their place. The kit checks in 10.5 s / 2.6 GB, from
19.1 s / 3.6 GB, and νGpd is unchanged at 5.29 s. Without the new
lemma, dropping the stated types of the two composite laterals costs
56.9 s; dropping only those of the two simple laterals costs 20.2 s.

Validation. With the old six fillers instantiated by the layer
squares, the old lemma and `squareRevertSidesP CL CR (coh2LayerP …)`
were checked equal by `refl` over abstract families; the test file is
not kept. The printed normal form of `Simplicial.PreAt 5` is not
preserved, 26.5 MB before and 17.8 MB after: the fillers of that
prefix are variables, so compositions in their types are stuck, and
Agda prints the clauses of a stuck composition's face system without
normalizing them. The lemmas named there appear with their arguments,
and the arguments of the layer 2-coherence lemma changed.

Measurements, Agda 2.9.0, cold project interfaces, 16 GiB cap, one
run each on the same day, other workloads present:
`agda examples/ExamplesGpd.agda` takes 70.5 s / 8.3 GB on main and
26.6 s / 4.1 GB on the branch. See the [recorded revision][d9fbf11].

[d9fbf11]: https://github.com/olympichek/cubical-bonak/commit/d9fbf111c305187ba47f50f05602d4b43412a42c
