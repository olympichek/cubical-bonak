# Hexagon boundaries and lifts

The [hexagon](../../Bonak/Truncations/Coherence/Hexagon.lagda.md) takes three maps
`Q R S : Y → X`, three paths `l r z` in `Y`, and three connecting paths
`k u v` in `X`. The maps act on the three paths in order. The lifted
boundary uses the same order.

```agda
Hexagon Q R S l r z k u v
HexagonP P Fq Fr Fs H l' r' z' k' u' v'
```

## Reading a prism segment

The middle segment of the
[permutahedron](../../Bonak/Truncations/Coherence/Permutahedron.lagda.md) uses
the second squares of three lateral hexagons and the first squares
of the other three.

```agda
segment₂ i = Hexagon rfq rfr rfs
  (hex-l .squares .snd i) (hex-r .squares .snd i) (hex-z .squares .snd i)
  (hex-k .squares .fst i) (hex-u .squares .fst i) (hex-v .squares .fst i)
```

The lifted segment follows the same order with `lift-l` through `lift-v`.
The last segment uses the maps `λ z → Kqw z i` and its two analogues.
At the endpoint the whole final hexagon still has to be mapped along
`w`, including its diagonal and both squares.

One asymmetry matters. In `HexagonP` the lifts of `l` and `r` use a
common family `T`, while the lift of `z` can use a separate family
`U`. In `cohLayerP` the last lift already lives over `S` in the
target family. Taking `U y = P (S y)` allows the dependent map there
to be the identity even when `S` itself is arbitrary.

## Pairing and evaluation

The frame clause of [the groupoid tower](../../Bonak/Truncations/νGpd.lagda.md)
uses `ΣHexagon` to build a hexagon in a total space with three paired
maps. The painting clause uses `ΣHexagonP` to pair two successive lifts.
Its second input lies over the total hexagon produced by `ΣHexagon`.
For layers, `ΠHexagonP` assembles the diagonal and squares pointwise.

- [HexagonMaps](../probes/HexagonMaps.agda) unfolds arbitrary maps
  and their dependent maps to the explicit edge expressions by `refl`.
- [FrameHexagon](../probes/FrameHexagon.agda) checks both projections
  of each pairing on variable fillers.
- [FunExtHexagon](../probes/FunExtHexagon.agda) specializes the maps to
  identities for a hexagon of families. The general `ΠHexagonP` also
  works with the pointwise restriction maps used in `coh2-layer`.

[History of the six-edge and three-map interfaces](../history/hexagon-maps.md)
