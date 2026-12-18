# Why the prefix length is independent of the frame indices

Store the filler families in an indexed prefix `D : Pre n`.
Let Agda infer `n` from `D`. The two frame indices `p` and `k` describe
how much of a frame is already built and how much remains.

The crucial test is the recursive clause for a painting. It consumes a
layer and continues with the **same** prefix and filler.

```agda
painting p (k +1) D E d
  ≡ hΣ (layer p k D d) (λ l → painting (p +1) k D E (d , l))
```

This is `painting-step` in [SetComputation](../probes/SetComputation.agda).
The [groupoid check](../probes/GpdComputation.agda) uses `gΣ`. Both sides
reduce to the same term with `p`, `k` and `D` still variable.

## Termination and dimension

The prefix stores only fillers. Frames, layers and paintings are
computed from the prefix in one mutual block. Removing a filler
matches `D ∷ E` and exposes the smaller `D`. Within one prefix, frame
recursion decreases `p` and painting recursion decreases `k`.
Some calls in signatures increase indices by a bounded amount. The
[set tower](../../Bonak/νSet.lagda.md) uses termination depth 2 and
the [groupoid tower](../../Bonak/νGpd.lagda.md) uses 3.

The internal operations accept any `D : Pre n`. The public construction
starts a full frame at `p = n` and `k = 0`. Changing the split preserves
the dimension, and taking a face removes one filler and lowers the
dimension by one.

## Why keep both Pre and PreAt?

Internally, `Fil D` supplies a family at every dimension. This lets
`painting p 0 D E d` reduce to `E p d` even for variable `p`. Exposing
that interface to a user would require a family at dimensions the
construction never asks them to fill.

A public `PreAt n` stores each family at its own dimension. Its nested
dependent pairs expose their components by projection. For a known
length, `toPre` can therefore build a constructor-headed prefix even
when the families are variables. The map `toFil` uses
[`extendAt`](../../Bonak/Lib/Prelude.lagda.md) to supply the terminal
family at other dimensions.

The two tests catch different regressions. Use `prefix` with a known
length and variable families to test the conversion. Use
`painting-step` with variable indices to test that the recursive call
needs no arithmetic transport. Closed examples alone can hide both
problems.

## Bounds

[LeProp](../../Bonak/Lib/LeProp.lagda.md) defines a recursive
`Set`-valued order. A bound on two successors reduces to the bound
on their predecessors. Proof arguments are irrelevant, so changing
a proof in an irrelevant argument position preserves conversion.

The operators `_↕_`, `↑_` and `↓_` leave their numerical indices
implicit. In `Hr ↕ ↑ Hq`, Agda infers those indices from the types
of the proofs. This uses `INJECTIVE_FOR_INFERENCE` on `_≤_` together
with `--no-require-unique-meta-solutions` in the calling module.
Several choices of indices can give the same reduced bound.

[History of prefix lengths, casts and bounds](../history/prefixes.md)
