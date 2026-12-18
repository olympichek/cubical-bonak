# Combining fillers-only storage with dependent paths

The [dimension experiments](dimension-column.md) supplied the recursion
discipline for the set tower. The [groupoid construction](groupoid-coherence.md)
followed on the same branch.

## Adopting the dimension column (2026-08-17)

The dimension-column tower is the branch's canonical `Bonak/νSet.agda`:
`Bonak/νSetF.agda` and `agents/probes/ExamplesF.agda` are renamed to
`Bonak/νSet.agda` and `examples/Examples.agda`, and the 1-pragma tower
they sat beside is removed. No `{-# TERMINATING #-}` remains outside
the probes that exist to demonstrate it; the residue is
`--termination-depth=3` in the tower's OPTIONS. The
[build report](fillers-only-build.md) uses the pre-rename names.

## Combining V4 storage with V2 equalities (2026-08-17)

The direct-mirror line is renamed `globular` with its history
unchanged. `main` now branches off `fillers-only` with the
coherences refactored to the PathP shapes of DESIGN-V2 — the adopted
V4 + V2 combination.  The axes compose as predicted:

- `coh-layer` / `coh-painting` are stated as PathPs over the frame
  coherence; no statement contains a subst.
- The Σ-assemblies in `coh-frame` and `coh-painting` are definitional
  pairing `λ i → (… i , … i)`; the Π-layer step is definitional.
- `coh-layer`'s body is one `cohLayer-squareP` (the PathP form of
  rew-cohLayer33) closed by `isSet→Square`; the r = 0 painting
  coherence is `subst-filler` of restr-layer's transport, which stays
  at the term level.

Vanish census at νSet level: the tower consumes {cohLayer-squareP,
isSet→Square, subst-filler} where the Id form consumed
{rew-cohLayer33, Π-subst-ext, Σ≡, Σ≡dep}.  The Id-form kit and the
subst lemmas under it (substComposite, substCommSlice, ∙-assoc, J)
are DELETED — RewLemmas is the PathP kit only — together with the
probes that exercised it: the P02 Σ≡-composition pair (live on
`globular`), V4-P05-dimension-no-proof (see the
[dimension experiments](dimension-column.md)), and the broken-header
V4-P00-rewrite
(its REWRITE story lives in Bonak/NatRew.agda and the
[first build results](fillers-only-design.md)). The pinned-implicit
discipline carries
over unchanged: the goal still exposes the chain endpoints only after
unfolding two nested restr-layer clauses.

Measurements (Agda 2.8.0, this machine, marginal νSet check ×3):
**0.69 s vs 0.80 s** Id-form; `--profile=conversion` 3,133 compare
equal / 891 by reduction vs 3,271 / 952.  `frame4`'s normal form is
byte-identical to the Id-form tower's (zero transp/hcomp); all dimension
probes green.  The globular νGpd files (νGpd, νGpdBase, GpdLemmas)
and the P02 Σ≡-composition probes live on `globular`; the νGpd storey
on `main` is to be built fresh on the V4 + V2 base.
