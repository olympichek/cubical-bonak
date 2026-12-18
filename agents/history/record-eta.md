# Record eta and conversion in the first three ports

The [initial port](initial-port.md) compared three representations of
coherence on the same record-based tower. The measurements below first
vary the proofs, then change how Agda compares the records. The
[fillers-only design](fillers-only-design.md) changes the storage itself.

## Initial hypotheses

- Full νSet.agda recheck ~5 min (Agda 2.8.0, -O2 build). Hot:
  mkCohPainting + mkCohLayer conversion. Profile with
  `agda --profile=definitions` once νGpd lands.
- Rocq ideas to backport: fid-keyed conversion cache
  (conv-instrument, 22x on SemiSimplicialGpd), `exact_no_check`
  analogue (Agda has no such escape; maybe postulate+rewrite trick or
  --allow-unsolved + later check), sharing in transp-normal forms.

## Measurements (2026-08-12, Agda 2.8.0, this machine)

νSet.agda full check: **V1 (mirror) ~5:10** / **V2 (PathP) 2:35** /
**V3 (rew) 8:19**. V1 profile (--profile=definitions): mkCohPaintings
212s + mkExtraCohs 91s = 98% — the π₁-commutation conversions
(mkExtraCohs (AddCoh2Dep …) ≡ AddCohDep …, fst (mkRestrPaintings …) ≡
Prefix …), NOT mkCohPainting itself (2.9s). --profile=internal: all in
Typing.CheckRHS. V2 wins by eliminating Σ≡/Σ≡dep/toPathP (definitional
PathP pairing); V3's ∙ᵗ chains cost extra at νSet level (payoff
expected only where coh2 is stored data).

νGpd parts 1-2 (νSet cached): V2 and V3 both 27s. V1 νGpd with the
DepsCohs2 storey + mkCohPainting: check exceeded 30 min CPU (running;
the Σ≡dep alignment conversion blows up at groupoid level). If it
does not converge: introduce named type wrappers (νGpd.v:692's
goal-folding trick) or land the conversion cache first.

Conclusion so far: **the direct mirror (V1) is the most expensive of
the three to typecheck, and the PathP-native V2 is the cheapest** —
the conversion burden tracks how much transport-reshuffling glue
(toPathP/Σ≡dep/∙-assoc) sits in the proof terms.


## Disabling record eta (2026-08-12)

`no-eta-equality; pattern` on the three Deps records (+ pinning ONE
implicit that η used to solve: TopRestrDep's deps in mkνSetData)
collapses all typecheck times to Rocq-comparable:

| file                        | with η        | no-eta |
|-----------------------------|---------------|--------|
| V1 νSet                     | 310 s         | 5.1 s  |
| V2 νSet (PathP)             | 155 s         | 3.9 s  |
| V3 νSet (rew)               | 499 s         | 5.8 s  |
| V1 νGpdBase                 | 28 s          | 1.5 s  |
| V1 νGpd DepsCohs2 storey    | >40 min, DNF  | 3.4 s  |
| V2/V3 νGpd parts 1-2        | 27 s          | ~1.3 s |

(Rocq νSet.v: 1.85 s.) Diagnosis: Agda's conversion eta-expands record
comparisons (621k of 6.19M compares) — each expansion multiplies a
comparison by the field count and duplicates the neutral spine, giving
combinatorial blowup down the Deps tower; conversion count dropped
6.19M → 38k. Rocq's primitive projections have η too, but its lazy
kernel shares the spine. Our builders are constructor-headed, so η was
never load-bearing for the tower's definitional equalities.

Both compute gates (SemiSimplicial4 normalization, Examples) still
pass. The conversion-cache Agda patch (enable with
AGDA_CONVERSION_CACHE=1) is superseded as a necessity but kept as an
artifact; A/B against the eta-fixed code is optional follow-up.
