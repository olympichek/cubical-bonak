# The first groupoid tower with dependent paths

This account covers the August 2026 construction after
[tower integration](tower-integration.md). The last section revises
the initial diagnosis of the checking cost. For the later representation
see [Moore paths](../design/moore-paths.md).

## Extending the set tower (2026-08-18 to 2026-08-20)

`Bonak/νGpd.agda` is built and green: HGpd-valued frames / layers /
paintings (`gunit`/`gΣ`/`gΠ`), the mutual block grown by
coh2-frame / coh2-layer / coh2-painting, and exactly one truncation
site — `isGroupoid→Cube` inside coh2-layer, the cubical form of
Rocq's single GUIP use.  The s = 0 painting 2-coherence is
`cohLayer-fillP` (the filler of coh-layer's square composition),
exactly as the r = 0 painting coherence is `subst-filler` one storey
down.  Commit e9f5c38.

Closing coh2-layer's body hit three separate walls, each with its own
fix:

1. **Interval clause patterns trigger the boundary-confluence pass**,
   which simplify-normalizes and reifies the whole clause body per
   face on the success path.  Fix: the body is hoisted into
   `coh2-layer-suc` with λ-bound interval variables, typed against
   the folded instance type `Coh2LayerSucT` — instance-type folding,
   which Agda's mutual-block phasing forces anyway (a signature
   cannot apply a layer at an arity point before clauses exist).
2. **Kan operations in the tower's concrete Σ/Π fibers compute
   componentwise** with no sharing, exponentially in comp′ nesting
   via per-face context re-substitution; the pasting never finished
   at 35 GB.  Fix: the fused kit — the final section of
   `Bonak/GpdLemmas.agda`, a ~60-parameter anonymous module whose
   public lemma `coh2Layer-cubeP` states the entire four-lateral
   pasting (six `junctionP` cells, the `∙congF`/`∙Πapp` bridges —
   cong over ∙ is NOT definitional over abstract families — the
   stated laterals, `squarePOverCube`, and the base-pad transport)
   over abstract families, where every filler is neutral.
   coh2-layer's clause is a single application, mirroring coh-layer's
   `cohLayer-squareP`.  Analysis: [conversion cost](conversion-cost.md).
3. **Agda's dead-code interface pass** costs ~90 s per filler
   parameter on the kit's telescope shape (76.9 s of a 77.9 s
   telescope-only run).  Local env-guarded patches
   (`AGDA_NO_DEADCODE`, `AGDA_CONV_CACHE`) made iteration workable;
   neither is needed to check νGpd itself.  Analysis and upstream
   plan: [interface generation](interface-generation.md).

Discipline notes that carry forward: family implicits applied at
composite terms are not Miller patterns and deadlock silently — every
kit application pins them (`{P = …}` etc.); interval-typed bindings
need explicit signatures (unannotated ones infer Π-over-I and leak
metas); where/module bodies do not allow forward references in types.

Measurements: νGpd alone re-checks in 2 m 27 s / 1.77 GB peak on
stock Agda 2.8.0 (deps cached), 3 m 02 s / 1.52 GB on the patched
binary; cold full build 53 m on stock (GpdLemmas' kit section
dominates: ~11 min of typing plus the interface pass);
GpdLemmas + νGpd rebuild under the patched binary 670 s / 10.5 GB.
νSet gate probes stay green.

Termination is now CHECKED (2026-08-20, later): the development
`{-# TERMINATING #-}` is removed and the block passes the termination
checker at `--termination-depth=4` — green at 4 (311 s / 1.6 GB
total, the analysis adds ~1–2 min over the type check) and at 5
(589 s — larger matrices), rejected at 3 on the
restr-frame..coh2-layer-suc group.  The boundary matches the dimension
discipline exactly: the coh2 statements write occurrences up to suc⁴
of the member's dimension, as νSet's suc³ statements need depth 3.

## Typechecking and interface costs

The `conv-cost` experiments concluded (2026-08-20, later) with a
corrected diagnosis: the kit's checking cost is per-binding section
overhead — every definition processed over the full ~60-parameter
telescope at ~5–9 s per binding regardless of content — and NOT the
pasting composites (flattening `junctionP` is perf-neutral; the
conversion cache is a wash).  The adopted fix is the staged
telescope: three nested anonymous modules binding parameters as late
as possible, each private binding in the innermost module it needs;
full-file check 766 → ~400 s (2×), lifted parameter order unchanged
so νGpd needed no edit.  Details and receipts: [conversion cost](conversion-cost.md),
branch `conv-cost`.

The νGpd gate is in (2026-08-20, latest): `examples/ExamplesGpd.agda`
mirrors the νSet gate one storey up — νGpd at ⊤/Bool arity, the
level-5 point prefix of `gunit` fillers, and the compute gate
`frame5 = GDom (frame 5 5 0 tt pt5)`.  Marginal check 0.36 s / 42 MB;
`frame5` normalizes to a closed Σ/Π/⊤ nest with zero transp/hcomp —
the tower fully computes through the coh2 storey.

The DeadCode memoization prototype concluded (2026-08-20, latest)
with a clean negative: a StableName-keyed node memo over the
reachability fold, verified byte-identical on interfaces, hits 99.7%
and is still SLOWER than stock — instrumentation shows the lifted
signature is genuinely tree-sized (~89 K distinct nodes through
~33.5 M spine slots, sharing only at atoms), so there is no DAG for
a memo to exploit.  The pass is also untouched by the staged
telescope (2,428 s either way).

The DeadCode question CLOSED (2026-08-21): a second traversal-side
redesign (serializer-style interning, 99.87% hit rate) also landed
at parity — a forcing-only control bounds all discipline at ≤15% of
the pass — and the true seat of the cost was found: `goMeta` walks
every solved meta's judgement type, which with `--save-metas` off is
discarded before serialization anyway.  Skipping `jMetaType` under
that condition collapses the pass 164× (2,726 s → 16.6 s, module
total ~3,200 s → 428 s) with a byte-identical interface — the
upstreamable fix, replacing both the bypass and the "store less"
program for the default configuration.  Full data:
[interface generation](interface-generation.md).
