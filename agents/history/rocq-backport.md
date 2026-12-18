# The Rocq guard and the dimension column

This experiment tested the [dimension-column construction](dimension-column.md)
of August 2026. Its conclusion concerns the recursive calls of that
particular tower.

## Summary (2026-08-17)

`Bonak/νSetF.agda` (fillers-only + dimension columns, zero TERMINATING
pragmas) does not backport to Rocq: its termination is a size-change
argument (three families descending on three different columns,
strictness only around composed cycles) and Rocq's guard demands
per-call strict descent on the caller's single {struct} argument —
the call skeleton is rejected on its first edge. Restaging to satisfy
the guard re-derives the stored-strata Rocq original, Deps records
and all: the Rocq architecture is the guard-imposed normal form of
this construction, and the fillers-only block exists only under
size-change termination. The NatRew rewrite rules DO port (Symbol
addition under -allow-rewrite-rules, verified on bonak-patched-rocq /
Rocq 9.4+alpha), and EqN is LeSProp.v's pattern mirrored back.

## Guard checking and addition rules

The [original Rocq probe][probe] used the bonak-patched-rocq switch
(Rocq 9.4+alpha). It checks the rewrite rules and records the rejected
recursive definition in a comment.

**The guard is the fatal blocker.** νSetF's termination is a
size-change argument — three families descending on three different
columns, sibling edges mostly level, strictness only around composed
cycles, bounded increases at depth 3. Rocq's guard requires every
sibling call to descend strictly on the CALLER's single {struct}
argument, and rejects the block's call skeleton on its first edge:

    Recursive call to layer has principal argument equal to
    "n" instead of "p'".

No struct assignment fares better (frame → layer and painting →
layer pass an equal dimension), and Rocq has no pragma escape. The
workarounds forfeit the design: well-founded recursion (Equations /
Program) unfolds only on closed accessibility witnesses, killing the
variable-index reductions the conversion story needs (the r = 0
restriction, the coercion-free painting base); and restaging on the
dimension is blocked by the suc-written UP-references in the coherence
statements — a coherence at dimension m mentions restrictions at suc m and
suc² m, so staging demands re-indexing every statement downward over
stored per-stratum data, which re-derives the existing Rocq
architecture, Deps records and all. **The stored-strata Rocq original
is the guard-imposed normal form of this construction; the
fillers-only block is the shape only a size-change checker accepts.**
That also locates the discovery: it could only have been made on the
Agda side.

**The other two ingredients port.** NatRew transfers via rewrite
rules on a fresh `Symbol` (Rocq rules cannot attach to `Nat.add`):
addition as a Symbol with its two computation clauses plus the two
extra rules gives all three [prefix equations](fillers-only-build.md) by
`eq_refl` at variable p and k, under `-allow-rewrite-rules` — same
hand-checked-confluence posture as Agda, plus an experimental flag
and the loss of stdlib computation on the symbol. And `EqN` would be
an SProp-valued recursive equality, i.e. the mainline's own LeSProp.v
pattern mirrored back.

There is also nothing to win: the Rocq mainline never paid the
V1-mirror overhead that fillers-only's 8× saving is measured against,
so the perf claim has no direct Rocq analogue.

[probe]: https://github.com/olympichek/cubical-bonak/blob/226209a5f9f18db7fc040612cef1cf7c45a5ada2/agents/probes/V4_P06_rocq_backport.v
